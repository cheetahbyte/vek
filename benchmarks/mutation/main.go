package main

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"time"

	"github.com/cheetahbyte/vek/internal/loader"
	"github.com/cheetahbyte/vek/internal/symexec"
	"github.com/cheetahbyte/vek/internal/verify"
)

type mutantSpec struct {
	Category string
	TestName string
}

func main() {
	mutantsDir, err := filepath.Abs("benchmarks/mutation/testdata/mutants")
	if err != nil {
		fmt.Fprintf(os.Stderr, "abs: %v\n", err)
		os.Exit(1)
	}

	specs := []mutantSpec{
		{Category: "Off-by-one error", TestName: "TestMutantOffByOne"},
		{Category: "Rare integer overflow", TestName: "TestMutantRareIntOverflow"},
		{Category: "Incorrect comparison", TestName: "TestMutantIncorrectComparison"},
		{Category: "Rare combination of inputs", TestName: "TestMutantRareCombination"},
		{Category: "Missing validation branch", TestName: "TestMutantMissingValidation"},
	}

	// Pre-load SSA once for Vek (and measure total per-test verification + concrete replay time).
	targets, err := loader.Load(mutantsDir, []string{"./..."})
	if err != nil {
		fmt.Fprintf(os.Stderr, "loader.Load: %v\n", err)
		os.Exit(1)
	}
	targetByName := make(map[string]loader.Target, len(targets))
	for _, t := range targets {
		targetByName[t.TestName] = t
	}

	// Pre-compile the test binary once so Rapid's timing measures execution, not compilation.
	testBin := filepath.Join(os.TempDir(), "vek-mutants.test")
	defer os.Remove(testBin)
	compileCmd := exec.Command("go", "test", "-c", "-o", testBin, ".")
	compileCmd.Dir = mutantsDir
	if out, err := compileCmd.CombinedOutput(); err != nil {
		fmt.Fprintf(os.Stderr, "compile mutants test binary: %v\n%s\n", err, string(out))
		os.Exit(1)
	}

	fmt.Printf("%-28s | %-22s | %-28s\n", "Mutation", "Rapid (100k checks)", "Vek (with concrete replay)")
	fmt.Println("-----------------------------+------------------------+-----------------------------")

	ctx := context.Background()
	cfg := symexec.DefaultConfig()

	for _, s := range specs {
		// 1. Run Rapid with 100,000 checks (deterministic seed=1 for reproducibility, nofailfile).
		rStart := time.Now()
		rCmd := exec.Command(testBin,
			"-test.run=^"+s.TestName+"$",
			"-rapid.checks=100000",
			"-rapid.seed=1",
			"-rapid.nofailfile",
		)
		rCmd.Dir = mutantsDir
		rErr := rCmd.Run()
		rDur := time.Since(rStart)

		rapidStatus := fmt.Sprintf("MISSED (%dms)", rDur.Milliseconds())
		if rErr != nil {
			rapidStatus = fmt.Sprintf("CAUGHT (%dms)", rDur.Milliseconds())
		}

		// 2. Run Vek with mandatory concrete replay.
		tgt := targetByName[s.TestName]
		vStart := time.Now()
		res := symexec.Check(ctx, tgt, cfg, verify.NewReplayFunc(ctx, tgt))
		vDur := time.Since(vStart)

		vekStatus := fmt.Sprintf("%s (%dms)", res.Outcome.String(), vDur.Milliseconds())
		if res.Outcome == symexec.OutcomeFail && res.Counterexample != nil && res.Counterexample.ReplayConfirm {
			vekStatus = fmt.Sprintf("CAUGHT+REPLAY (%dms)", vDur.Milliseconds())
		}

		fmt.Printf("%-28s | %-22s | %-28s\n", s.Category, rapidStatus, vekStatus)
	}
}
