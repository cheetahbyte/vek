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

	seeds := []int{1, 2, 3, 4, 5}

	targets, err := loader.Load(mutantsDir, []string{"./..."})
	if err != nil {
		fmt.Fprintf(os.Stderr, "loader.Load: %v\n", err)
		os.Exit(1)
	}
	targetByName := make(map[string]loader.Target, len(targets))
	for _, t := range targets {
		targetByName[t.TestName] = t
	}

	testBin := filepath.Join(os.TempDir(), "vek-mutants.test")
	defer os.Remove(testBin)
	compileCmd := exec.Command("go", "test", "-c", "-o", testBin, ".")
	compileCmd.Dir = mutantsDir
	if out, err := compileCmd.CombinedOutput(); err != nil {
		fmt.Fprintf(os.Stderr, "compile mutants test binary: %v\n%s\n", err, string(out))
		os.Exit(1)
	}

	fmt.Printf("%-28s | %-26s | %-28s\n", "Mutation", "Rapid (100k x 5 seeds)", "Vek (with concrete replay)")
	fmt.Println("-----------------------------+----------------------------+-----------------------------")

	ctx := context.Background()
	cfg := symexec.DefaultConfig()

	for _, s := range specs {
		caught := 0
		var totalDur time.Duration
		for _, seed := range seeds {
			rStart := time.Now()
			rCmd := exec.Command(testBin,
				"-test.run=^"+s.TestName+"$",
				"-rapid.checks=100000",
				fmt.Sprintf("-rapid.seed=%d", seed),
				"-rapid.nofailfile",
			)
			rCmd.Dir = mutantsDir
			rErr := rCmd.Run()
			totalDur += time.Since(rStart)
			if rErr != nil {
				caught++
			}
		}
		avgMs := totalDur.Milliseconds() / int64(len(seeds))
		rapidStatus := fmt.Sprintf("%d/%d seeds (avg %dms)", caught, len(seeds), avgMs)

		tgt := targetByName[s.TestName]
		vStart := time.Now()
		res := symexec.Check(ctx, tgt, cfg, verify.NewReplayFunc(ctx, tgt))
		vDur := time.Since(vStart)

		vekStatus := fmt.Sprintf("%s (%dms)", res.Outcome.String(), vDur.Milliseconds())
		if res.Outcome == symexec.OutcomeFail && res.Counterexample != nil && res.Counterexample.ReplayConfirm {
			vekStatus = fmt.Sprintf("CAUGHT+REPLAY (%dms)", vDur.Milliseconds())
		}

		fmt.Printf("%-28s | %-26s | %-28s\n", s.Category, rapidStatus, vekStatus)
	}
}
