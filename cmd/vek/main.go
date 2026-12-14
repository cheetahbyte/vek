package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"time"

	"github.com/cheetahbyte/vek/internal/loader"
	"github.com/cheetahbyte/vek/internal/report"
	"github.com/cheetahbyte/vek/internal/symexec"
	"github.com/cheetahbyte/vek/internal/verify"
)

func main() {
	os.Exit(run(os.Args[1:]))
}

func run(args []string) int {
	fs := flag.NewFlagSet("vek", flag.ContinueOnError)
	cfg := symexec.DefaultConfig()

	jsonOut := false
	fs.BoolVar(&jsonOut, "json", false, "output results as JSON")
	fs.StringVar(&cfg.Z3Path, "z3", "", "path to z3 binary (defaults to VEK_Z3 or PATH)")
	fs.DurationVar(&cfg.Timeout, "timeout", cfg.Timeout, "per-test verification timeout")
	fs.DurationVar(&cfg.QueryTimeout, "query-timeout", cfg.QueryTimeout, "per-SMT-query timeout")
	fs.IntVar(&cfg.MaxPaths, "max-paths", cfg.MaxPaths, "maximum paths to explore per test")
	fs.IntVar(&cfg.MaxCallDepth, "max-depth", cfg.MaxCallDepth, "maximum helper call depth")
	fs.IntVar(&cfg.MaxBlockVisits, "max-block-visits", cfg.MaxBlockVisits, "maximum visits per basic block per call frame")

	if err := fs.Parse(args); err != nil {
		return 2
	}

	patterns := fs.Args()
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}

	wd, err := os.Getwd()
	if err != nil {
		fmt.Fprintf(os.Stderr, "vek: getwd: %v\n", err)
		return 2
	}

	targets, err := loader.Load(wd, patterns)
	if err != nil {
		fmt.Fprintf(os.Stderr, "vek: %v\n", err)
		return 2
	}

	if len(targets) == 0 {
		if jsonOut {
			_ = report.FormatJSON(os.Stdout, wd, nil)
		} else {
			fmt.Fprintln(os.Stdout, "no rapid.Check tests found")
		}
		return 0
	}

	ctx := context.Background()
	hasFail := false
	results := make([]symexec.Result, 0, len(targets))

	for _, target := range targets {
		replayFn := verify.NewReplayFunc(ctx, target)
		res := symexec.Check(ctx, target, cfg, replayFn)
		results = append(results, res)
		if !jsonOut {
			report.FormatResult(os.Stdout, wd, res)
		}
		if res.Outcome == symexec.OutcomeFail {
			hasFail = true
		}
	}

	if jsonOut {
		if err := report.FormatJSON(os.Stdout, wd, results); err != nil {
			fmt.Fprintf(os.Stderr, "vek: encode json: %v\n", err)
			return 2
		}
	}

	if hasFail {
		return 1
	}
	return 0
}

// Keep time import used by flag duration defaults.
var _ = time.Second
