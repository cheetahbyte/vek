package main

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cheetahbyte/vek/internal/loader"
	"github.com/cheetahbyte/vek/internal/report"
	"github.com/cheetahbyte/vek/internal/symexec"
	"github.com/cheetahbyte/vek/internal/verify"
)

func TestAcceptanceAndOutcomes(t *testing.T) {
	// Create a real Go package inside a temp directory that uses the current module's go.mod
	//? Better: create a standalone temp module pointing to pgregory.net/rapid via the local module cache,
	// OR place a temporary package inside the current module?
	// Using a temp directory inside a standalone module works cleanly because rapid is already in GOMODCACHE!
	tmpDir := t.TempDir()

	goMod := `module example.com/vekacceptance

go 1.24

require pgregory.net/rapid v1.3.0
`
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatal(err)
	}

	// Copy go.sum entry for rapid from the repo's go.sum so `go test` doesn't need network access.
	repoSum, err := os.ReadFile(filepath.Join("..", "..", "go.sum"))
	if err != nil {
		t.Fatalf("read repo go.sum: %v", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.sum"), repoSum, 0o644); err != nil {
		t.Fatal(err)
	}

	calculateTest := `package vekacceptance

import (
	"testing"

	"pgregory.net/rapid"
)

func TestCalculate(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Int32().Draw(t, "x")

		if Calculate(x) < 0 {
			t.Fatal("unexpected negative result")
		}
	})
}

func Calculate(x int32) int32 {
	if x == 847291537 {
		return -1
	}
	return 42
}

func TestSignedOverflow(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Int8Min(1).Draw(t, "x")
		if x+1 <= 0 {
			t.Fatal("int8 overflow")
		}
	})
}

func TestUnsignedWrapAndBool(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		flag := rapid.Bool().Draw(t, "flag")
		u := rapid.Uint8().Draw(t, "u")
		if !flag {
			t.Skip("skipping when flag is false")
		}
		if u == 0 && u-1 == 255 {
			t.Fatal("uint8 underflow")
		}
	})
}

func TestDivByZero(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		a := rapid.Int32Range(1, 100).Draw(t, "a")
		b := rapid.Int32Range(-5, 5).Draw(t, "b")
		_ = a / b
	})
}

func TestProvenProperty(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Int32Range(1, 1000).Draw(t, "x")
		y := doublePositive(x)
		if y < 2 || y > 2000 {
			t.Fatal("impossible")
		}
	})
}

func doublePositive(x int32) int32 {
	return x + x
}

func TestBoundedLoop(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		n := rapid.Int32Range(0, 5).Draw(t, "n")
		sum := int32(0)
		for i := int32(0); i < n; i++ {
			sum += i
		}
		if sum < 0 {
			t.Fatal("negative sum")
		}
	})
}

func TestUnknownUnsupported(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		s := rapid.String().Draw(t, "s")
		if len(s) < 0 {
			t.Fatal("impossible")
		}
	})
}

func TestSkipTerminatesPath(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Int8().Draw(t, "x")
		if x >= 0 {
			t.Skip("skipping non-negative")
			t.Fatal("unreachable after skip")
		}
		if x >= 0 {
			t.Fatal("impossible")
		}
	})
}

func TestTwoChecksOnOneLine(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) { _ = rapid.Bool().Draw(t, "a") }); rapid.Check(t, func(t *rapid.T) { _ = rapid.Bool().Draw(t, "b") })
}
`
	if err := os.WriteFile(filepath.Join(tmpDir, "calculate_test.go"), []byte(calculateTest), 0o644); err != nil {
		t.Fatal(err)
	}

	targets, err := loader.Load(tmpDir, []string{"./..."})
	if err != nil {
		t.Fatalf("loader.Load failed: %v", err)
	}

	byName := make(map[string]symexec.Result, len(targets))
	ctx := context.Background()
	cfg := symexec.DefaultConfig()

	for _, tgt := range targets {
		res := symexec.Check(ctx, tgt, cfg, verify.NewReplayFunc(ctx, tgt))
		byName[tgt.TestName] = res

		var buf bytes.Buffer
		report.FormatResult(&buf, tmpDir, res)
		t.Logf("\n%s", buf.String())
	}

	// 1. First acceptance test: TestCalculate
	{
		res, ok := byName["TestCalculate"]
		if !ok {
			t.Fatal("TestCalculate not discovered")
		}
		if res.Outcome != symexec.OutcomeFail {
			t.Fatalf("TestCalculate: expected FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
		if res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestCalculate: expected confirmed counterexample, got %+v", res.Counterexample)
		}
		if len(res.Counterexample.Draws) != 1 || res.Counterexample.Draws[0].Label != "x" || res.Counterexample.Draws[0].FormatValue() != "847291537" {
			t.Fatalf("TestCalculate: unexpected draws %+v", res.Counterexample.Draws)
		}
		if res.Counterexample.Reason != "unexpected negative result" {
			t.Fatalf("TestCalculate: expected reason %q, got %q", "unexpected negative result", res.Counterexample.Reason)
		}
		var out bytes.Buffer
		report.FormatResult(&out, tmpDir, res)
		formatted := out.String()
		for _, want := range []string{
			"FAIL", "TestCalculate", "calculate_test.go:",
			"Counterexample:", "x = 847291537",
			"Reason: unexpected negative result",
			"Concrete replay: confirmed",
		} {
			if !strings.Contains(formatted, want) {
				t.Errorf("TestCalculate formatted output missing %q:\n%s", want, formatted)
			}
		}
	}

	// 2. Signed int8 overflow: x = 127
	{
		res := byName["TestSignedOverflow"]
		if res.Outcome != symexec.OutcomeFail {
			t.Fatalf("TestSignedOverflow: expected FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
		if res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestSignedOverflow: expected confirmed replay")
		}
		if got := res.Counterexample.Draws[0].FormatValue(); got != "127" {
			t.Fatalf("TestSignedOverflow: expected x=127, got %s", got)
		}
	}

	// 3. Unsigned wrap + Bool + Skip: flag=true, u=0
	{
		res := byName["TestUnsignedWrapAndBool"]
		if res.Outcome != symexec.OutcomeFail {
			t.Fatalf("TestUnsignedWrapAndBool: expected FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
		if res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestUnsignedWrapAndBool: expected confirmed replay")
		}
		if len(res.Counterexample.Draws) != 2 ||
			res.Counterexample.Draws[0].FormatValue() != "true" ||
			res.Counterexample.Draws[1].FormatValue() != "0" {
			t.Fatalf("TestUnsignedWrapAndBool: unexpected draws %+v", res.Counterexample.Draws)
		}
	}

	// 4. Division by zero panic: b = 0
	{
		res := byName["TestDivByZero"]
		if res.Outcome != symexec.OutcomeFail {
			t.Fatalf("TestDivByZero: expected FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
		if res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestDivByZero: expected confirmed replay")
		}
		if len(res.Counterexample.Draws) != 2 || res.Counterexample.Draws[1].FormatValue() != "0" {
			t.Fatalf("TestDivByZero: expected b=0, got %+v", res.Counterexample.Draws)
		}
	}

	// 5. Proven property
	{
		res := byName["TestProvenProperty"]
		if res.Outcome != symexec.OutcomeProven {
			t.Fatalf("TestProvenProperty: expected PROVEN, got %v (details=%v)", res.Outcome, res.Details)
		}
	}

	// 6. Bounded loop
	{
		res := byName["TestBoundedLoop"]
		if res.Outcome != symexec.OutcomeBounded {
			t.Fatalf("TestBoundedLoop: expected BOUNDED, got %v (details=%v)", res.Outcome, res.Details)
		}
	}

	// 7. Unknown unsupported operation (rapid.String)
	{
		res := byName["TestUnknownUnsupported"]
		if res.Outcome != symexec.OutcomeUnknown {
			t.Fatalf("TestUnknownUnsupported: expected UNKNOWN, got %v (details=%v)", res.Outcome, res.Details)
		}
	}

	// 8. Skip strictly terminates path without executing subsequent t.Fatal
	{
		res := byName["TestSkipTerminatesPath"]
		if res.Outcome != symexec.OutcomeProven {
			t.Fatalf("TestSkipTerminatesPath: expected PROVEN, got %v (details=%v)", res.Outcome, res.Details)
		}
	}

	// 9. Multiple rapid.Check calls on the same line are all discovered
	{
		count := 0
		for _, tgt := range targets {
			if tgt.TestName == "TestTwoChecksOnOneLine" {
				count++
			}
		}
		if count != 2 {
			t.Fatalf("TestTwoChecksOnOneLine: expected 2 targets on same line, got %d", count)
		}
	}
}
