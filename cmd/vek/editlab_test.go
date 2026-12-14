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

// TestEditlabAcceptance verifies the end-to-end file-editing acceptance milestone:
//   - Discovers unmodified Rapid properties using rapid.String() and stdlib strings.*
//   - Symbolically finds the overlapping-match bug in buggyEdit (strings.Count == 1 vs Index != LastIndex)
//   - Concretely reproduces the counterexample via rapid's native failfile replay
//   - Verifies the corrected fixedEdit implementation as BOUNDED (explicitly not PROVEN)
//   - Also verifies rapid.SampledFrom, rapid.SliceOf, and rapid.Custom with concrete replay
func TestEditlabAcceptance(t *testing.T) {
	tmpDir := t.TempDir()

	goMod := "module example.com/editlab\n\ngo 1.24\n\nrequire pgregory.net/rapid v1.3.0\n"
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatal(err)
	}
	repoSum, err := os.ReadFile(filepath.Join("..", "..", "go.sum"))
	if err != nil {
		t.Fatalf("read repo go.sum: %v", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.sum"), repoSum, 0o644); err != nil {
		t.Fatal(err)
	}

	editlabSrc := `package editlab

import (
	"strings"
	"testing"

	"pgregory.net/rapid"
)

// buggyEdit uses strings.Count to check uniqueness, which misses overlapping matches
// (e.g. file="aaa", old="aa": Count==1, yet Index==0 != LastIndex==1).
func buggyEdit(file, old, replacement string) (string, bool) {
	if old == "" {
		return file, false
	}
	if strings.Count(file, old) != 1 {
		return file, false
	}
	return strings.Replace(file, old, replacement, 1), true
}

// fixedEdit verifies uniqueness via Index == LastIndex, rejecting overlapping matches.
func fixedEdit(file, old, replacement string) (string, bool) {
	if old == "" {
		return file, false
	}
	first := strings.Index(file, old)
	if first < 0 || strings.LastIndex(file, old) != first {
		return file, false
	}
	return strings.Replace(file, old, replacement, 1), true
}

func TestBuggyEdit(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		file := rapid.String().Draw(t, "file")
		old := rapid.String().Draw(t, "old")
		replacement := rapid.String().Draw(t, "replacement")

		_, ok := buggyEdit(file, old, replacement)
		if ok && old != "" {
			first := strings.Index(file, old)
			last := strings.LastIndex(file, old)
			if first != last {
				t.Fatal("ambiguous replacement accepted")
			}
		}
	})
}

func TestFixedEdit(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		file := rapid.String().Draw(t, "file")
		old := rapid.String().Draw(t, "old")
		replacement := rapid.String().Draw(t, "replacement")

		out, ok := fixedEdit(file, old, replacement)
		if ok && old != "" {
			first := strings.Index(file, old)
			last := strings.LastIndex(file, old)
			if first != last {
				t.Fatal("ambiguous replacement accepted")
			}
			if len(out) != len(file)-len(old)+len(replacement) {
				t.Fatal("unexpected output length")
			}
		}
	})
}

func TestSampledFromFail(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		mode := rapid.SampledFrom([]string{"read", "write", "admin"}).Draw(t, "mode")
		if mode == "admin" {
			t.Fatal("unexpected admin mode")
		}
	})
}

func TestSliceOfFail(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		xs := rapid.SliceOfN(rapid.Int8Range(0, 10), 2, 4).Draw(t, "xs")
		if xs[0] == 7 && xs[1] == 9 {
			t.Fatal("hit slice pattern [7, 9]")
		}
	})
}

func drawPair(t *rapid.T) int32 {
	a := rapid.Int32Range(0, 50).Draw(t, "a")
	b := rapid.Int32Range(0, 50).Draw(t, "b")
	return a + b
}

func TestCustomGenFail(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		sum := rapid.Custom(drawPair).Draw(t, "sum")
		if sum == 99 {
			t.Fatal("hit custom sum 99")
		}
	})
}
`
	if err := os.WriteFile(filepath.Join(tmpDir, "edit_test.go"), []byte(editlabSrc), 0o644); err != nil {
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

	// 1. TestBuggyEdit: FAIL + concretely confirmed overlapping match!
	{
		res, ok := byName["TestBuggyEdit"]
		if !ok {
			t.Fatal("TestBuggyEdit not discovered")
		}
		if res.Outcome != symexec.OutcomeFail {
			t.Fatalf("TestBuggyEdit: expected FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
		if res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestBuggyEdit: expected confirmed concrete replay, got %+v", res.Counterexample)
		}
		if res.Counterexample.Reason != "ambiguous replacement accepted" {
			t.Fatalf("TestBuggyEdit: unexpected reason %q", res.Counterexample.Reason)
		}
		file := res.Counterexample.Draws[0].StrVal
		old := res.Counterexample.Draws[1].StrVal
		if strings.Count(file, old) != 1 || strings.Index(file, old) == strings.LastIndex(file, old) {
			t.Fatalf("TestBuggyEdit: counterexample (%q, %q) is not an overlapping match", file, old)
		}
	}

	// 2. TestFixedEdit: BOUNDED (explicitly NOT PROVEN!)
	{
		res := byName["TestFixedEdit"]
		if res.Outcome != symexec.OutcomeBounded {
			t.Fatalf("TestFixedEdit: expected BOUNDED, got %v (details=%v, ce=%+v)", res.Outcome, res.Details, res.Counterexample)
		}
	}

	// 3. TestSampledFromFail: FAIL + concretely confirmed
	{
		res := byName["TestSampledFromFail"]
		if res.Outcome != symexec.OutcomeFail || res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestSampledFromFail: expected confirmed FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
	}

	// 4. TestSliceOfFail: FAIL + concretely confirmed
	{
		res := byName["TestSliceOfFail"]
		if res.Outcome != symexec.OutcomeFail || res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestSliceOfFail: expected confirmed FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
	}

	// 5. TestCustomGenFail: FAIL + concretely confirmed
	{
		res := byName["TestCustomGenFail"]
		if res.Outcome != symexec.OutcomeFail || res.Counterexample == nil || !res.Counterexample.ReplayConfirm {
			t.Fatalf("TestCustomGenFail: expected confirmed FAIL, got %v (details=%v)", res.Outcome, res.Details)
		}
	}
}
