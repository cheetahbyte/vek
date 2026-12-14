package main

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"github.com/cheetahbyte/vek/internal/loader"
	"github.com/cheetahbyte/vek/internal/symexec"
	"github.com/cheetahbyte/vek/internal/verify"
)

func TestV02Features(t *testing.T) {
	tmpDir := t.TempDir()

	goMod := "module example.com/vekv02\n\ngo 1.24\n\nrequire pgregory.net/rapid v1.3.0\n"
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

	src := `package vekv02

import (
	"testing"

	"pgregory.net/rapid"
)

type point struct {
	x int32
	y int32
}

func (p *point) move(dx, dy int32) {
	p.x += dx
	p.y += dy
}

func TestStructAndLocalAllocFail(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		dx := rapid.Int32Range(-1000, 1000).Draw(t, "dx")
		dy := rapid.Int32Range(-1000, 1000).Draw(t, "dy")
		p := &point{x: 10, y: 20}
		p.move(dx, dy)
		if p.x == 543 && p.y == -321 {
			t.Fatal("hit secret point")
		}
	})
}

func TestStructProven(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		a := rapid.Int32Range(1, 100).Draw(t, "a")
		p := point{x: a, y: a}
		if p.x != p.y {
			t.Fatal("impossible")
		}
	})
}

func TestDependentBoundsFail(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		lo := rapid.Int32Range(0, 100).Draw(t, "lo")
		hi := rapid.Int32Range(lo, 200).Draw(t, "hi")
		x := rapid.Int32Range(lo, hi).Draw(t, "x")
		if x == 137 && lo == 42 && hi == 180 {
			t.Fatal("hit dependent triple")
		}
	})
}

func TestDependentBoundsProven(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		lo := rapid.Int32Range(0, 100).Draw(t, "lo")
		hi := rapid.Int32Range(lo, 200).Draw(t, "hi")
		x := rapid.Int32Range(lo, hi).Draw(t, "x")
		if x < lo || x > hi {
			t.Fatal("out of dependent bounds")
		}
	})
}

func TestClosureCaptureReadOnly(t *testing.T) {
	limit := int32(500)
	gen := rapid.Int32Range(0, 1000)
	rapid.Check(t, func(t *rapid.T) {
		x := gen.Draw(t, "x")
		if x == limit+7 {
			t.Fatal("hit captured limit+7")
		}
	})
}

func TestClosureCaptureMutatedIsUnknown(t *testing.T) {
	count := int32(0)
	rapid.Check(t, func(t *rapid.T) {
		_ = rapid.Int32().Draw(t, "x")
		count++
		if count > 10 {
			t.Fatal("mutated across iterations")
		}
	})
}

func TestRapidFilterProven(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		even := rapid.Int32Range(0, 100).Filter(func(v int32) bool { return v%2 == 0 }).Draw(t, "even")
		if even%2 != 0 {
			t.Fatal("filter violated")
		}
	})
}

func TestSubtestMakeCheck(t *testing.T) {
	t.Run("needle", rapid.MakeCheck(func(t *rapid.T) {
		x := rapid.Int32Range(0, 100000).Draw(t, "x")
		if x == 77777 {
			t.Fatal("found subtest needle")
		}
	}))
}

func TestVacuousFilterIsUnknown(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		_ = rapid.Int().Filter(func(i int) bool { return false }).Draw(t, "i")
	})
}

func TestVacuousSkipIsUnknown(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		_ = rapid.Int32().Draw(t, "x")
		t.Skip("always skipped")
	})
}
`
	if err := os.WriteFile(filepath.Join(tmpDir, "v02_test.go"), []byte(src), 0o644); err != nil {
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
	}

	assertOutcome := func(name string, want symexec.Outcome) {
		t.Helper()
		res, ok := byName[name]
		if !ok {
			t.Fatalf("target %s not discovered", name)
		}
		if res.Outcome != want {
			t.Fatalf("%s: expected %v, got %v (details=%v, ce=%+v)", name, want, res.Outcome, res.Details, res.Counterexample)
		}
		if want == symexec.OutcomeFail && (res.Counterexample == nil || !res.Counterexample.ReplayConfirm) {
			t.Fatalf("%s: expected concretely confirmed replay", name)
		}
	}

	assertOutcome("TestStructAndLocalAllocFail", symexec.OutcomeFail)
	assertOutcome("TestStructProven", symexec.OutcomeProven)
	assertOutcome("TestDependentBoundsFail", symexec.OutcomeFail)
	assertOutcome("TestDependentBoundsProven", symexec.OutcomeProven)
	assertOutcome("TestClosureCaptureReadOnly", symexec.OutcomeFail)
	assertOutcome("TestClosureCaptureMutatedIsUnknown", symexec.OutcomeUnknown)
	assertOutcome("TestRapidFilterProven", symexec.OutcomeProven)
	assertOutcome("TestSubtestMakeCheck/needle", symexec.OutcomeFail)
	assertOutcome("TestVacuousFilterIsUnknown", symexec.OutcomeUnknown)
	assertOutcome("TestVacuousSkipIsUnknown", symexec.OutcomeUnknown)
}
