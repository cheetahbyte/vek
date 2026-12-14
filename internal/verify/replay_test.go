package verify

import (
	"go/token"
	"math"
	"testing"

	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/smt"
	"github.com/cheetahbyte/vek/internal/symexec"
)

func TestVerifyReplayOutputStrictMatching(t *testing.T) {
	int32Spec := rapidmodel.GenSpec{
		Kind: rapidmodel.GenSignedInt, TypeName: "int32", BitWidth: 32, Signed: true,
		SMin: math.MinInt32, SMax: math.MaxInt32,
	}
	failFile := "/tmp/vek-replay-123.fail"

	makeDraw := func(idx int, label string, v int32) symexec.ConcreteDraw {
		return symexec.ConcreteDraw{
			Index: idx, Label: label, Spec: int32Spec,
			Value: smt.Value{Sort: smt.BVSort(32), Uint64: uint64(uint32(v))},
		}
	}

	t.Run("rejects substring draw match (1 vs 10)", func(t *testing.T) {
		out := `=== RUN   TestFoo
    foo_test.go:10: [rapid] failed after 0 tests: bad
        To reproduce, specify -run="^TestFoo$" -rapid.failfile="/tmp/vek-replay-123.fail"
        Failed test output:
    foo_test.go:11: [rapid] draw x: 10
    foo_test.go:14: bad
--- FAIL: TestFoo`
		cand := symexec.Counterexample{
			Draws:   []symexec.ConcreteDraw{makeDraw(0, "x", 1)},
			FailPos: token.Position{Filename: "/a/b/foo_test.go", Line: 14},
		}
		ok, _, err := verifyReplayOutput(out, failFile, cand)
		if err != nil {
			t.Fatal(err)
		}
		if ok {
			t.Fatal("expected mismatch for draw 1 vs 10, but replay confirmed")
		}
	})

	t.Run("rejects reversed draw order", func(t *testing.T) {
		out := `=== RUN   TestFoo
    foo_test.go:10: [rapid] failed after 0 tests: bad
        To reproduce, specify -run="^TestFoo$" -rapid.failfile="/tmp/vek-replay-123.fail"
        Failed test output:
    foo_test.go:11: [rapid] draw b: 2
    foo_test.go:12: [rapid] draw a: 1
    foo_test.go:14: bad
--- FAIL: TestFoo`
		cand := symexec.Counterexample{
			Draws:   []symexec.ConcreteDraw{makeDraw(0, "a", 1), makeDraw(1, "b", 2)},
			FailPos: token.Position{Filename: "/a/b/foo_test.go", Line: 14},
		}
		ok, _, err := verifyReplayOutput(out, failFile, cand)
		if err != nil {
			t.Fatal(err)
		}
		if ok {
			t.Fatal("expected mismatch for reversed draw order, but replay confirmed")
		}
	})

	t.Run("rejects prefix line match (14 vs 140)", func(t *testing.T) {
		out := `=== RUN   TestFoo
    foo_test.go:10: [rapid] failed after 0 tests: bad
        To reproduce, specify -run="^TestFoo$" -rapid.failfile="/tmp/vek-replay-123.fail"
        Failed test output:
    foo_test.go:11: [rapid] draw x: 1
    foo_test.go:140: bad
--- FAIL: TestFoo`
		cand := symexec.Counterexample{
			Draws:   []symexec.ConcreteDraw{makeDraw(0, "x", 1)},
			FailPos: token.Position{Filename: "/a/b/foo_test.go", Line: 14},
		}
		ok, _, err := verifyReplayOutput(out, failFile, cand)
		if err != nil {
			t.Fatal(err)
		}
		if ok {
			t.Fatal("expected mismatch for line 14 vs 140, but replay confirmed")
		}
	})

	t.Run("accepts exact ordered draws and failure location", func(t *testing.T) {
		out := `=== RUN   TestFoo
    foo_test.go:10: [rapid] failed after 0 tests: bad
        To reproduce, specify -run="^TestFoo$" -rapid.failfile="/tmp/vek-replay-123.fail"
        Failed test output:
    foo_test.go:11: [rapid] draw a: 1
    foo_test.go:12: [rapid] draw b: 2
    foo_test.go:14: bad
--- FAIL: TestFoo`
		cand := symexec.Counterexample{
			Draws:   []symexec.ConcreteDraw{makeDraw(0, "a", 1), makeDraw(1, "b", 2)},
			FailPos: token.Position{Filename: "/a/b/foo_test.go", Line: 14},
		}
		ok, _, err := verifyReplayOutput(out, failFile, cand)
		if err != nil {
			t.Fatal(err)
		}
		if !ok {
			t.Fatal("expected exact match to confirm")
		}
	})
}
