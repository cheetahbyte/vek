package smt

import (
	"context"
	"testing"
)

func TestZ3SignedAndUnsignedBitvectors(t *testing.T) {
	z, err := NewZ3(Z3Options{})
	if err != nil {
		t.Fatalf("NewZ3 failed: %v", err)
	}
	defer z.Close()

	ctx := context.Background()

	// Needle in a haystack: int32 x == 847291537
	x := Var{Name: "x", Sort_: BVSort(32)}
	if err := z.DeclareConst(x); err != nil {
		t.Fatal(err)
	}
	if err := z.Push(); err != nil {
		t.Fatal(err)
	}
	if err := z.Assert(Eq(x, NewSignedBVLit(847291537, 32))); err != nil {
		t.Fatal(err)
	}
	status, err := z.CheckSat(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if status != StatusSat {
		t.Fatalf("expected sat, got %v", status)
	}
	vals, err := z.GetValues(ctx, []Var{x})
	if err != nil {
		t.Fatal(err)
	}
	if got := int32(vals["x"].Signed()); got != 847291537 {
		t.Fatalf("expected 847291537, got %d", got)
	}
	if err := z.Pop(); err != nil {
		t.Fatal(err)
	}

	// Signed wraparound overflow: int8 a > 0 && a + 1 < 0  =>  a == 127
	a := Var{Name: "a", Sort_: BVSort(8)}
	if err := z.Push(); err != nil {
		t.Fatal(err)
	}
	if err := z.DeclareConst(a); err != nil {
		t.Fatal(err)
	}
	zero8 := NewSignedBVLit(0, 8)
	one8 := NewSignedBVLit(1, 8)
	if err := z.Assert(And(
		BVSGt(a, zero8),
		BVSLt(BVAdd(a, one8), zero8),
	)); err != nil {
		t.Fatal(err)
	}
	status, err = z.CheckSat(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if status != StatusSat {
		t.Fatalf("expected sat for int8 overflow, got %v", status)
	}
	vals, err = z.GetValues(ctx, []Var{a})
	if err != nil {
		t.Fatal(err)
	}
	if got := int8(vals["a"].Signed()); got != 127 {
		t.Fatalf("expected 127, got %d", got)
	}
	if err := z.Pop(); err != nil {
		t.Fatal(err)
	}
}
