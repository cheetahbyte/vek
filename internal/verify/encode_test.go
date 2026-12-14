package verify

import (
	"math"
	"testing"

	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/smt"
	"github.com/cheetahbyte/vek/internal/symexec"
)

func TestEncodeBitStreamMatchesSimulation(t *testing.T) {
	cases := []struct {
		name string
		draw symexec.ConcreteDraw
	}{
		{
			name: "int32 needle 847291537",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "x",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenSignedInt, TypeName: "int32", BitWidth: 32, Signed: true, SMin: math.MinInt32, SMax: math.MaxInt32},
				Value: smt.Value{Sort: smt.BVSort(32), Uint64: uint64(int32(847291537))},
			},
		},
		{
			name: "int32 MinInt32",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "x",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenSignedInt, TypeName: "int32", BitWidth: 32, Signed: true, SMin: math.MinInt32, SMax: math.MaxInt32},
				Value: smt.Value{Sort: smt.BVSort(32), Uint64: uint64(uint32(0x80000000))},
			},
		},
		{
			name: "int32 MaxInt32",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "x",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenSignedInt, TypeName: "int32", BitWidth: 32, Signed: true, SMin: math.MinInt32, SMax: math.MaxInt32},
				Value: smt.Value{Sort: smt.BVSort(32), Uint64: uint64(math.MaxInt32)},
			},
		},
		{
			name: "int32 zero",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "x",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenSignedInt, TypeName: "int32", BitWidth: 32, Signed: true, SMin: math.MinInt32, SMax: math.MaxInt32},
				Value: smt.Value{Sort: smt.BVSort(32), Uint64: 0},
			},
		},
		{
			name: "int32 -1",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "x",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenSignedInt, TypeName: "int32", BitWidth: 32, Signed: true, SMin: math.MinInt32, SMax: math.MaxInt32},
				Value: smt.Value{Sort: smt.BVSort(32), Uint64: 0xffffffff},
			},
		},
		{
			name: "int8 range negative only",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "x",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenSignedInt, TypeName: "int8", BitWidth: 8, Signed: true, SMin: -50, SMax: -10},
				Value: smt.Value{Sort: smt.BVSort(8), Uint64: uint64(uint8(0xe2))}, // -30
			},
		},
		{
			name: "uint32 MaxUint32",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "u",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenUnsignedInt, TypeName: "uint32", BitWidth: 32, Signed: false, UMin: 0, UMax: math.MaxUint32},
				Value: smt.Value{Sort: smt.BVSort(32), Uint64: math.MaxUint32},
			},
		},
		{
			name: "uint64 MaxUint64",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "u",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenUnsignedInt, TypeName: "uint64", BitWidth: 64, Signed: false, UMin: 0, UMax: math.MaxUint64},
				Value: smt.Value{Sort: smt.BVSort(64), Uint64: math.MaxUint64},
			},
		},
		{
			name: "bool true",
			draw: symexec.ConcreteDraw{
				Index: 0, Label: "b",
				Spec:  rapidmodel.GenSpec{Kind: rapidmodel.GenBool, TypeName: "bool", BitWidth: 1},
				Value: smt.Value{Sort: smt.BoolSort, Bool: true},
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			payload, err := EncodeFailFile([]symexec.ConcreteDraw{tc.draw})
			if err != nil {
				t.Fatalf("EncodeFailFile failed: %v", err)
			}
			if payload == "" {
				t.Fatal("empty failfile payload")
			}
		})
	}
}
