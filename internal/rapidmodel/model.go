package rapidmodel

import (
	"fmt"
	"go/types"
	"math"
	"strings"

	"github.com/cheetahbyte/vek/internal/smt"
	"golang.org/x/tools/go/ssa"
)

const RapidPkgPath = "pgregory.net/rapid"

// GenKind identifies the family of a supported Rapid generator.
type GenKind int

const (
	GenBool GenKind = iota
	GenSignedInt
	GenUnsignedInt
	GenString
	GenSlice
	GenSampledFrom
)

// GenSpec describes a supported Rapid generator and its domain bounds.
// When HasSymbolicBounds is true, MinExpr/MaxExpr hold the symbolic SMT bounds
// (and SMin/SMax or UMin/UMax are populated concretely from the Z3 model on counterexample extraction).
type GenSpec struct {
	Kind     GenKind
	TypeName string // e.g. "bool", "int32", "uint64", "byte"
	BitWidth int    // 1 for bool; 8, 16, 32, 64 for integers
	Signed   bool

	// Concrete inclusive domain bounds (always populated for constant bounds and ConcreteDraw).
	SMin int64
	SMax int64
	UMin uint64
	UMax uint64

	// Symbolic inclusive domain bounds (non-nil for integer generators).
	HasSymbolicBounds bool
	MinExpr           smt.Expr
	MaxExpr           smt.Expr

	// For GenString / GenSlice / GenSampledFrom:
	MinLen     int      // -1 if unspecified
	MaxLen     int      // -1 if unspecified
	ElemSpec   *GenSpec // element generator for GenSlice
	SampleSize int      // slice length for GenSampledFrom
}

// DrawEvent records a single symbolic draw in exact execution order.
type DrawEvent struct {
	Index      int      // 0-based draw order
	Label      string   // rapid label argument
	VarName    string   // SMT variable name for scalar/index drawn value
	MinVarName string   // optional SMT variable name for symbolic min bound
	MaxVarName string   // optional SMT variable name for symbolic max bound
	LenVarName    string   // optional SMT variable name for GenString/GenSlice length
	ElemVars      []string // optional SMT variable names for GenString bytes or GenSlice elements
	HiddenFromLog bool     // true for inner draws inside rapid.Custom (encoded in bitstream, not logged by rapid)
	Spec          GenSpec  // generator specification & domain bounds
}

// IsRapidPkg reports whether fn belongs to pgregory.net/rapid.
func IsRapidPkg(fn *ssa.Function) bool {
	if fn == nil {
		return false
	}
	if fn.Pkg != nil && fn.Pkg.Pkg != nil && fn.Pkg.Pkg.Path() == RapidPkgPath {
		return true
	}
	if orig := fn.Origin(); orig != nil && orig.Pkg != nil && orig.Pkg.Pkg != nil {
		return orig.Pkg.Pkg.Path() == RapidPkgPath
	}
	return false
}

// IsGeneratorDraw reports whether fn is (*pgregory.net/rapid.Generator[V]).Draw.
func IsGeneratorDraw(fn *ssa.Function) bool {
	if !IsRapidPkg(fn) || fn.Name() != "Draw" {
		return false
	}
	recv := fn.Signature.Recv()
	return recv != nil && strings.Contains(recv.Type().String(), "Generator[")
}

// IsGeneratorFilter reports whether fn is (*pgregory.net/rapid.Generator[V]).Filter.
func IsGeneratorFilter(fn *ssa.Function) bool {
	if !IsRapidPkg(fn) || fn.Name() != "Filter" {
		return false
	}
	recv := fn.Signature.Recv()
	return recv != nil && strings.Contains(recv.Type().String(), "Generator[")
}

// IsRapidTMethod reports whether fn is a method on *pgregory.net/rapid.T and returns its method name.
func IsRapidTMethod(fn *ssa.Function) (string, bool) {
	if !IsRapidPkg(fn) {
		return "", false
	}
	recv := fn.Signature.Recv()
	if recv == nil {
		return "", false
	}
	ptr, ok := recv.Type().(*types.Pointer)
	if !ok {
		return "", false
	}
	named, ok := ptr.Elem().(*types.Named)
	if !ok || named.Obj() == nil {
		return "", false
	}
	if named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == RapidPkgPath && named.Obj().Name() == "T" {
		return fn.Name(), true
	}
	return "", false
}

// ConstructorInfo describes the base integer type and bound mode of a rapid.* constructor.
type ConstructorInfo struct {
	Kind     GenKind
	TypeName string
	BitWidth int
	Signed   bool
	Mode     BoundMode
}

// BoundMode identifies how constructor arguments constrain an integer generator.
type BoundMode int

const (
	BoundNone BoundMode = iota
	BoundMin
	BoundMax
	BoundRange
)

// LookupConstructor resolves a supported rapid.* generator constructor by function name.
func LookupConstructor(name string, sizes types.Sizes) (ConstructorInfo, bool) {
	if name == "Bool" {
		return ConstructorInfo{Kind: GenBool, TypeName: "bool", BitWidth: 1}, true
	}

	intBits := 64
	ptrBits := 64
	if sizes != nil {
		intBits = int(sizes.Sizeof(types.Typ[types.Int]) * 8)
		ptrBits = int(sizes.Sizeof(types.Typ[types.Uintptr]) * 8)
	}

	type baseType struct {
		prefix   string
		typeName string
		width    int
		signed   bool
	}
	bases := []baseType{
		{"Byte", "byte", 8, false},
		{"Int8", "int8", 8, true},
		{"Int16", "int16", 16, true},
		{"Int32", "int32", 32, true},
		{"Int64", "int64", 64, true},
		{"Int", "int", intBits, true},
		{"Uint8", "uint8", 8, false},
		{"Uint16", "uint16", 16, false},
		{"Uint32", "uint32", 32, false},
		{"Uint64", "uint64", 64, false},
		{"Uintptr", "uintptr", ptrBits, false},
		{"Uint", "uint", intBits, false},
	}

	for _, b := range bases {
		var mode BoundMode
		switch name {
		case b.prefix:
			mode = BoundNone
		case b.prefix + "Min":
			mode = BoundMin
		case b.prefix + "Max":
			mode = BoundMax
		case b.prefix + "Range":
			mode = BoundRange
		default:
			continue
		}
		kind := GenUnsignedInt
		if b.signed {
			kind = GenSignedInt
		}
		return ConstructorInfo{
			Kind:     kind,
			TypeName: b.typeName,
			BitWidth: b.width,
			Signed:   b.signed,
			Mode:     mode,
		}, true
	}
	return ConstructorInfo{}, false
}

// BuildSymbolicGenSpec constructs a GenSpec with constant or symbolic SMT bound expressions.
func BuildSymbolicGenSpec(info ConstructorInfo, minExpr, maxExpr smt.Expr) (GenSpec, error) {
	if info.Kind == GenBool {
		return GenSpec{
			Kind:     GenBool,
			TypeName: "bool",
			BitWidth: 1,
		}, nil
	}

	if info.Signed {
		smin, smax := SignedLimits(info.BitWidth)
		loExpr := smt.Expr(smt.NewSignedBVLit(smin, info.BitWidth))
		hiExpr := smt.Expr(smt.NewSignedBVLit(smax, info.BitWidth))
		switch info.Mode {
		case BoundMin:
			loExpr = minExpr
		case BoundMax:
			hiExpr = maxExpr
		case BoundRange:
			loExpr = minExpr
			hiExpr = maxExpr
		}

		loLit, loConst := loExpr.(smt.BVLit)
		hiLit, hiConst := hiExpr.(smt.BVLit)
		if loConst && hiConst {
			lo := smt.SignExtendValue(loLit.Value, info.BitWidth)
			hi := smt.SignExtendValue(hiLit.Value, info.BitWidth)
			if lo > hi {
				return GenSpec{}, fmt.Errorf("invalid integer range [%d, %d]", lo, hi)
			}
			return GenSpec{
				Kind:     GenSignedInt,
				TypeName: info.TypeName,
				BitWidth: info.BitWidth,
				Signed:   true,
				SMin:     lo,
				SMax:     hi,
				MinExpr:  loExpr,
				MaxExpr:  hiExpr,
			}, nil
		}

		return GenSpec{
			Kind:              GenSignedInt,
			TypeName:          info.TypeName,
			BitWidth:          info.BitWidth,
			Signed:            true,
			HasSymbolicBounds: true,
			MinExpr:           loExpr,
			MaxExpr:           hiExpr,
		}, nil
	}

	umin := uint64(0)
	umax := UnsignedMax(info.BitWidth)
	loExpr := smt.Expr(smt.NewBVLit(umin, info.BitWidth))
	hiExpr := smt.Expr(smt.NewBVLit(umax, info.BitWidth))
	switch info.Mode {
	case BoundMin:
		loExpr = minExpr
	case BoundMax:
		hiExpr = maxExpr
	case BoundRange:
		loExpr = minExpr
		hiExpr = maxExpr
	}

	loLit, loConst := loExpr.(smt.BVLit)
	hiLit, hiConst := hiExpr.(smt.BVLit)
	if loConst && hiConst {
		if loLit.Value > hiLit.Value {
			return GenSpec{}, fmt.Errorf("invalid integer range [%d, %d]", loLit.Value, hiLit.Value)
		}
		return GenSpec{
			Kind:     GenUnsignedInt,
			TypeName: info.TypeName,
			BitWidth: info.BitWidth,
			Signed:   false,
			UMin:     loLit.Value,
			UMax:     hiLit.Value,
			MinExpr:  loExpr,
			MaxExpr:  hiExpr,
		}, nil
	}

	return GenSpec{
		Kind:              GenUnsignedInt,
		TypeName:          info.TypeName,
		BitWidth:          info.BitWidth,
		Signed:            false,
		HasSymbolicBounds: true,
		MinExpr:           loExpr,
		MaxExpr:           hiExpr,
	}, nil
}

// SignedLimits returns the min and max int64 values for a signed bit width.
func SignedLimits(width int) (int64, int64) {
	switch width {
	case 8:
		return math.MinInt8, math.MaxInt8
	case 16:
		return math.MinInt16, math.MaxInt16
	case 32:
		return math.MinInt32, math.MaxInt32
	case 64:
		return math.MinInt64, math.MaxInt64
	default:
		panic(fmt.Sprintf("unsupported signed width %d", width))
	}
}

// UnsignedMax returns the max uint64 value for an unsigned bit width.
func UnsignedMax(width int) uint64 {
	switch width {
	case 8:
		return math.MaxUint8
	case 16:
		return math.MaxUint16
	case 32:
		return math.MaxUint32
	case 64:
		return math.MaxUint64
	default:
		panic(fmt.Sprintf("unsupported unsigned width %d", width))
	}
}
