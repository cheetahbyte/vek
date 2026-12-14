package rapidmodel

import (
	"fmt"
	"go/types"
	"math"
	"strings"

	"golang.org/x/tools/go/ssa"
)

const RapidPkgPath = "pgregory.net/rapid"

// GenKind identifies the family of a supported Rapid generator.
type GenKind int

const (
	GenBool GenKind = iota
	GenSignedInt
	GenUnsignedInt
)

// GenSpec describes a supported v0.1 Rapid generator and its exact domain bounds.
type GenSpec struct {
	Kind     GenKind
	TypeName string // e.g. "bool", "int32", "uint64", "byte"
	BitWidth int    // 1 for bool; 8, 16, 32, 64 for integers
	Signed   bool

	// Inclusive domain bounds for integer generators.
	SMin int64
	SMax int64
	UMin uint64
	UMax uint64
}

// DrawEvent records a single symbolic draw in exact execution order.
type DrawEvent struct {
	Index   int     // 0-based draw order
	Label   string  // rapid label argument
	VarName string  // SMT variable name
	Spec    GenSpec // generator specification & domain bounds
}

// IsRapidPkg reports whether fn belongs to pgregory.net/rapid.
func IsRapidPkg(fn *ssa.Function) bool {
	if fn == nil {
		return false
	}
	if fn.Pkg != nil && fn.Pkg.Pkg != nil && fn.Pkg.Pkg.Path() == RapidPkgPath {
		return true
	}
	// Instantiated generic methods (e.g. (*Generator[int32]).Draw) may have Origin() in rapid.
	if orig := fn.Origin(); orig != nil && orig.Pkg != nil && orig.Pkg.Pkg != nil {
		return orig.Pkg.Pkg.Path() == RapidPkgPath
	}
	return false
}

// IsGeneratorDraw reports whether fn is (*pgregory.net/rapid.Generator[V]).Draw.
func IsGeneratorDraw(fn *ssa.Function) bool {
	if !IsRapidPkg(fn) {
		return false
	}
	if fn.Name() != "Draw" {
		return false
	}
	recv := fn.Signature.Recv()
	if recv == nil {
		return false
	}
	return strings.Contains(recv.Type().String(), "Generator[")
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
	Mode     BoundMode // None, Min, Max, Range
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
// Returns (info, true) if supported in v0.1, or (_, false) if unsupported.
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

// BuildGenSpec constructs a concrete GenSpec given constructor info and optional constant bounds.
func BuildGenSpec(info ConstructorInfo, arg0, arg1 uint64) (GenSpec, error) {
	if info.Kind == GenBool {
		return GenSpec{
			Kind:     GenBool,
			TypeName: "bool",
			BitWidth: 1,
		}, nil
	}

	if info.Signed {
		smin, smax := signedLimits(info.BitWidth)
		switch info.Mode {
		case BoundNone:
			// full range
		case BoundMin:
			smin = signExtend(arg0, info.BitWidth)
		case BoundMax:
			smax = signExtend(arg0, info.BitWidth)
		case BoundRange:
			smin = signExtend(arg0, info.BitWidth)
			smax = signExtend(arg1, info.BitWidth)
		}
		if smin > smax {
			return GenSpec{}, fmt.Errorf("invalid signed range [%d, %d]", smin, smax)
		}
		return GenSpec{
			Kind:     GenSignedInt,
			TypeName: info.TypeName,
			BitWidth: info.BitWidth,
			Signed:   true,
			SMin:     smin,
			SMax:     smax,
		}, nil
	}

	umin := uint64(0)
	umax := unsignedMax(info.BitWidth)
	switch info.Mode {
	case BoundNone:
		// full range
	case BoundMin:
		umin = maskBits(arg0, info.BitWidth)
	case BoundMax:
		umax = maskBits(arg0, info.BitWidth)
	case BoundRange:
		umin = maskBits(arg0, info.BitWidth)
		umax = maskBits(arg1, info.BitWidth)
	}
	if umin > umax {
		return GenSpec{}, fmt.Errorf("invalid unsigned range [%d, %d]", umin, umax)
	}
	return GenSpec{
		Kind:     GenUnsignedInt,
		TypeName: info.TypeName,
		BitWidth: info.BitWidth,
		Signed:   false,
		UMin:     umin,
		UMax:     umax,
	}, nil
}

func signedLimits(width int) (int64, int64) {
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

func unsignedMax(width int) uint64 {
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

func maskBits(v uint64, width int) uint64 {
	if width >= 64 {
		return v
	}
	return v & ((uint64(1) << width) - 1)
}

func signExtend(v uint64, width int) int64 {
	v = maskBits(v, width)
	if width >= 64 {
		return int64(v)
	}
	shift := 64 - width
	return int64(v<<shift) >> shift
}
