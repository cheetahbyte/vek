package smt

import (
	"fmt"
	"math/bits"
	"strings"
)

// Sort represents an SMT-LIB2 sort.
type Sort struct {
	Kind  SortKind
	Width int // bit width for SortBV (8, 16, 32, 64)
}

// SortKind enumerates supported SMT-LIB2 sorts.
type SortKind int

const (
	SortBool SortKind = iota
	SortBV
)

// BoolSort is the SMT-LIB2 Bool sort.
var BoolSort = Sort{Kind: SortBool}

// BVSort returns a fixed-width bitvector sort.
func BVSort(width int) Sort {
	if width <= 0 || width > 64 {
		panic(fmt.Sprintf("smt: invalid bitvector width %d", width))
	}
	return Sort{Kind: SortBV, Width: width}
}

// SMT returns the SMT-LIB2 representation of the sort.
func (s Sort) SMT() string {
	switch s.Kind {
	case SortBool:
		return "Bool"
	case SortBV:
		return fmt.Sprintf("(_ BitVec %d)", s.Width)
	default:
		panic(fmt.Sprintf("smt: unknown sort kind %d", s.Kind))
	}
}

// Expr represents an SMT-LIB2 expression.
type Expr interface {
	Sort() Sort
	SMT() string
}

// Var is a symbolic constant (SMT-LIB2 declare-const).
type Var struct {
	Name  string
	Sort_ Sort
}

func (v Var) Sort() Sort  { return v.Sort_ }
func (v Var) SMT() string { return v.Name }

// BoolLit is a boolean literal.
type BoolLit bool

func (b BoolLit) Sort() Sort { return BoolSort }
func (b BoolLit) SMT() string {
	if b {
		return "true"
	}
	return "false"
}

// BVLit is a bitvector literal storing its raw unsigned bit pattern masked to Width.
type BVLit struct {
	Value uint64
	Width int
}

// NewBVLit constructs a bitvector literal masked to width bits.
func NewBVLit(val uint64, width int) BVLit {
	return BVLit{
		Value: maskBits(val, width),
		Width: width,
	}
}

// NewSignedBVLit constructs a bitvector literal from a signed int64 value.
func NewSignedBVLit(val int64, width int) BVLit {
	return NewBVLit(uint64(val), width)
}

func (b BVLit) Sort() Sort { return BVSort(b.Width) }
func (b BVLit) SMT() string {
	return fmt.Sprintf("(_ bv%d %d)", b.Value, b.Width)
}

func maskBits(v uint64, width int) uint64 {
	if width >= 64 {
		return v
	}
	return v & ((uint64(1) << width) - 1)
}

// SignExtendValue interprets raw bit-pattern v of width bits as a signed int64.
func SignExtendValue(v uint64, width int) int64 {
	v = maskBits(v, width)
	if width >= 64 {
		return int64(v)
	}
	shift := 64 - width
	return int64(v<<shift) >> shift
}

type appExpr struct {
	op   string
	args []Expr
	sort Sort
}

func (a appExpr) Sort() Sort { return a.sort }
func (a appExpr) SMT() string {
	var b strings.Builder
	b.WriteByte('(')
	b.WriteString(a.op)
	for _, arg := range a.args {
		b.WriteByte(' ')
		b.WriteString(arg.SMT())
	}
	b.WriteByte(')')
	return b.String()
}

func app(op string, sort Sort, args ...Expr) Expr {
	return appExpr{op: op, args: args, sort: sort}
}

// Boolean operations.

func Not(x Expr) Expr {
	if lit, ok := x.(BoolLit); ok {
		return BoolLit(!lit)
	}
	return app("not", BoolSort, x)
}

func And(xs ...Expr) Expr {
	if len(xs) == 0 {
		return BoolLit(true)
	}
	if len(xs) == 1 {
		return xs[0]
	}
	return app("and", BoolSort, xs...)
}

func Or(xs ...Expr) Expr {
	if len(xs) == 0 {
		return BoolLit(false)
	}
	if len(xs) == 1 {
		return xs[0]
	}
	return app("or", BoolSort, xs...)
}

func Eq(a, b Expr) Expr       { return app("=", BoolSort, a, b) }
func Distinct(a, b Expr) Expr { return app("distinct", BoolSort, a, b) }
func Ite(cond, t, f Expr) Expr {
	return app("ite", t.Sort(), cond, t, f)
}

// Bitvector unary operations.

func BVNeg(x Expr) Expr { return app("bvneg", x.Sort(), x) }
func BVNot(x Expr) Expr { return app("bvnot", x.Sort(), x) }

// Bitvector binary operations.

func BVAdd(a, b Expr) Expr  { return app("bvadd", a.Sort(), a, b) }
func BVSub(a, b Expr) Expr  { return app("bvsub", a.Sort(), a, b) }
func BVMul(a, b Expr) Expr  { return app("bvmul", a.Sort(), a, b) }
func BVSDiv(a, b Expr) Expr { return app("bvsdiv", a.Sort(), a, b) }
func BVUDiv(a, b Expr) Expr { return app("bvudiv", a.Sort(), a, b) }
func BVSRem(a, b Expr) Expr { return app("bvsrem", a.Sort(), a, b) }
func BVURem(a, b Expr) Expr { return app("bvurem", a.Sort(), a, b) }
func BVAnd(a, b Expr) Expr  { return app("bvand", a.Sort(), a, b) }
func BVOr(a, b Expr) Expr   { return app("bvor", a.Sort(), a, b) }
func BVXor(a, b Expr) Expr  { return app("bvxor", a.Sort(), a, b) }
func BVShl(a, b Expr) Expr  { return app("bvshl", a.Sort(), a, b) }
func BVLShr(a, b Expr) Expr { return app("bvlshr", a.Sort(), a, b) }
func BVAShr(a, b Expr) Expr { return app("bvashr", a.Sort(), a, b) }

// Bitvector comparisons.

func BVSLt(a, b Expr) Expr { return app("bvslt", BoolSort, a, b) }
func BVSLe(a, b Expr) Expr { return app("bvsle", BoolSort, a, b) }
func BVSGt(a, b Expr) Expr { return app("bvsgt", BoolSort, a, b) }
func BVSGe(a, b Expr) Expr { return app("bvsge", BoolSort, a, b) }
func BVULt(a, b Expr) Expr { return app("bvult", BoolSort, a, b) }
func BVULe(a, b Expr) Expr { return app("bvule", BoolSort, a, b) }
func BVUGt(a, b Expr) Expr { return app("bvugt", BoolSort, a, b) }
func BVUGe(a, b Expr) Expr { return app("bvuge", BoolSort, a, b) }

// Bitvector width conversions.

func ZeroExtend(extraBits int, x Expr) Expr {
	if extraBits == 0 {
		return x
	}
	return app(fmt.Sprintf("(_ zero_extend %d)", extraBits), BVSort(x.Sort().Width+extraBits), x)
}

func SignExtend(extraBits int, x Expr) Expr {
	if extraBits == 0 {
		return x
	}
	return app(fmt.Sprintf("(_ sign_extend %d)", extraBits), BVSort(x.Sort().Width+extraBits), x)
}

func Extract(hi, lo int, x Expr) Expr {
	return app(fmt.Sprintf("(_ extract %d %d)", hi, lo), BVSort(hi-lo+1), x)
}

// ConvertBV converts a bitvector expression to targetWidth using sign- or zero-extension or truncation.
func ConvertBV(x Expr, targetWidth int, signed bool) Expr {
	srcWidth := x.Sort().Width
	if srcWidth == targetWidth {
		return x
	}
	if targetWidth < srcWidth {
		return Extract(targetWidth-1, 0, x)
	}
	if signed {
		return SignExtend(targetWidth-srcWidth, x)
	}
	return ZeroExtend(targetWidth-srcWidth, x)
}

// BitLen returns the number of bits needed to represent x.
func BitLen(x uint64) int {
	return bits.Len64(x)
}
