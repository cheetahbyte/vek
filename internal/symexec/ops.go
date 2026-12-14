package symexec

import (
	"fmt"
	"go/token"
	"go/types"

	"github.com/cheetahbyte/vek/internal/smt"
	"golang.org/x/tools/go/ssa"
)

func (e *Engine) execBinOp(st *execState, ins *ssa.BinOp) bool {
	frame := st.top()
	lhs, ok := e.evalValue(frame, ins.X)
	if !ok {
		return false
	}
	rhs, ok := e.evalValue(frame, ins.Y)
	if !ok {
		return false
	}

	// Pointer equality / inequality.
	if (lhs.kind == valPtr || lhs.kind == valNilPtr) && (rhs.kind == valPtr || rhs.kind == valNilPtr) {
		if ins.Op == token.EQL || ins.Op == token.NEQ {
			eq := samePtr(lhs, rhs)
			if ins.Op == token.NEQ {
				eq = !eq
			}
			frame.env[ins] = symVal{kind: valBool, expr: smt.BoolLit(eq)}
			return true
		}
	}

	// Struct equality / inequality.
	if lhs.kind == valStruct && rhs.kind == valStruct && (ins.Op == token.EQL || ins.Op == token.NEQ) {
		eqExpr, ok := e.structEq(lhs, rhs)
		if !ok {
			e.addUnknown(fmt.Sprintf("unsupported struct comparison (%s) at %s", ins.X.Type(), e.posStr(ins.Pos())))
			return false
		}
		if ins.Op == token.NEQ {
			eqExpr = smt.Not(eqExpr)
		}
		frame.env[ins] = symVal{kind: valBool, expr: eqExpr}
		return true
	}

	// String equality, inequality, and concatenation.
	if (lhs.kind == valStringConst || lhs.kind == valSymString) && (rhs.kind == valStringConst || rhs.kind == valSymString) {
		aLen, aBytes, okA := e.toSymString(lhs)
		bLen, bBytes, okB := e.toSymString(rhs)
		if okA && okB {
			switch ins.Op {
			case token.EQL:
				frame.env[ins] = symVal{kind: valBool, expr: e.stringEq(aLen, aBytes, bLen, bBytes)}
				return true
			case token.NEQ:
				frame.env[ins] = symVal{kind: valBool, expr: smt.Not(e.stringEq(aLen, aBytes, bLen, bBytes))}
				return true
			case token.ADD:
				cLen, cBytes := e.stringConcat(aLen, aBytes, bLen, bBytes)
				frame.env[ins] = symVal{kind: valSymString, strLen: cLen, strBytes: cBytes}
				return true
			}
		}
	}

	// Boolean equality / inequality.
	if lhs.kind == valBool && rhs.kind == valBool {
		switch ins.Op {
		case token.EQL:
			frame.env[ins] = symVal{kind: valBool, expr: smt.Eq(lhs.expr, rhs.expr)}
			return true
		case token.NEQ:
			frame.env[ins] = symVal{kind: valBool, expr: smt.Distinct(lhs.expr, rhs.expr)}
			return true
		default:
			e.addUnknown(fmt.Sprintf("unsupported boolean operator %s at %s", ins.Op, e.posStr(ins.Pos())))
			return false
		}
	}

	if lhs.kind != valInt || rhs.kind != valInt {
		e.addUnknown(fmt.Sprintf("unsupported binary op %s on non-integer types (%s, %s) at %s", ins.Op, ins.X.Type(), ins.Y.Type(), e.posStr(ins.Pos())))
		return false
	}

	// Shifts have asymmetric operand types in Go.
	if ins.Op == token.SHL || ins.Op == token.SHR {
		return e.execShift(st, ins, lhs, rhs)
	}

	if lhs.width != rhs.width || lhs.signed != rhs.signed {
		e.addUnknown(fmt.Sprintf("mismatched integer operand types (%s vs %s) at %s", ins.X.Type(), ins.Y.Type(), e.posStr(ins.Pos())))
		return false
	}

	// Division and remainder: check for division by zero first.
	if ins.Op == token.QUO || ins.Op == token.REM {
		zero := smt.NewBVLit(0, rhs.width)
		divByZero := smt.Eq(rhs.expr, zero)
		sat, err := e.checkFeasible(divByZero)
		if err != nil {
			e.addUnknown(fmt.Sprintf("solver error checking division by zero at %s: %v", e.posStr(ins.Pos()), err))
			return false
		}
		if sat == smt.StatusUnknown {
			e.addUnknown(fmt.Sprintf("solver returned unknown checking division by zero at %s", e.posStr(ins.Pos())))
			return false
		}
		if sat == smt.StatusSat {
			if err := e.solver.Push(); err == nil {
				_ = e.solver.Assert(divByZero)
				if s2, err2 := e.solver.CheckSat(e.ctx); err2 == nil && s2 == smt.StatusSat {
					e.reportFailure(st, "runtime error: integer divide by zero", ins.Pos())
				}
				_ = e.solver.Pop()
			}
			if e.foundFail != nil {
				return false
			}
		}
		// Continue assuming divisor != 0.
		if err := e.solver.Assert(smt.Not(divByZero)); err != nil {
			e.addUnknown(fmt.Sprintf("solver assert error: %v", err))
			return false
		}
	}

	var expr smt.Expr
	isCmp := false
	switch ins.Op {
	case token.ADD:
		expr = smt.BVAdd(lhs.expr, rhs.expr)
	case token.SUB:
		expr = smt.BVSub(lhs.expr, rhs.expr)
	case token.MUL:
		expr = smt.BVMul(lhs.expr, rhs.expr)
	case token.QUO:
		if lhs.signed {
			expr = smt.BVSDiv(lhs.expr, rhs.expr)
		} else {
			expr = smt.BVUDiv(lhs.expr, rhs.expr)
		}
	case token.REM:
		if lhs.signed {
			expr = smt.BVSRem(lhs.expr, rhs.expr)
		} else {
			expr = smt.BVURem(lhs.expr, rhs.expr)
		}
	case token.AND:
		expr = smt.BVAnd(lhs.expr, rhs.expr)
	case token.OR:
		expr = smt.BVOr(lhs.expr, rhs.expr)
	case token.XOR:
		expr = smt.BVXor(lhs.expr, rhs.expr)
	case token.AND_NOT:
		expr = smt.BVAnd(lhs.expr, smt.BVNot(rhs.expr))
	case token.EQL:
		expr = smt.Eq(lhs.expr, rhs.expr)
		isCmp = true
	case token.NEQ:
		expr = smt.Distinct(lhs.expr, rhs.expr)
		isCmp = true
	case token.LSS:
		isCmp = true
		if lhs.signed {
			expr = smt.BVSLt(lhs.expr, rhs.expr)
		} else {
			expr = smt.BVULt(lhs.expr, rhs.expr)
		}
	case token.LEQ:
		isCmp = true
		if lhs.signed {
			expr = smt.BVSLe(lhs.expr, rhs.expr)
		} else {
			expr = smt.BVULe(lhs.expr, rhs.expr)
		}
	case token.GTR:
		isCmp = true
		if lhs.signed {
			expr = smt.BVSGt(lhs.expr, rhs.expr)
		} else {
			expr = smt.BVUGt(lhs.expr, rhs.expr)
		}
	case token.GEQ:
		isCmp = true
		if lhs.signed {
			expr = smt.BVSGe(lhs.expr, rhs.expr)
		} else {
			expr = smt.BVUGe(lhs.expr, rhs.expr)
		}
	default:
		e.addUnknown(fmt.Sprintf("unsupported binary operator %s at %s", ins.Op, e.posStr(ins.Pos())))
		return false
	}

	if isCmp {
		frame.env[ins] = symVal{kind: valBool, expr: expr}
	} else {
		frame.env[ins] = symVal{kind: valInt, expr: expr, width: lhs.width, signed: lhs.signed}
	}
	return true
}

func (e *Engine) execShift(st *execState, ins *ssa.BinOp, lhs, rhs symVal) bool {
	frame := st.top()

	// In Go, shifting by a negative signed integer panics at runtime.
	if rhs.signed {
		zero := smt.NewSignedBVLit(0, rhs.width)
		negShift := smt.BVSLt(rhs.expr, zero)
		sat, err := e.checkFeasible(negShift)
		if err != nil {
			e.addUnknown(fmt.Sprintf("solver error checking negative shift at %s: %v", e.posStr(ins.Pos()), err))
			return false
		}
		if sat == smt.StatusUnknown {
			e.addUnknown(fmt.Sprintf("solver returned unknown checking negative shift at %s", e.posStr(ins.Pos())))
			return false
		}
		if sat == smt.StatusSat {
			if err := e.solver.Push(); err == nil {
				_ = e.solver.Assert(negShift)
				if s2, err2 := e.solver.CheckSat(e.ctx); err2 == nil && s2 == smt.StatusSat {
					e.reportFailure(st, "runtime error: negative shift amount", ins.Pos())
				}
				_ = e.solver.Pop()
			}
			if e.foundFail != nil {
				return false
			}
		}
		if err := e.solver.Assert(smt.Not(negShift)); err != nil {
			e.addUnknown(fmt.Sprintf("solver assert error: %v", err))
			return false
		}
	}

	shiftOp := func(a, b smt.Expr) smt.Expr {
		if ins.Op == token.SHL {
			return smt.BVShl(a, b)
		}
		if lhs.signed {
			return smt.BVAShr(a, b)
		}
		return smt.BVLShr(a, b)
	}

	var result smt.Expr
	switch {
	case rhs.width == lhs.width:
		result = shiftOp(lhs.expr, rhs.expr)
	case rhs.width < lhs.width:
		// rhs is non-negative, so zero-extend preserves exact shift amount.
		result = shiftOp(lhs.expr, smt.ZeroExtend(lhs.width-rhs.width, rhs.expr))
	default:
		// rhs.width > lhs.width: guard against overshift before truncating rhs to lhs.width.
		overshiftCond := smt.BVUGe(rhs.expr, smt.NewBVLit(uint64(lhs.width), rhs.width))
		var overshiftVal smt.Expr
		if ins.Op == token.SHR && lhs.signed {
			overshiftVal = smt.Ite(
				smt.BVSLt(lhs.expr, smt.NewSignedBVLit(0, lhs.width)),
				smt.NewSignedBVLit(-1, lhs.width),
				smt.NewBVLit(0, lhs.width),
			)
		} else {
			overshiftVal = smt.NewBVLit(0, lhs.width)
		}
		truncRhs := smt.Extract(lhs.width-1, 0, rhs.expr)
		result = smt.Ite(overshiftCond, overshiftVal, shiftOp(lhs.expr, truncRhs))
	}

	frame.env[ins] = symVal{kind: valInt, expr: result, width: lhs.width, signed: lhs.signed}
	return true
}

func (e *Engine) execUnOp(st *execState, ins *ssa.UnOp) bool {
	frame := st.top()
	x, ok := e.evalValue(frame, ins.X)
	if !ok {
		return false
	}

	switch ins.Op {
	case token.NOT:
		if x.kind != valBool {
			e.addUnknown(fmt.Sprintf("unsupported ! on %s at %s", ins.X.Type(), e.posStr(ins.Pos())))
			return false
		}
		frame.env[ins] = symVal{kind: valBool, expr: smt.Not(x.expr)}
		return true
	case token.SUB:
		if x.kind != valInt {
			e.addUnknown(fmt.Sprintf("unsupported unary - on %s at %s", ins.X.Type(), e.posStr(ins.Pos())))
			return false
		}
		frame.env[ins] = symVal{kind: valInt, expr: smt.BVNeg(x.expr), width: x.width, signed: x.signed}
		return true
	case token.XOR:
		if x.kind != valInt {
			e.addUnknown(fmt.Sprintf("unsupported unary ^ on %s at %s", ins.X.Type(), e.posStr(ins.Pos())))
			return false
		}
		frame.env[ins] = symVal{kind: valInt, expr: smt.BVNot(x.expr), width: x.width, signed: x.signed}
		return true
	case token.MUL:
		if x.kind == valNilPtr {
			e.reportFailure(st, "runtime error: invalid memory address or nil pointer dereference", ins.Pos())
			return false
		}
		if x.kind == valSymElemPtr {
			val, ok := e.selectSymVal(x.sliceElems, x.symIdx)
			if !ok {
				e.addUnknown(fmt.Sprintf("unsupported symbolic slice element read at %s", e.posStr(ins.Pos())))
				return false
			}
			frame.env[ins] = val
			return true
		}
		if x.kind != valPtr {
			e.addUnknown(fmt.Sprintf("unsupported pointer deref on %s at %s", ins.X.Type(), e.posStr(ins.Pos())))
			return false
		}
		val, ok := st.readPtr(x)
		if !ok {
			e.addUnknown(fmt.Sprintf("invalid pointer deref at %s", e.posStr(ins.Pos())))
			return false
		}
		if val.kind == valUnsupported {
			e.addUnknown(fmt.Sprintf("%s at %s", val.reason, e.posStr(ins.Pos())))
			return false
		}
		frame.env[ins] = val
		return true
	default:
		e.addUnknown(fmt.Sprintf("unsupported unary op %s at %s", ins.Op, e.posStr(ins.Pos())))
		return false
	}
}

func samePtr(a, b symVal) bool {
	if a.kind == valNilPtr && b.kind == valNilPtr {
		return true
	}
	if a.kind != valPtr || b.kind != valPtr {
		return false
	}
	if a.addr != b.addr || len(a.fieldPath) != len(b.fieldPath) {
		return false
	}
	for i := range a.fieldPath {
		if a.fieldPath[i] != b.fieldPath[i] {
			return false
		}
	}
	return true
}

func (e *Engine) structEq(a, b symVal) (smt.Expr, bool) {
	if len(a.fields) != len(b.fields) {
		return nil, false
	}
	var parts []smt.Expr
	for i := range a.fields {
		fa, fb := a.fields[i], b.fields[i]
		if fa.kind != fb.kind {
			return nil, false
		}
		switch fa.kind {
		case valBool, valInt:
			parts = append(parts, smt.Eq(fa.expr, fb.expr))
		case valPtr, valNilPtr:
			parts = append(parts, smt.BoolLit(samePtr(fa, fb)))
		case valStruct:
			sub, ok := e.structEq(fa, fb)
			if !ok {
				return nil, false
			}
			parts = append(parts, sub)
		default:
			return nil, false
		}
	}
	return smt.And(parts...), true
}

func (e *Engine) execConvert(st *execState, ins *ssa.Convert) bool {
	frame := st.top()
	src, ok := e.evalValue(frame, ins.X)
	if !ok {
		return false
	}
	// string -> []byte
	if (src.kind == valStringConst || src.kind == valSymString) {
		if sl, isSlice := ins.Type().Underlying().(*types.Slice); isSlice {
			if b, isBasic := sl.Elem().Underlying().(*types.Basic); isBasic && b.Kind() == types.Uint8 {
				sLen, sBytes, ok := e.toSymString(src)
				if ok {
					elems := make([]symVal, len(sBytes))
					for i, be := range sBytes {
						elems[i] = symVal{kind: valInt, expr: be, width: 8, signed: false}
					}
					frame.env[ins] = symVal{kind: valSlice, sliceLen: sLen, sliceElems: elems, elemType: sl.Elem()}
					return true
				}
			}
		}
	}
	// []byte -> string
	if src.kind == valSlice {
		if b, isBasic := ins.Type().Underlying().(*types.Basic); isBasic && b.Kind() == types.String {
			bs := make([]smt.Expr, len(src.sliceElems))
			for i, el := range src.sliceElems {
				if el.kind != valInt || el.width != 8 {
					e.addUnknown(fmt.Sprintf("unsupported []byte -> string conversion at %s", e.posStr(ins.Pos())))
					return false
				}
				bs[i] = el.expr
			}
			frame.env[ins] = symVal{kind: valSymString, strLen: src.sliceLen, strBytes: bs}
			return true
		}
	}
	dstWidth, dstSigned, isInt := e.intTypeInfo(ins.Type())
	if !isInt || src.kind != valInt {
		e.addUnknown(fmt.Sprintf("unsupported type conversion %s -> %s at %s", ins.X.Type(), ins.Type(), e.posStr(ins.Pos())))
		return false
	}
	// Go widens using the source type's signedness.
	conv := smt.ConvertBV(src.expr, dstWidth, src.signed)
	frame.env[ins] = symVal{
		kind:   valInt,
		expr:   conv,
		width:  dstWidth,
		signed: dstSigned,
	}
	return true
}
