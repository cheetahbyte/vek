package symexec

import (
	"fmt"
	"go/token"

	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/smt"
	"golang.org/x/tools/go/ssa"
)

// toSymString converts a valStringConst or valSymString into a unified bounded BV8 byte sequence.
func (e *Engine) toSymString(v symVal) (lenExpr smt.Expr, bytes []smt.Expr, ok bool) {
	intW := e.intBits()
	switch v.kind {
	case valSymString:
		return v.strLen, v.strBytes, true
	case valStringConst:
		bs := make([]smt.Expr, len(v.str))
		for i := 0; i < len(v.str); i++ {
			bs[i] = smt.NewBVLit(uint64(v.str[i]), 8)
		}
		return smt.NewSignedBVLit(int64(len(v.str)), intW), bs, true
	default:
		return nil, nil, false
	}
}

func (e *Engine) intBits() int {
	w, _, ok := e.intTypeInfo(intBasicType)
	if ok {
		return w
	}
	return 64
}

// selectByte returns an SMT BV(8) expression for bytes[idx] (0 if out of range of the static backing array).
func (e *Engine) selectByte(bytes []smt.Expr, idx smt.Expr) smt.Expr {
	if len(bytes) == 0 {
		return smt.NewBVLit(0, 8)
	}
	idxW := idx.Sort().Width
	if lit, ok := idx.(smt.BVLit); ok {
		i := int(smt.SignExtendValue(lit.Value, idxW))
		if i >= 0 && i < len(bytes) {
			return bytes[i]
		}
		return smt.NewBVLit(0, 8)
	}
	res := smt.Expr(smt.NewBVLit(0, 8))
	for i := len(bytes) - 1; i >= 0; i-- {
		res = smt.Ite(smt.Eq(idx, smt.NewSignedBVLit(int64(i), idxW)), bytes[i], res)
	}
	return res
}

// selectSymVal returns an Ite-merged symVal for elems[idx] (for scalar/string/struct elements).
func (e *Engine) selectSymVal(elems []symVal, idx smt.Expr) (symVal, bool) {
	if len(elems) == 0 {
		return symVal{}, false
	}
	idxW := idx.Sort().Width
	if lit, ok := idx.(smt.BVLit); ok {
		i := int(smt.SignExtendValue(lit.Value, idxW))
		if i >= 0 && i < len(elems) {
			return elems[i], true
		}
		return symVal{}, false
	}

	// Handle uniform scalar elements (int/bool) or strings.
	first := elems[0]
	switch first.kind {
	case valBool, valInt:
		res := first.expr
		for i := len(elems) - 1; i >= 1; i-- {
			if elems[i].kind != first.kind {
				return symVal{}, false
			}
			res = smt.Ite(smt.Eq(idx, smt.NewSignedBVLit(int64(i), idxW)), elems[i].expr, res)
		}
		out := first
		out.expr = res
		return out, true
	case valStringConst, valSymString:
		maxL := 0
		lens := make([]smt.Expr, len(elems))
		bss := make([][]smt.Expr, len(elems))
		for i, el := range elems {
			l, bs, ok := e.toSymString(el)
			if !ok {
				return symVal{}, false
			}
			lens[i] = l
			bss[i] = bs
			if len(bs) > maxL {
				maxL = len(bs)
			}
		}
		resLen := lens[0]
		for i := len(elems) - 1; i >= 1; i-- {
			resLen = smt.Ite(smt.Eq(idx, smt.NewSignedBVLit(int64(i), idxW)), lens[i], resLen)
		}
		resBytes := make([]smt.Expr, maxL)
		for pos := 0; pos < maxL; pos++ {
			bExpr := smt.Expr(smt.NewBVLit(0, 8))
			if pos < len(bss[0]) {
				bExpr = bss[0][pos]
			}
			for i := len(elems) - 1; i >= 1; i-- {
				cand := smt.Expr(smt.NewBVLit(0, 8))
				if pos < len(bss[i]) {
					cand = bss[i][pos]
				}
				bExpr = smt.Ite(smt.Eq(idx, smt.NewSignedBVLit(int64(i), idxW)), cand, bExpr)
			}
			resBytes[pos] = bExpr
		}
		return symVal{kind: valSymString, strLen: resLen, strBytes: resBytes}, true
	default:
		return symVal{}, false
	}
}

// stringEq builds an exact SMT Bool expression for a == b on bounded strings.
func (e *Engine) stringEq(aLen smt.Expr, aBytes []smt.Expr, bLen smt.Expr, bBytes []smt.Expr) smt.Expr {
	intW := aLen.Sort().Width
	conj := []smt.Expr{smt.Eq(aLen, bLen)}
	maxL := len(aBytes)
	if len(bBytes) > maxL {
		maxL = len(bBytes)
	}
	for i := 0; i < maxL; i++ {
		iLit := smt.NewSignedBVLit(int64(i), intW)
		inBounds := smt.BVSLt(iLit, aLen)
		var ab, bb smt.Expr
		if i < len(aBytes) {
			ab = aBytes[i]
		} else {
			ab = smt.NewBVLit(0, 8)
		}
		if i < len(bBytes) {
			bb = bBytes[i]
		} else {
			bb = smt.NewBVLit(0, 8)
		}
		// inBounds => (ab == bb)  ===  !inBounds || (ab == bb)
		conj = append(conj, smt.Or(smt.Not(inBounds), smt.Eq(ab, bb)))
	}
	return smt.And(conj...)
}

// stringConcat builds an exact bounded concatenation a + b.
func (e *Engine) stringConcat(aLen smt.Expr, aBytes []smt.Expr, bLen smt.Expr, bBytes []smt.Expr) (smt.Expr, []smt.Expr) {
	intW := aLen.Sort().Width
	newLen := smt.BVAdd(aLen, bLen)
	totalMax := len(aBytes) + len(bBytes)
	out := make([]smt.Expr, totalMax)
	for k := 0; k < totalMax; k++ {
		kLit := smt.NewSignedBVLit(int64(k), intW)
		bIdx := smt.BVSub(kLit, aLen)
		bByte := e.selectByte(bBytes, bIdx)
		if k < len(aBytes) {
			out[k] = smt.Ite(smt.BVSLt(kLit, aLen), aBytes[k], bByte)
		} else {
			out[k] = bByte
		}
	}
	return newLen, out
}

// stringSlice builds an exact bounded substring s[lo:hi] (caller already verified 0 <= lo <= hi <= sLen).
func (e *Engine) stringSlice(sLen smt.Expr, sBytes []smt.Expr, lo, hi smt.Expr) (smt.Expr, []smt.Expr) {
	intW := sLen.Sort().Width
	newLen := smt.BVSub(hi, lo)
	out := make([]smt.Expr, len(sBytes))
	for k := 0; k < len(sBytes); k++ {
		idx := smt.BVAdd(lo, smt.NewSignedBVLit(int64(k), intW))
		out[k] = e.selectByte(sBytes, idx)
	}
	return newLen, out
}

// formatConcreteVal formats a concrete symVal for SampledFrom display.
func formatConcreteVal(v symVal) string {
	switch v.kind {
	case valStringConst:
		return fmt.Sprintf("%q", v.str)
	case valBool:
		if lit, ok := v.expr.(smt.BoolLit); ok {
			if lit {
				return "true"
			}
			return "false"
		}
	case valInt:
		if lit, ok := v.expr.(smt.BVLit); ok {
			if v.signed {
				return fmt.Sprintf("%d", smt.SignExtendValue(lit.Value, v.width))
			}
			return fmt.Sprintf("0x%x", lit.Value)
		}
	}
	return ""
}

// checkIndexBounds checks 0 <= idx < length; reports out-of-range panic if feasible, then asserts in-bounds.
func (e *Engine) checkIndexBounds(st *execState, idx, length smt.Expr, pos token.Pos) bool {
	intW := e.intBits()
	zero := smt.NewSignedBVLit(0, intW)
	oob := smt.Or(smt.BVSLt(idx, zero), smt.BVSGe(idx, length))
	sat, err := e.checkFeasible(oob)
	if err != nil {
		e.addUnknown(fmt.Sprintf("solver error checking index bounds at %s: %v", e.posStr(pos), err))
		return false
	}
	if sat == smt.StatusUnknown {
		e.addUnknown(fmt.Sprintf("solver returned unknown checking index bounds at %s", e.posStr(pos)))
		return false
	}
	if sat == smt.StatusSat {
		if err := e.solver.Push(); err == nil {
			_ = e.solver.Assert(oob)
			if s2, err2 := e.solver.CheckSat(e.ctx); err2 == nil && s2 == smt.StatusSat {
				e.reportFailure(st, "runtime error: index out of range", pos)
			}
			_ = e.solver.Pop()
		}
		if e.foundFail != nil {
			return false
		}
	}
	if err := e.solver.Assert(smt.Not(oob)); err != nil {
		e.addUnknown(fmt.Sprintf("solver assert in-bounds failed: %v", err))
		return false
	}
	return true
}

// execSlice handles s[lo:hi] on strings, arrays (via *array), and slices.
func (e *Engine) execSlice(st *execState, ins *ssa.Slice, base symVal) bool {
	frame := st.top()
	intW := e.intBits()
	zero := smt.NewSignedBVLit(0, intW)

	// Dereference *[N]T array pointers automatically (Go array slicing).
	if base.kind == valPtr {
		if deref, ok := st.readPtr(base); ok && deref.kind == valArray {
			base = deref
		}
	}

	evalBound := func(v ssa.Value, def smt.Expr) (smt.Expr, bool) {
		if v == nil {
			return def, true
		}
		bv, ok := e.evalValue(frame, v)
		if !ok || bv.kind != valInt {
			e.addUnknown(fmt.Sprintf("unsupported slice bound at %s", e.posStr(ins.Pos())))
			return nil, false
		}
		return smt.ConvertBV(bv.expr, intW, bv.signed), true
	}

	// String slicing: s[lo:hi]
	if base.kind == valStringConst || base.kind == valSymString {
		sLen, sBytes, ok := e.toSymString(base)
		if !ok {
			e.addUnknown(fmt.Sprintf("unsupported string slice at %s", e.posStr(ins.Pos())))
			return false
		}
		lo, ok1 := evalBound(ins.Low, zero)
		hi, ok2 := evalBound(ins.High, sLen)
		if !ok1 || !ok2 {
			return false
		}
		oob := smt.Or(smt.BVSLt(lo, zero), smt.BVSGt(lo, hi), smt.BVSGt(hi, sLen))
		if !e.checkSliceBounds(st, oob, ins.Pos()) {
			return false
		}
		rLen, rBytes := e.stringSlice(sLen, sBytes, lo, hi)
		frame.env[ins] = symVal{kind: valSymString, strLen: rLen, strBytes: rBytes}
		return true
	}

	// Array / slice slicing: a[lo:hi]
	if base.kind == valArray || base.kind == valSlice {
		lo, ok1 := evalBound(ins.Low, zero)
		hi, ok2 := evalBound(ins.High, base.sliceLen)
		if !ok1 || !ok2 {
			return false
		}
		oob := smt.Or(smt.BVSLt(lo, zero), smt.BVSGt(lo, hi), smt.BVSGt(hi, base.sliceLen))
		if !e.checkSliceBounds(st, oob, ins.Pos()) {
			return false
		}
		newLen := smt.BVSub(hi, lo)
		if hiLit, okH := hi.(smt.BVLit); okH {
			if loLit, okL := lo.(smt.BVLit); okL {
				newLen = smt.NewSignedBVLit(smt.SignExtendValue(hiLit.Value, intW)-smt.SignExtendValue(loLit.Value, intW), intW)
			}
		}
		// Fast path: lo == 0
		if lit, isLit := lo.(smt.BVLit); isLit && lit.Value == 0 {
			elems := make([]symVal, len(base.sliceElems))
			copy(elems, base.sliceElems)
			frame.env[ins] = symVal{kind: valSlice, sliceLen: newLen, sliceElems: elems, elemType: base.elemType}
			return true
		}
		// General shifted slice
		elems := make([]symVal, len(base.sliceElems))
		for k := 0; k < len(base.sliceElems); k++ {
			idx := smt.BVAdd(lo, smt.NewSignedBVLit(int64(k), intW))
			if el, ok := e.selectSymVal(base.sliceElems, idx); ok {
				elems[k] = el
			} else if len(base.sliceElems) > 0 {
				elems[k] = base.sliceElems[0]
			}
		}
		frame.env[ins] = symVal{kind: valSlice, sliceLen: newLen, sliceElems: elems, elemType: base.elemType}
		return true
	}

	e.addUnknown(fmt.Sprintf("unsupported slice operation on %s at %s", ins.X.Type(), e.posStr(ins.Pos())))
	return false
}

func (e *Engine) checkSliceBounds(st *execState, oob smt.Expr, pos token.Pos) bool {
	sat, err := e.checkFeasible(oob)
	if err != nil {
		e.addUnknown(fmt.Sprintf("solver error checking slice bounds at %s: %v", e.posStr(pos), err))
		return false
	}
	if sat == smt.StatusUnknown {
		e.addUnknown(fmt.Sprintf("solver returned unknown checking slice bounds at %s", e.posStr(pos)))
		return false
	}
	if sat == smt.StatusSat {
		if err := e.solver.Push(); err == nil {
			_ = e.solver.Assert(oob)
			if s2, err2 := e.solver.CheckSat(e.ctx); err2 == nil && s2 == smt.StatusSat {
				e.reportFailure(st, "runtime error: slice bounds out of range", pos)
			}
			_ = e.solver.Pop()
		}
		if e.foundFail != nil {
			return false
		}
	}
	if err := e.solver.Assert(smt.Not(oob)); err != nil {
		e.addUnknown(fmt.Sprintf("solver assert slice bounds failed: %v", err))
		return false
	}
	return true
}

// execBuiltin handles Go built-in calls: len, cap, append.
func (e *Engine) execBuiltin(st *execState, ins *ssa.Call, b *ssa.Builtin) callResult {
	frame := st.top()
	intW := e.intBits()

	switch b.Name() {
	case "len", "cap":
		if len(ins.Call.Args) != 1 {
			e.addUnknown(fmt.Sprintf("unexpected %s arity at %s", b.Name(), e.posStr(ins.Pos())))
			return callTerminate
		}
		arg, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok {
			return callTerminate
		}
		switch arg.kind {
		case valStringConst:
			frame.env[ins] = symVal{kind: valInt, expr: smt.NewSignedBVLit(int64(len(arg.str)), intW), width: intW, signed: true}
			return callContinue
		case valSymString:
			frame.env[ins] = symVal{kind: valInt, expr: arg.strLen, width: intW, signed: true}
			return callContinue
		case valSlice, valArray:
			frame.env[ins] = symVal{kind: valInt, expr: arg.sliceLen, width: intW, signed: true}
			return callContinue
		default:
			e.addUnknown(fmt.Sprintf("unsupported %s(%s) at %s", b.Name(), ins.Call.Args[0].Type(), e.posStr(ins.Pos())))
			return callTerminate
		}

	case "append":
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected append arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		dst, ok1 := e.evalValue(frame, ins.Call.Args[0])
		src, ok2 := e.evalValue(frame, ins.Call.Args[1])
		if !ok1 || !ok2 {
			return callTerminate
		}
		if dst.kind != valSlice || (src.kind != valSlice && src.kind != valArray) {
			e.addUnknown(fmt.Sprintf("unsupported append operands at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		// Append bounded slices by concatenating their element arrays.
		newLen := smt.BVAdd(dst.sliceLen, src.sliceLen)
		totalMax := len(dst.sliceElems) + len(src.sliceElems)
		elems := make([]symVal, totalMax)
		for k := 0; k < totalMax; k++ {
			kLit := smt.NewSignedBVLit(int64(k), intW)
			srcIdx := smt.BVSub(kLit, dst.sliceLen)
			srcEl, okS := e.selectSymVal(src.sliceElems, srcIdx)
			if k < len(dst.sliceElems) && okS {
				if merged, okM := e.iteSymVal(smt.BVSLt(kLit, dst.sliceLen), dst.sliceElems[k], srcEl); okM {
					elems[k] = merged
					continue
				}
			} else if k < len(dst.sliceElems) {
				elems[k] = dst.sliceElems[k]
				continue
			} else if okS {
				elems[k] = srcEl
				continue
			}
			e.addUnknown(fmt.Sprintf("unsupported append element merge at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		frame.env[ins] = symVal{kind: valSlice, sliceLen: newLen, sliceElems: elems, elemType: dst.elemType}
		return callContinue

	default:
		e.addUnknown(fmt.Sprintf("unsupported builtin %s at %s", b.Name(), e.posStr(ins.Pos())))
		return callTerminate
	}
}

func (e *Engine) iteSymVal(cond smt.Expr, a, b symVal) (symVal, bool) {
	if a.kind != b.kind {
		return symVal{}, false
	}
	switch a.kind {
	case valBool, valInt:
		out := a
		out.expr = smt.Ite(cond, a.expr, b.expr)
		return out, true
	default:
		return symVal{}, false
	}
}

func (e *Engine) execDrawString(st *execState, block *ssa.BasicBlock, instrIdx int, ins *ssa.Call, genVal symVal, label string, id int) callResult {
	frame := st.top()
	spec := genVal.gen
	intW := e.intBits()

	maxL := e.cfg.MaxSeqLen
	if maxL <= 0 {
		maxL = 6
	}
	if spec.MaxLen >= 0 && spec.MaxLen < maxL {
		maxL = spec.MaxLen
	}
	minL := spec.MinLen
	if minL < 0 {
		minL = 0
	}
	if minL > maxL {
		e.addBounded(fmt.Sprintf("string minLen %d exceeds max symbolic length bound %d", minL, maxL))
		return callTerminate
	}

	// Explicitly mark BOUNDED because symbolic strings are bounded in length and ASCII byte domain.
	e.addBounded(fmt.Sprintf("symbolic string %q bounded to max %d ASCII bytes", label, maxL))

	lenVarName := fmt.Sprintf("draw_%d_len", id)
	lenVar := smt.Var{Name: lenVarName, Sort_: smt.BVSort(intW)}
	if err := e.solver.DeclareConst(lenVar); err != nil {
		e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
		return callTerminate
	}
	if err := e.solver.Assert(smt.And(
		smt.BVSGe(lenVar, smt.NewSignedBVLit(int64(minL), intW)),
		smt.BVSLe(lenVar, smt.NewSignedBVLit(int64(maxL), intW)),
	)); err != nil {
		e.addUnknown(fmt.Sprintf("solver assert string length failed: %v", err))
		return callTerminate
	}

	byteVars := make([]string, maxL)
	byteExprs := make([]smt.Expr, maxL)
	loASCII := smt.NewBVLit(0x20, 8) // ' '
	hiASCII := smt.NewBVLit(0x7e, 8) // '~'
	for i := 0; i < maxL; i++ {
		bn := fmt.Sprintf("draw_%d_b%d", id, i)
		bv := smt.Var{Name: bn, Sort_: smt.BVSort(8)}
		if err := e.solver.DeclareConst(bv); err != nil {
			e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
			return callTerminate
		}
		// Constrain active bytes to printable ASCII so every model byte is valid UTF-8 and rapid-encodable.
		if err := e.solver.Assert(smt.And(smt.BVUGe(bv, loASCII), smt.BVULe(bv, hiASCII))); err != nil {
			e.addUnknown(fmt.Sprintf("solver assert ASCII byte failed: %v", err))
			return callTerminate
		}
		byteVars[i] = bn
		byteExprs[i] = bv
	}

	drawnVal := symVal{kind: valSymString, strLen: lenVar, strBytes: byteExprs}
	frame.env[ins] = drawnVal
	st.draws = append(st.draws, rapidmodel.DrawEvent{
		Index:      len(st.draws),
		Label:      label,
		LenVarName: lenVarName,
		ElemVars:   byteVars,
		Spec:       spec,
	})

	if len(genVal.filters) > 0 {
		e.applyFilters(st, block, instrIdx+1, drawnVal, genVal.filters, 0)
		return callTerminate
	}
	return callContinue
}

func (e *Engine) execDrawSlice(st *execState, block *ssa.BasicBlock, instrIdx int, ins *ssa.Call, genVal symVal, label string, id int) callResult {
	frame := st.top()
	spec := genVal.gen
	intW := e.intBits()

	if spec.ElemSpec == nil || (spec.ElemSpec.Kind != rapidmodel.GenBool && spec.ElemSpec.Kind != rapidmodel.GenSignedInt && spec.ElemSpec.Kind != rapidmodel.GenUnsignedInt) {
		e.addUnknown(fmt.Sprintf("unsupported slice element generator in rapid.SliceOf at %s", e.posStr(ins.Pos())))
		return callTerminate
	}

	maxL := e.cfg.MaxSeqLen
	if maxL <= 0 {
		maxL = 6
	}
	bounded := true
	if spec.MaxLen >= 0 && spec.MaxLen <= maxL {
		maxL = spec.MaxLen
		bounded = false
	}
	minL := spec.MinLen
	if minL < 0 {
		minL = 0
	}
	if minL > maxL {
		e.addBounded(fmt.Sprintf("slice minLen %d exceeds max symbolic length bound %d", minL, maxL))
		return callTerminate
	}
	if bounded {
		e.addBounded(fmt.Sprintf("symbolic slice %q bounded to max %d elements", label, maxL))
	}

	lenVarName := fmt.Sprintf("draw_%d_len", id)
	lenVar := smt.Var{Name: lenVarName, Sort_: smt.BVSort(intW)}
	if err := e.solver.DeclareConst(lenVar); err != nil {
		e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
		return callTerminate
	}
	if err := e.solver.Assert(smt.And(
		smt.BVSGe(lenVar, smt.NewSignedBVLit(int64(minL), intW)),
		smt.BVSLe(lenVar, smt.NewSignedBVLit(int64(maxL), intW)),
	)); err != nil {
		e.addUnknown(fmt.Sprintf("solver assert slice length failed: %v", err))
		return callTerminate
	}

	elSpec := *spec.ElemSpec
	elemVars := make([]string, maxL)
	elems := make([]symVal, maxL)
	for i := 0; i < maxL; i++ {
		en := fmt.Sprintf("draw_%d_e%d", id, i)
		elemVars[i] = en
		switch elSpec.Kind {
		case rapidmodel.GenBool:
			ev := smt.Var{Name: en, Sort_: smt.BoolSort}
			if err := e.solver.DeclareConst(ev); err != nil {
				e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
				return callTerminate
			}
			elems[i] = symVal{kind: valBool, expr: ev}
		case rapidmodel.GenSignedInt:
			ev := smt.Var{Name: en, Sort_: smt.BVSort(elSpec.BitWidth)}
			if err := e.solver.DeclareConst(ev); err != nil {
				e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
				return callTerminate
			}
			lo := elSpec.MinExpr
			hi := elSpec.MaxExpr
			if lo == nil {
				lo = smt.NewSignedBVLit(elSpec.SMin, elSpec.BitWidth)
			}
			if hi == nil {
				hi = smt.NewSignedBVLit(elSpec.SMax, elSpec.BitWidth)
			}
			if err := e.solver.Assert(smt.And(smt.BVSGe(ev, lo), smt.BVSLe(ev, hi))); err != nil {
				e.addUnknown(fmt.Sprintf("solver assert slice elem failed: %v", err))
				return callTerminate
			}
			elems[i] = symVal{kind: valInt, expr: ev, width: elSpec.BitWidth, signed: true}
		case rapidmodel.GenUnsignedInt:
			ev := smt.Var{Name: en, Sort_: smt.BVSort(elSpec.BitWidth)}
			if err := e.solver.DeclareConst(ev); err != nil {
				e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
				return callTerminate
			}
			lo := elSpec.MinExpr
			hi := elSpec.MaxExpr
			if lo == nil {
				lo = smt.NewBVLit(elSpec.UMin, elSpec.BitWidth)
			}
			if hi == nil {
				hi = smt.NewBVLit(elSpec.UMax, elSpec.BitWidth)
			}
			if err := e.solver.Assert(smt.And(smt.BVUGe(ev, lo), smt.BVULe(ev, hi))); err != nil {
				e.addUnknown(fmt.Sprintf("solver assert slice elem failed: %v", err))
				return callTerminate
			}
			elems[i] = symVal{kind: valInt, expr: ev, width: elSpec.BitWidth, signed: false}
		}
	}

	drawnVal := symVal{kind: valSlice, sliceLen: lenVar, sliceElems: elems}
	frame.env[ins] = drawnVal
	st.draws = append(st.draws, rapidmodel.DrawEvent{
		Index:      len(st.draws),
		Label:      label,
		LenVarName: lenVarName,
		ElemVars:   elemVars,
		Spec:       spec,
	})

	if len(genVal.filters) > 0 {
		e.applyFilters(st, block, instrIdx+1, drawnVal, genVal.filters, 0)
		return callTerminate
	}
	return callContinue
}

func (e *Engine) execDrawSampledFrom(st *execState, block *ssa.BasicBlock, instrIdx int, ins *ssa.Call, genVal symVal, label string, id int) callResult {
	frame := st.top()
	spec := genVal.gen
	intW := e.intBits()

	idxName := fmt.Sprintf("draw_%d_idx", id)
	idxVar := smt.Var{Name: idxName, Sort_: smt.BVSort(intW)}
	if err := e.solver.DeclareConst(idxVar); err != nil {
		e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
		return callTerminate
	}
	if err := e.solver.Assert(smt.And(
		smt.BVSGe(idxVar, smt.NewSignedBVLit(0, intW)),
		smt.BVSLt(idxVar, smt.NewSignedBVLit(int64(len(genVal.sampleElems)), intW)),
	)); err != nil {
		e.addUnknown(fmt.Sprintf("solver assert SampledFrom index failed: %v", err))
		return callTerminate
	}

	selected, ok := e.selectSymVal(genVal.sampleElems, idxVar)
	if !ok {
		e.addUnknown(fmt.Sprintf("unsupported element type in rapid.SampledFrom at %s", e.posStr(ins.Pos())))
		return callTerminate
	}

	// Store formatted strings of each candidate element so counterexample output prints the sampled value.
	sampleStrs := make([]string, len(genVal.sampleElems))
	for i, el := range genVal.sampleElems {
		sampleStrs[i] = formatConcreteVal(el)
	}

	frame.env[ins] = selected
	st.draws = append(st.draws, rapidmodel.DrawEvent{
		Index:    len(st.draws),
		Label:    label,
		VarName:  idxName,
		ElemVars: sampleStrs,
		Spec:     spec,
	})

	if len(genVal.filters) > 0 {
		e.applyFilters(st, block, instrIdx+1, selected, genVal.filters, 0)
		return callTerminate
	}
	return callContinue
}
