package symexec

import (
	"fmt"

	"github.com/cheetahbyte/vek/internal/smt"
	"golang.org/x/tools/go/ssa"
)

// execStringsPkg models core Go standard library `strings` functions in pure QF_BV.
func (e *Engine) execStringsPkg(st *execState, ins *ssa.Call, callee *ssa.Function) callResult {
	frame := st.top()
	intW := e.intBits()

	switch callee.Name() {
	case "Index":
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected strings.Index arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		subVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		if !ok1 || !ok2 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		subLen, subBytes, ok2 := e.toSymString(subVal)
		if !ok1 || !ok2 {
			e.addUnknown(fmt.Sprintf("unsupported strings.Index operand at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		idx := e.stringsIndexExpr(sLen, sBytes, subLen, subBytes, intW)
		frame.env[ins] = symVal{kind: valInt, expr: idx, width: intW, signed: true}
		return callContinue

	case "LastIndex":
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected strings.LastIndex arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		subVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		if !ok1 || !ok2 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		subLen, subBytes, ok2 := e.toSymString(subVal)
		if !ok1 || !ok2 {
			e.addUnknown(fmt.Sprintf("unsupported strings.LastIndex operand at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		idx := e.stringsLastIndexExpr(sLen, sBytes, subLen, subBytes, intW)
		frame.env[ins] = symVal{kind: valInt, expr: idx, width: intW, signed: true}
		return callContinue

	case "Contains":
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected strings.Contains arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		subVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		if !ok1 || !ok2 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		subLen, subBytes, ok2 := e.toSymString(subVal)
		if !ok1 || !ok2 {
			e.addUnknown(fmt.Sprintf("unsupported strings.Contains operand at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		idx := e.stringsIndexExpr(sLen, sBytes, subLen, subBytes, intW)
		frame.env[ins] = symVal{kind: valBool, expr: smt.BVSGe(idx, smt.NewSignedBVLit(0, intW))}
		return callContinue

	case "HasPrefix":
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected strings.HasPrefix arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		preVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		if !ok1 || !ok2 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		preLen, preBytes, ok2 := e.toSymString(preVal)
		if !ok1 || !ok2 {
			e.addUnknown(fmt.Sprintf("unsupported strings.HasPrefix operand at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		m := e.matchAt(sLen, sBytes, preLen, preBytes, 0, intW)
		frame.env[ins] = symVal{kind: valBool, expr: m}
		return callContinue

	case "HasSuffix":
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected strings.HasSuffix arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		sufVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		if !ok1 || !ok2 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		sufLen, sufBytes, ok2 := e.toSymString(sufVal)
		if !ok1 || !ok2 {
			e.addUnknown(fmt.Sprintf("unsupported strings.HasSuffix operand at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		// s has suffix suf iff sufLen <= sLen and bytes at (sLen - sufLen + j) == suf[j].
		conj := []smt.Expr{smt.BVSLe(sufLen, sLen)}
		base := smt.BVSub(sLen, sufLen)
		for j := 0; j < len(sufBytes); j++ {
			jLit := smt.NewSignedBVLit(int64(j), intW)
			inSub := smt.BVSLt(jLit, sufLen)
			sByte := e.selectByte(sBytes, smt.BVAdd(base, jLit))
			conj = append(conj, smt.Or(smt.Not(inSub), smt.Eq(sByte, sufBytes[j])))
		}
		frame.env[ins] = symVal{kind: valBool, expr: smt.And(conj...)}
		return callContinue

	case "Count":
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected strings.Count arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		subVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		if !ok1 || !ok2 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		subLen, subBytes, ok2 := e.toSymString(subVal)
		if !ok1 || !ok2 {
			e.addUnknown(fmt.Sprintf("unsupported strings.Count operand at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		cnt := e.stringsCountExpr(sLen, sBytes, subLen, subBytes, intW)
		frame.env[ins] = symVal{kind: valInt, expr: cnt, width: intW, signed: true}
		return callContinue

	case "Replace":
		if len(ins.Call.Args) != 4 {
			e.addUnknown(fmt.Sprintf("unexpected strings.Replace arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		oldVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		newVal, ok3 := e.evalValue(frame, ins.Call.Args[2])
		nVal, ok4 := e.evalValue(frame, ins.Call.Args[3])
		if !ok1 || !ok2 || !ok3 || !ok4 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		oldLen, oldBytes, ok2 := e.toSymString(oldVal)
		newLen, newBytes, ok3 := e.toSymString(newVal)
		if !ok1 || !ok2 || !ok3 || nVal.kind != valInt {
			e.addUnknown(fmt.Sprintf("unsupported strings.Replace operands at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		nLit, isConstN := nVal.expr.(smt.BVLit)
		if !isConstN {
			e.addUnknown(fmt.Sprintf("symbolic count n in strings.Replace unsupported at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		n := smt.SignExtendValue(nLit.Value, nVal.width)
		if n == 0 {
			frame.env[ins] = symVal{kind: valSymString, strLen: sLen, strBytes: sBytes}
			return callContinue
		}
		if n == 1 {
			rLen, rBytes := e.stringsReplaceOnce(sLen, sBytes, oldLen, oldBytes, newLen, newBytes, intW)
			frame.env[ins] = symVal{kind: valSymString, strLen: rLen, strBytes: rBytes}
			return callContinue
		}
		if n < 0 {
			// ReplaceAll: unroll up to len(sBytes) replacements (exact for non-empty old within bound).
			curLen, curBytes := sLen, sBytes
			maxReps := len(sBytes)
			if maxReps > 4 {
				maxReps = 4
				e.addBounded("strings.ReplaceAll bounded to 4 replacements")
			}
			for r := 0; r < maxReps; r++ {
				curLen, curBytes = e.stringsReplaceOnce(curLen, curBytes, oldLen, oldBytes, newLen, newBytes, intW)
			}
			frame.env[ins] = symVal{kind: valSymString, strLen: curLen, strBytes: curBytes}
			return callContinue
		}
		e.addUnknown(fmt.Sprintf("strings.Replace with n=%d unsupported at %s", n, e.posStr(ins.Pos())))
		return callTerminate

	case "ReplaceAll":
		if len(ins.Call.Args) != 3 {
			e.addUnknown(fmt.Sprintf("unexpected strings.ReplaceAll arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		sVal, ok1 := e.evalValue(frame, ins.Call.Args[0])
		oldVal, ok2 := e.evalValue(frame, ins.Call.Args[1])
		newVal, ok3 := e.evalValue(frame, ins.Call.Args[2])
		if !ok1 || !ok2 || !ok3 {
			return callTerminate
		}
		sLen, sBytes, ok1 := e.toSymString(sVal)
		oldLen, oldBytes, ok2 := e.toSymString(oldVal)
		newLen, newBytes, ok3 := e.toSymString(newVal)
		if !ok1 || !ok2 || !ok3 {
			e.addUnknown(fmt.Sprintf("unsupported strings.ReplaceAll operands at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		curLen, curBytes := sLen, sBytes
		maxReps := len(sBytes)
		if maxReps > 4 {
			maxReps = 4
			e.addBounded("strings.ReplaceAll bounded to 4 replacements")
		}
		for r := 0; r < maxReps; r++ {
			curLen, curBytes = e.stringsReplaceOnce(curLen, curBytes, oldLen, oldBytes, newLen, newBytes, intW)
		}
		frame.env[ins] = symVal{kind: valSymString, strLen: curLen, strBytes: curBytes}
		return callContinue

	default:
		e.addUnknown(fmt.Sprintf("unsupported stdlib call strings.%s at %s", callee.Name(), e.posStr(ins.Pos())))
		return callTerminate
	}
}

// matchAt returns Bool: substr matches s starting at concrete position pos (and pos + subLen <= sLen).
func (e *Engine) matchAt(sLen smt.Expr, sBytes []smt.Expr, subLen smt.Expr, subBytes []smt.Expr, pos int, intW int) smt.Expr {
	posLit := smt.NewSignedBVLit(int64(pos), intW)
	conj := []smt.Expr{smt.BVSLe(smt.BVAdd(posLit, subLen), sLen)}
	for j := 0; j < len(subBytes); j++ {
		jLit := smt.NewSignedBVLit(int64(j), intW)
		inSub := smt.BVSLt(jLit, subLen)
		if pos+j < len(sBytes) {
			conj = append(conj, smt.Or(smt.Not(inSub), smt.Eq(sBytes[pos+j], subBytes[j])))
		} else {
			// Cannot be inSub if pos+j exceeds s's max capacity.
			conj = append(conj, smt.Not(inSub))
		}
	}
	return smt.And(conj...)
}

// stringsIndexExpr computes exact strings.Index(s, sub) in pure QF_BV.
func (e *Engine) stringsIndexExpr(sLen smt.Expr, sBytes []smt.Expr, subLen smt.Expr, subBytes []smt.Expr, intW int) smt.Expr {
	zero := smt.NewSignedBVLit(0, intW)
	negOne := smt.NewSignedBVLit(-1, intW)

	res := smt.Expr(negOne)
	for pos := len(sBytes) - 1; pos >= 0; pos-- {
		m := e.matchAt(sLen, sBytes, subLen, subBytes, pos, intW)
		res = smt.Ite(m, smt.NewSignedBVLit(int64(pos), intW), res)
	}
	// Go spec: strings.Index(s, "") == 0.
	return smt.Ite(smt.Eq(subLen, zero), zero, res)
}

// stringsLastIndexExpr computes exact strings.LastIndex(s, sub) in pure QF_BV.
func (e *Engine) stringsLastIndexExpr(sLen smt.Expr, sBytes []smt.Expr, subLen smt.Expr, subBytes []smt.Expr, intW int) smt.Expr {
	zero := smt.NewSignedBVLit(0, intW)
	negOne := smt.NewSignedBVLit(-1, intW)

	res := smt.Expr(negOne)
	for pos := 0; pos < len(sBytes); pos++ {
		m := e.matchAt(sLen, sBytes, subLen, subBytes, pos, intW)
		res = smt.Ite(m, smt.NewSignedBVLit(int64(pos), intW), res)
	}
	// Go spec: strings.LastIndex(s, "") == len(s).
	return smt.Ite(smt.Eq(subLen, zero), sLen, res)
}

// stringsCountExpr computes exact Go non-overlapping strings.Count(s, sub) in pure QF_BV.
func (e *Engine) stringsCountExpr(sLen smt.Expr, sBytes []smt.Expr, subLen smt.Expr, subBytes []smt.Expr, intW int) smt.Expr {
	zero := smt.NewSignedBVLit(0, intW)
	one := smt.NewSignedBVLit(1, intW)
	L := len(sBytes)

	// DP from right to left: dp[pos] = non-overlapping count of non-empty sub in s[pos:].
	dp := make([]smt.Expr, L+1)
	dp[L] = zero

	for pos := L - 1; pos >= 0; pos-- {
		m := e.matchAt(sLen, sBytes, subLen, subBytes, pos, intW)
		// If matched at pos, advance by subLen (non-overlapping!); else advance by 1.
		nextAfterMatch := smt.Expr(zero)
		for step := 1; step <= L-pos; step++ {
			nextAfterMatch = smt.Ite(
				smt.Eq(subLen, smt.NewSignedBVLit(int64(step), intW)),
				dp[pos+step],
				nextAfterMatch,
			)
		}
		dp[pos] = smt.Ite(m, smt.BVAdd(one, nextAfterMatch), dp[pos+1])
	}

	// Go spec: strings.Count(s, "") == len(s) + 1 (for ASCII/single-byte strings).
	return smt.Ite(smt.Eq(subLen, zero), smt.BVAdd(sLen, one), dp[0])
}

// stringsReplaceOnce replaces the first occurrence of old in s with repl (n == 1).
func (e *Engine) stringsReplaceOnce(sLen smt.Expr, sBytes []smt.Expr, oldLen smt.Expr, oldBytes []smt.Expr, newLen smt.Expr, newBytes []smt.Expr, intW int) (smt.Expr, []smt.Expr) {
	zero := smt.NewSignedBVLit(0, intW)
	idx := e.stringsIndexExpr(sLen, sBytes, oldLen, oldBytes, intW)
	found := smt.BVSGe(idx, zero)

	// prefix = s[0:idx], suffix = s[idx+oldLen : sLen]
	preLen, preBytes := e.stringSlice(sLen, sBytes, zero, idx)
	sufStart := smt.BVAdd(idx, oldLen)
	sufLen, sufBytes := e.stringSlice(sLen, sBytes, sufStart, sLen)

	pnLen, pnBytes := e.stringConcat(preLen, preBytes, newLen, newBytes)
	repLen, repBytes := e.stringConcat(pnLen, pnBytes, sufLen, sufBytes)

	finalLen := smt.Ite(found, repLen, sLen)
	maxOut := len(repBytes)
	if len(sBytes) > maxOut {
		maxOut = len(sBytes)
	}
	finalBytes := make([]smt.Expr, maxOut)
	for i := 0; i < maxOut; i++ {
		var rb, sb smt.Expr
		if i < len(repBytes) {
			rb = repBytes[i]
		} else {
			rb = smt.NewBVLit(0, 8)
		}
		if i < len(sBytes) {
			sb = sBytes[i]
		} else {
			sb = smt.NewBVLit(0, 8)
		}
		finalBytes[i] = smt.Ite(found, rb, sb)
	}
	return finalLen, finalBytes
}
