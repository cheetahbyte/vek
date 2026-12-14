package symexec

import (
	"context"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
	"time"

	"github.com/cheetahbyte/vek/internal/loader"
	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/smt"
	"golang.org/x/tools/go/ssa"
)

type valKind int

const (
	valBool valKind = iota
	valInt
	valStringConst
	valSymString
	valSlice
	valArray
	valSymElemPtr
	valGenerator
	valCustomGen
	valRapidT
	valTuple
	valPtr
	valNilPtr
	valStruct
	valClosure
	valUnsupported
	valVarargsArray
	valVarargsElemPtr
	valVarargsSlice
	valAnyBox
)

type symVal struct {
	kind        valKind
	expr        smt.Expr
	width       int
	signed      bool
	str         string
	strLen      smt.Expr
	strBytes    []smt.Expr
	sliceLen    smt.Expr
	sliceElems  []symVal
	elemType    types.Type
	symIdx      smt.Expr
	gen         rapidmodel.GenSpec
	sampleElems []symVal // concrete/symbolic elements for rapid.SampledFrom
	filters     []symVal // filter closures attached to a valGenerator
	customFn    *symVal  // closure for rapid.Custom
	tuple       []symVal
	addr        int
	fieldPath   []int
	structType  *types.Struct
	fields      []symVal
	fn          *ssa.Function
	bindings    []symVal
	reason      string
	varargs     []symVal
	elemIdx     int
	boxed       *symVal
}

type callFrame struct {
	fn          *ssa.Function
	env         map[ssa.Value]symVal
	blockVisits map[*ssa.BasicBlock]int

	// Return continuation into the caller frame (nil for root frame).
	resumeBlock *ssa.BasicBlock
	resumeIdx   int
	callInstr   *ssa.Call

	// Optional hook invoked when this frame returns (used for rapid.Filter predicates).
	onReturn func(st *execState, ret symVal)
}

func (f *callFrame) clone() *callFrame {
	envCopy := make(map[ssa.Value]symVal, len(f.env))
	for k, v := range f.env {
		envCopy[k] = cloneSymVal(v)
	}
	visitsCopy := make(map[*ssa.BasicBlock]int, len(f.blockVisits))
	for k, v := range f.blockVisits {
		visitsCopy[k] = v
	}
	return &callFrame{
		fn:          f.fn,
		env:         envCopy,
		blockVisits: visitsCopy,
		resumeBlock: f.resumeBlock,
		resumeIdx:   f.resumeIdx,
		callInstr:   f.callInstr,
		onReturn:    f.onReturn,
	}
}

type execState struct {
	frames      []*callFrame
	draws       []rapidmodel.DrawEvent
	mem         map[int]symVal
	nextAddr    int
	steps       int
	customDepth int
}

func (s *execState) clone() *execState {
	frames := make([]*callFrame, len(s.frames))
	for i, f := range s.frames {
		frames[i] = f.clone()
	}
	draws := make([]rapidmodel.DrawEvent, len(s.draws))
	copy(draws, s.draws)
	var memCopy map[int]symVal
	if len(s.mem) > 0 {
		memCopy = make(map[int]symVal, len(s.mem))
		for k, v := range s.mem {
			memCopy[k] = cloneSymVal(v)
		}
	}
	return &execState{
		frames:      frames,
		draws:       draws,
		mem:         memCopy,
		nextAddr:    s.nextAddr,
		steps:       s.steps,
		customDepth: s.customDepth,
	}
}

func (s *execState) top() *callFrame {
	return s.frames[len(s.frames)-1]
}

// Engine executes a single Target symbolically using Z3.
type Engine struct {
	target loader.Target
	cfg    Config
	solver smt.Solver
	replay ReplayFunc

	ctx           context.Context
	pathsExplored int
	validPaths    int
	foundFail     *Counterexample
	unknowns      []string
	bounded       []string
	seenDetail    map[string]bool
	nextVarID     int
}

// Check runs symbolic execution (and mandatory concrete replay) on target.
func Check(ctx context.Context, target loader.Target, cfg Config, replay ReplayFunc) Result {
	start := time.Now()
	res := Result{
		TestName: target.TestName,
		CheckPos: target.CheckPos,
	}

	if target.Unsupported != "" {
		res.Outcome = OutcomeUnknown
		res.Details = []string{target.Unsupported}
		res.Duration = time.Since(start)
		return res
	}
	if target.PropFunc == nil || target.PropFunc.Blocks == nil {
		res.Outcome = OutcomeUnknown
		res.Details = []string{"rapid.Check callback body is unavailable in SSA"}
		res.Duration = time.Since(start)
		return res
	}

	if cfg.Timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, cfg.Timeout)
		defer cancel()
	}

	solver, err := smt.NewZ3(smt.Z3Options{
		BinaryPath:   cfg.Z3Path,
		QueryTimeout: cfg.QueryTimeout,
	})
	if err != nil {
		res.Outcome = OutcomeUnknown
		res.Details = []string{fmt.Sprintf("solver initialization failed: %v", err)}
		res.Duration = time.Since(start)
		return res
	}
	defer solver.Close()

	eng := &Engine{
		target:     target,
		cfg:        cfg,
		solver:     solver,
		replay:     replay,
		ctx:        ctx,
		seenDetail: make(map[string]bool),
	}

	rootFrame := &callFrame{
		fn:          target.PropFunc,
		env:         make(map[ssa.Value]symVal),
		blockVisits: make(map[*ssa.BasicBlock]int),
	}
	if len(target.PropFunc.Params) == 1 {
		rootFrame.env[target.PropFunc.Params[0]] = symVal{kind: valRapidT}
	}

	initState := &execState{
		frames: []*callFrame{rootFrame},
	}

	// Bind any captured outer closure variables safely.
	eng.bindOuterFreeVars(initState, rootFrame)

	eng.enterBlock(initState, target.PropFunc.Blocks[0], -1)

	res.PathsExplored = eng.pathsExplored
	res.Duration = time.Since(start)

	switch {
	case eng.foundFail != nil:
		res.Outcome = OutcomeFail
		res.Counterexample = eng.foundFail
	case len(eng.unknowns) > 0:
		res.Outcome = OutcomeUnknown
		res.Details = eng.unknowns
	case len(eng.bounded) > 0:
		res.Outcome = OutcomeBounded
		res.Details = eng.bounded
	case eng.validPaths == 0:
		res.Outcome = OutcomeUnknown
		res.Details = []string{"vacuous property: no satisfiable non-skipped execution paths (all paths rejected by Filter/Skip)"}
	default:
		res.Outcome = OutcomeProven
	}

	return res
}

func (e *Engine) addUnknown(msg string) {
	if !e.seenDetail["U:"+msg] {
		e.seenDetail["U:"+msg] = true
		e.unknowns = append(e.unknowns, msg)
	}
}

func (e *Engine) addBounded(msg string) {
	if !e.seenDetail["B:"+msg] {
		e.seenDetail["B:"+msg] = true
		e.bounded = append(e.bounded, msg)
	}
}

func (e *Engine) enterBlock(st *execState, block *ssa.BasicBlock, predIdx int) {
	if e.foundFail != nil {
		return
	}
	if err := e.ctx.Err(); err != nil {
		e.addUnknown(fmt.Sprintf("verification budget exhausted: %v", err))
		return
	}

	frame := st.top()
	frame.blockVisits[block]++
	if frame.blockVisits[block] > e.cfg.MaxBlockVisits {
		e.addBounded(fmt.Sprintf("loop bound exceeded in %s (max %d visit per block)", frame.fn.Name(), e.cfg.MaxBlockVisits))
		return
	}

	// Resolve all Phi nodes at the top of the block using predIdx.
	var phiUpdates []struct {
		v   ssa.Value
		val symVal
	}
	instrIdx := 0
	for ; instrIdx < len(block.Instrs); instrIdx++ {
		phi, ok := block.Instrs[instrIdx].(*ssa.Phi)
		if !ok {
			break
		}
		if predIdx < 0 || predIdx >= len(phi.Edges) {
			e.addUnknown(fmt.Sprintf("invalid phi predecessor index %d in %s", predIdx, frame.fn.Name()))
			return
		}
		val, ok := e.evalValue(frame, phi.Edges[predIdx])
		if !ok {
			return
		}
		phiUpdates = append(phiUpdates, struct {
			v   ssa.Value
			val symVal
		}{v: phi, val: val})
	}
	for _, u := range phiUpdates {
		frame.env[u.v] = u.val
	}

	e.runFrom(st, block, instrIdx)
}

func (e *Engine) runFrom(st *execState, block *ssa.BasicBlock, startIdx int) {
	frame := st.top()
	for instrIdx := startIdx; instrIdx < len(block.Instrs); instrIdx++ {
		if e.foundFail != nil {
			return
		}
		st.steps++
		if st.steps > e.cfg.MaxSteps {
			e.addBounded(fmt.Sprintf("step bound exceeded (%d steps)", e.cfg.MaxSteps))
			return
		}

		instr := block.Instrs[instrIdx]
		switch ins := instr.(type) {
		case *ssa.BinOp:
			if !e.execBinOp(st, ins) {
				return
			}
		case *ssa.UnOp:
			if !e.execUnOp(st, ins) {
				return
			}
		case *ssa.Convert:
			if !e.execConvert(st, ins) {
				return
			}
		case *ssa.Call:
			if e.execCall(st, block, instrIdx, ins) == callTerminate {
				return
			}
		case *ssa.MakeClosure:
			fn, ok := ins.Fn.(*ssa.Function)
			if !ok {
				e.addUnknown(fmt.Sprintf("unsupported closure target %T at %s", ins.Fn, e.posStr(ins.Pos())))
				return
			}
			bindings := make([]symVal, len(ins.Bindings))
			for i, b := range ins.Bindings {
				bv, ok := e.evalValue(frame, b)
				if !ok {
					return
				}
				bindings[i] = bv
			}
			frame.env[ins] = symVal{kind: valClosure, fn: fn, bindings: bindings}
		case *ssa.Extract:
			tup, ok := e.evalValue(frame, ins.Tuple)
			if !ok {
				return
			}
			if tup.kind != valTuple || ins.Index < 0 || ins.Index >= len(tup.tuple) {
				e.addUnknown(fmt.Sprintf("unsupported extract at %s", e.posStr(ins.Pos())))
				return
			}
			frame.env[ins] = tup.tuple[ins.Index]
		case *ssa.Field:
			sv, ok := e.evalValue(frame, ins.X)
			if !ok {
				return
			}
			if sv.kind != valStruct || ins.Field < 0 || ins.Field >= len(sv.fields) {
				e.addUnknown(fmt.Sprintf("unsupported struct field read at %s", e.posStr(ins.Pos())))
				return
			}
			fv := sv.fields[ins.Field]
			if fv.kind == valUnsupported {
				e.addUnknown(fmt.Sprintf("%s at %s", fv.reason, e.posStr(ins.Pos())))
				return
			}
			frame.env[ins] = fv
		case *ssa.FieldAddr:
			pv, ok := e.evalValue(frame, ins.X)
			if !ok {
				return
			}
			if pv.kind == valNilPtr {
				e.reportFailure(st, "runtime error: invalid memory address or nil pointer dereference", ins.Pos())
				return
			}
			if pv.kind != valPtr {
				e.addUnknown(fmt.Sprintf("unsupported field address on %s at %s", ins.X.Type(), e.posStr(ins.Pos())))
				return
			}
			newPath := make([]int, len(pv.fieldPath)+1)
			copy(newPath, pv.fieldPath)
			newPath[len(pv.fieldPath)] = ins.Field
			frame.env[ins] = symVal{kind: valPtr, addr: pv.addr, fieldPath: newPath}

		case *ssa.Alloc:
			if ins.Comment == "varargs" {
				if arr, ok := ins.Type().Underlying().(*types.Pointer); ok {
					if arrType, ok := arr.Elem().Underlying().(*types.Array); ok {
						frame.env[ins] = symVal{
							kind:    valVarargsArray,
							varargs: make([]symVal, arrType.Len()),
						}
						continue
					}
				}
			}
			if ptrType, ok := ins.Type().Underlying().(*types.Pointer); ok {
				if zv, ok := e.zeroValue(ptrType.Elem(), false); ok {
					frame.env[ins] = st.allocCell(zv)
					continue
				}
			}
			e.addUnknown(fmt.Sprintf("unsupported allocation (%s) at %s", ins.Type(), e.posStr(ins.Pos())))
			return
		case *ssa.Index:
			base, ok := e.evalValue(frame, ins.X)
			if !ok {
				return
			}
			idxVal, ok := e.evalValue(frame, ins.Index)
			if !ok || idxVal.kind != valInt {
				e.addUnknown(fmt.Sprintf("unsupported index expression at %s", e.posStr(ins.Pos())))
				return
			}
			if base.kind == valStringConst || base.kind == valSymString {
				sLen, sBytes, ok := e.toSymString(base)
				if !ok {
					e.addUnknown(fmt.Sprintf("unsupported string index at %s", e.posStr(ins.Pos())))
					return
				}
				idxExpr := smt.ConvertBV(idxVal.expr, e.intBits(), idxVal.signed)
				if !e.checkIndexBounds(st, idxExpr, sLen, ins.Pos()) {
					return
				}
				bExpr := e.selectByte(sBytes, idxExpr)
				frame.env[ins] = symVal{kind: valInt, expr: bExpr, width: 8, signed: false}
				continue
			}
			if base.kind == valArray || base.kind == valSlice {
				idxExpr := smt.ConvertBV(idxVal.expr, e.intBits(), idxVal.signed)
				if !e.checkIndexBounds(st, idxExpr, base.sliceLen, ins.Pos()) {
					return
				}
				el, ok := e.selectSymVal(base.sliceElems, idxExpr)
				if !ok {
					e.addUnknown(fmt.Sprintf("unsupported array/slice index element at %s", e.posStr(ins.Pos())))
					return
				}
				frame.env[ins] = el
				continue
			}
			e.addUnknown(fmt.Sprintf("unsupported index on %s at %s", ins.X.Type(), e.posStr(ins.Pos())))
			return
		case *ssa.IndexAddr:
			base, ok := e.evalValue(frame, ins.X)
			if !ok {
				return
			}
			if base.kind == valVarargsArray {
				idxVal, ok := e.evalConstInt(ins.Index)
				if ok && idxVal >= 0 && int(idxVal) < len(base.varargs) {
					frame.env[ins] = symVal{
						kind:    valVarargsElemPtr,
						varargs: base.varargs,
						elemIdx: int(idxVal),
					}
					continue
				}
			}
			idxVal, ok := e.evalValue(frame, ins.Index)
			if !ok || idxVal.kind != valInt {
				e.addUnknown(fmt.Sprintf("unsupported index address at %s", e.posStr(ins.Pos())))
				return
			}
			idxExpr := smt.ConvertBV(idxVal.expr, e.intBits(), idxVal.signed)
			if base.kind == valPtr {
				arrVal, ok := st.readPtr(base)
				if ok && (arrVal.kind == valArray || arrVal.kind == valSlice) {
					if !e.checkIndexBounds(st, idxExpr, arrVal.sliceLen, ins.Pos()) {
						return
					}
					if lit, isLit := idxExpr.(smt.BVLit); isLit {
						ci := int(smt.SignExtendValue(lit.Value, e.intBits()))
						newPath := make([]int, len(base.fieldPath)+1)
						copy(newPath, base.fieldPath)
						newPath[len(base.fieldPath)] = ci
						frame.env[ins] = symVal{kind: valPtr, addr: base.addr, fieldPath: newPath}
						continue
					}
					frame.env[ins] = symVal{kind: valSymElemPtr, sliceElems: arrVal.sliceElems, symIdx: idxExpr}
					continue
				}
			}
			if base.kind == valSlice {
				if !e.checkIndexBounds(st, idxExpr, base.sliceLen, ins.Pos()) {
					return
				}
				frame.env[ins] = symVal{kind: valSymElemPtr, sliceElems: base.sliceElems, symIdx: idxExpr}
				continue
			}
			e.addUnknown(fmt.Sprintf("unsupported indexing at %s", e.posStr(ins.Pos())))
			return
		case *ssa.MakeSlice:
			lenVal, ok := e.evalValue(frame, ins.Len)
			if !ok || lenVal.kind != valInt {
				e.addUnknown(fmt.Sprintf("unsupported MakeSlice length at %s", e.posStr(ins.Pos())))
				return
			}
			slType, ok := ins.Type().Underlying().(*types.Slice)
			if !ok {
				e.addUnknown(fmt.Sprintf("unsupported MakeSlice type %s at %s", ins.Type(), e.posStr(ins.Pos())))
				return
			}
			maxL := e.cfg.MaxSeqLen
			lenExpr := smt.ConvertBV(lenVal.expr, e.intBits(), lenVal.signed)
			if lit, isLit := lenExpr.(smt.BVLit); isLit {
				n := int(smt.SignExtendValue(lit.Value, e.intBits()))
				if n < 0 {
					e.reportFailure(st, "runtime error: makeslice: len out of range", ins.Pos())
					return
				}
				if n > 64 {
					e.addBounded(fmt.Sprintf("MakeSlice length %d exceeds bound", n))
					return
				}
				maxL = n
			} else {
				e.addBounded(fmt.Sprintf("symbolic MakeSlice length bounded to max %d", maxL))
				if err := e.solver.Assert(smt.And(
					smt.BVSGe(lenExpr, smt.NewSignedBVLit(0, e.intBits())),
					smt.BVSLe(lenExpr, smt.NewSignedBVLit(int64(maxL), e.intBits())),
				)); err != nil {
					e.addUnknown(fmt.Sprintf("solver assert MakeSlice bound failed: %v", err))
					return
				}
			}
			elems := make([]symVal, maxL)
			for i := range elems {
				zv, ok := e.zeroValue(slType.Elem(), false)
				if !ok {
					e.addUnknown(fmt.Sprintf("unsupported MakeSlice element type %s at %s", slType.Elem(), e.posStr(ins.Pos())))
					return
				}
				elems[i] = zv
			}
			frame.env[ins] = symVal{kind: valSlice, sliceLen: lenExpr, sliceElems: elems, elemType: slType.Elem()}
			continue
		case *ssa.MakeInterface:
			inner, ok := e.evalValue(frame, ins.X)
			if !ok {
				return
			}
			cp := inner
			frame.env[ins] = symVal{kind: valAnyBox, boxed: &cp}
		case *ssa.Store:
			addr, ok := e.evalValue(frame, ins.Addr)
			if !ok {
				return
			}
			val, ok := e.evalValue(frame, ins.Val)
			if !ok {
				return
			}
			if addr.kind == valVarargsElemPtr && addr.elemIdx >= 0 && addr.elemIdx < len(addr.varargs) {
				addr.varargs[addr.elemIdx] = val
				continue
			}
			if addr.kind == valNilPtr {
				e.reportFailure(st, "runtime error: invalid memory address or nil pointer dereference", ins.Pos())
				return
			}
			if addr.kind == valPtr {
				if st.writePtr(addr, val) {
					continue
				}
			}
			e.addUnknown(fmt.Sprintf("unsupported store at %s", e.posStr(ins.Pos())))
			return
		case *ssa.Slice:
			base, ok := e.evalValue(frame, ins.X)
			if !ok {
				return
			}
			if base.kind == valVarargsArray && ins.Low == nil && ins.High == nil && ins.Max == nil {
				frame.env[ins] = symVal{
					kind:    valVarargsSlice,
					varargs: base.varargs,
				}
				continue
			}
			if !e.execSlice(st, ins, base) {
				return
			}
			continue

		case *ssa.If:
			e.execIf(st, block, ins)
			return
		case *ssa.Jump:
			succ := block.Succs[0]
			e.enterBlock(st, succ, predIndexOf(succ, block))
			return
		case *ssa.Return:
			var retVal symVal
			hasRet := false
			if len(ins.Results) == 1 {
				v, ok := e.evalValue(frame, ins.Results[0])
				if !ok {
					return
				}
				retVal = v
				hasRet = true
			} else if len(ins.Results) > 1 {
				elems := make([]symVal, len(ins.Results))
				for i, r := range ins.Results {
					v, ok := e.evalValue(frame, r)
					if !ok {
						return
					}
					elems[i] = v
				}
				retVal = symVal{kind: valTuple, tuple: elems}
				hasRet = true
			}

			if len(st.frames) == 1 {
				e.pathsExplored++
				e.validPaths++
				return
			}

			// Pop callee frame and resume caller (or run onReturn hook).
			onRet := frame.onReturn
			resumeBlock := frame.resumeBlock
			resumeIdx := frame.resumeIdx
			callInstr := frame.callInstr

			st.frames = st.frames[:len(st.frames)-1]
			if onRet != nil {
				onRet(st, retVal)
				return
			}
			caller := st.top()
			if hasRet {
				caller.env[callInstr] = retVal
			}
			e.runFrom(st, resumeBlock, resumeIdx)
			return
		case *ssa.Panic:
			msg := "panic"
			if v, ok := e.evalValue(frame, ins.X); ok {
				if s := extractMsg(v); s != "" {
					msg = "panic: " + s
				}
			}
			e.reportFailure(st, msg, ins.Pos())
			return
		case *ssa.DebugRef:
			// No-op debug metadata.
		default:
			e.addUnknown(fmt.Sprintf("unsupported SSA instruction %T at %s", instr, e.posStr(instr.Pos())))
			return
		}
	}
}

type callResult int

const (
	callContinue  callResult = iota // completed inline; continue executing next instruction
	callTerminate                   // callee took over, or path terminated (fail/skip/unknown/bounded)
)

// execCall executes a call instruction and returns whether the current block loop should continue or terminate.
func (e *Engine) execCall(st *execState, block *ssa.BasicBlock, instrIdx int, ins *ssa.Call) callResult {
	frame := st.top()
	if ins.Call.IsInvoke() {
		e.addUnknown(fmt.Sprintf("unsupported interface method call %s at %s", ins.Call.Method.Name(), e.posStr(ins.Pos())))
		return callTerminate
	}

	// Handle Go built-ins (len, cap, append).
	if b, ok := ins.Call.Value.(*ssa.Builtin); ok {
		return e.execBuiltin(st, ins, b)
	}

	callee := ins.Call.StaticCallee()
	var freeBindings []symVal

	if callee == nil {
		// Check if it's a known closure value.
		cv, ok := e.evalValue(frame, ins.Call.Value)
		if !ok {
			return callTerminate
		}
		if cv.kind != valClosure || cv.fn == nil {
			e.addUnknown(fmt.Sprintf("unsupported dynamic function call at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		callee = cv.fn
		freeBindings = cv.bindings
	}

	// 1. Handle pgregory.net/rapid calls inline.
	if rapidmodel.IsRapidPkg(callee) {
		return e.execRapidCall(st, block, instrIdx, ins, callee)
	}

	// 1b. Handle modeled Go standard library packages (strings).
	if callee.Pkg != nil && callee.Pkg.Pkg != nil && callee.Pkg.Pkg.Path() == "strings" {
		return e.execStringsPkg(st, ins, callee)
	}

	// 2. Direct call to a pure helper function or closure whose SSA body is available.
	if callee.Blocks == nil {
		e.addUnknown(fmt.Sprintf("unsupported external function call %s at %s", callee.String(), e.posStr(ins.Pos())))
		return callTerminate
	}
	if len(st.frames) >= e.cfg.MaxCallDepth {
		e.addBounded(fmt.Sprintf("call depth bound exceeded (%d) calling %s", e.cfg.MaxCallDepth, callee.Name()))
		return callTerminate
	}

	args := make([]symVal, len(ins.Call.Args))
	for i, arg := range ins.Call.Args {
		v, ok := e.evalValue(frame, arg)
		if !ok {
			return callTerminate
		}
		args[i] = v
	}

	calleeFrame := &callFrame{
		fn:          callee,
		env:         make(map[ssa.Value]symVal, len(callee.Params)+len(callee.FreeVars)),
		blockVisits: make(map[*ssa.BasicBlock]int),
		resumeBlock: block,
		resumeIdx:   instrIdx + 1,
		callInstr:   ins,
	}
	for i, param := range callee.Params {
		calleeFrame.env[param] = args[i]
	}
	for i, fv := range callee.FreeVars {
		if i < len(freeBindings) {
			calleeFrame.env[fv] = freeBindings[i]
		}
	}

	st.frames = append(st.frames, calleeFrame)
	e.enterBlock(st, callee.Blocks[0], -1)
	return callTerminate
}

// execRapidCall handles pgregory.net/rapid calls inline.
func (e *Engine) execRapidCall(st *execState, block *ssa.BasicBlock, instrIdx int, ins *ssa.Call, callee *ssa.Function) callResult {
	frame := st.top()

	// 1. (*Generator[V]).Filter(fn)
	if rapidmodel.IsGeneratorFilter(callee) {
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected rapid.Filter arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		genVal, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok || genVal.kind != valGenerator {
			e.addUnknown(fmt.Sprintf("unsupported generator passed to Filter at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		predVal, ok := e.evalValue(frame, ins.Call.Args[1])
		if !ok {
			return callTerminate
		}
		if predVal.kind != valClosure || predVal.fn == nil || predVal.fn.Blocks == nil {
			e.addUnknown(fmt.Sprintf("unsupported filter predicate at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		newGen := cloneSymVal(genVal)
		newGen.filters = append(newGen.filters, predVal)
		frame.env[ins] = newGen
		return callContinue
	}

	// 2. (*Generator[V]).Draw(t, label)
	if rapidmodel.IsGeneratorDraw(callee) {
		if len(ins.Call.Args) != 3 {
			e.addUnknown(fmt.Sprintf("unexpected rapid.Draw arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		genVal, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok {
			return callTerminate
		}
		// rapid.Custom(fn).Draw(t, label): execute fn(t) symbolically directly.
		if genVal.kind == valCustomGen && genVal.customFn != nil && genVal.customFn.fn != nil && genVal.customFn.fn.Blocks != nil {
			cf := genVal.customFn
			if len(st.frames) >= e.cfg.MaxCallDepth {
				e.addBounded(fmt.Sprintf("call depth bound exceeded (%d) in rapid.Custom", e.cfg.MaxCallDepth))
				return callTerminate
			}
			calleeFrame := &callFrame{
				fn:          cf.fn,
				env:         make(map[ssa.Value]symVal, len(cf.fn.Params)+len(cf.fn.FreeVars)),
				blockVisits: make(map[*ssa.BasicBlock]int),
				onReturn: func(st *execState, ret symVal) {
					st.customDepth--
					caller := st.top()
					caller.env[ins] = ret
					e.runFrom(st, block, instrIdx+1)
				},
			}
			if len(cf.fn.Params) == 1 {
				calleeFrame.env[cf.fn.Params[0]] = symVal{kind: valRapidT}
			}
			for i, fv := range cf.fn.FreeVars {
				if i < len(cf.bindings) {
					calleeFrame.env[fv] = cf.bindings[i]
				}
			}
			st.customDepth++
			st.frames = append(st.frames, calleeFrame)
			e.enterBlock(st, cf.fn.Blocks[0], -1)
			return callTerminate
		}
		if genVal.kind != valGenerator {
			e.addUnknown(fmt.Sprintf("unsupported generator passed to Draw at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		labelVal, ok := e.evalValue(frame, ins.Call.Args[2])
		if !ok {
			return callTerminate
		}
		label := ""
		if labelVal.kind == valStringConst {
			label = labelVal.str
		}
		if label == "" {
			label = fmt.Sprintf("#%d", len(st.draws))
		}

		e.nextVarID++
		id := e.nextVarID
		varName := fmt.Sprintf("draw_%d", id)
		spec := genVal.gen

		// Handle GenString, GenSlice, and GenSampledFrom draws.
		switch spec.Kind {
		case rapidmodel.GenString:
			return e.execDrawString(st, block, instrIdx, ins, genVal, label, id)
		case rapidmodel.GenSlice:
			return e.execDrawSlice(st, block, instrIdx, ins, genVal, label, id)
		case rapidmodel.GenSampledFrom:
			return e.execDrawSampledFrom(st, block, instrIdx, ins, genVal, label, id)
		}

		var smtVar smt.Var
		if spec.Kind == rapidmodel.GenBool {
			smtVar = smt.Var{Name: varName, Sort_: smt.BoolSort}
		} else {
			smtVar = smt.Var{Name: varName, Sort_: smt.BVSort(spec.BitWidth)}
		}

		if err := e.solver.DeclareConst(smtVar); err != nil {
			e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
			return callTerminate
		}

		var minVarName, maxVarName string
		var drawnVal symVal

		// Assert exact generator domain constraints (constant or dependent/symbolic).
		switch spec.Kind {
		case rapidmodel.GenSignedInt:
			lo := spec.MinExpr
			hi := spec.MaxExpr
			if lo == nil {
				lo = smt.NewSignedBVLit(spec.SMin, spec.BitWidth)
			}
			if hi == nil {
				hi = smt.NewSignedBVLit(spec.SMax, spec.BitWidth)
			}
			if spec.HasSymbolicBounds {
				minVarName = fmt.Sprintf("draw_min_%d", id)
				maxVarName = fmt.Sprintf("draw_max_%d", id)
				minV := smt.Var{Name: minVarName, Sort_: smt.BVSort(spec.BitWidth)}
				maxV := smt.Var{Name: maxVarName, Sort_: smt.BVSort(spec.BitWidth)}
				if err := e.solver.DeclareConst(minV); err != nil {
					e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
					return callTerminate
				}
				if err := e.solver.DeclareConst(maxV); err != nil {
					e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
					return callTerminate
				}
				if err := e.solver.Assert(smt.And(smt.Eq(minV, lo), smt.Eq(maxV, hi))); err != nil {
					e.addUnknown(fmt.Sprintf("solver assert bound vars failed: %v", err))
					return callTerminate
				}
			}
			if err := e.solver.Assert(smt.And(smt.BVSGe(smtVar, lo), smt.BVSLe(smtVar, hi))); err != nil {
				e.addUnknown(fmt.Sprintf("solver assert domain failed: %v", err))
				return callTerminate
			}
			drawnVal = symVal{kind: valInt, expr: smtVar, width: spec.BitWidth, signed: true}

		case rapidmodel.GenUnsignedInt:
			lo := spec.MinExpr
			hi := spec.MaxExpr
			if lo == nil {
				lo = smt.NewBVLit(spec.UMin, spec.BitWidth)
			}
			if hi == nil {
				hi = smt.NewBVLit(spec.UMax, spec.BitWidth)
			}
			if spec.HasSymbolicBounds {
				minVarName = fmt.Sprintf("draw_min_%d", id)
				maxVarName = fmt.Sprintf("draw_max_%d", id)
				minV := smt.Var{Name: minVarName, Sort_: smt.BVSort(spec.BitWidth)}
				maxV := smt.Var{Name: maxVarName, Sort_: smt.BVSort(spec.BitWidth)}
				if err := e.solver.DeclareConst(minV); err != nil {
					e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
					return callTerminate
				}
				if err := e.solver.DeclareConst(maxV); err != nil {
					e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
					return callTerminate
				}
				if err := e.solver.Assert(smt.And(smt.Eq(minV, lo), smt.Eq(maxV, hi))); err != nil {
					e.addUnknown(fmt.Sprintf("solver assert bound vars failed: %v", err))
					return callTerminate
				}
			}
			if err := e.solver.Assert(smt.And(smt.BVUGe(smtVar, lo), smt.BVULe(smtVar, hi))); err != nil {
				e.addUnknown(fmt.Sprintf("solver assert domain failed: %v", err))
				return callTerminate
			}
			drawnVal = symVal{kind: valInt, expr: smtVar, width: spec.BitWidth, signed: false}

		case rapidmodel.GenBool:
			drawnVal = symVal{kind: valBool, expr: smtVar}
		}

		frame.env[ins] = drawnVal
		st.draws = append(st.draws, rapidmodel.DrawEvent{
			Index:         len(st.draws),
			Label:         label,
			VarName:       varName,
			MinVarName:    minVarName,
			MaxVarName:    maxVarName,
			HiddenFromLog: st.customDepth > 0,
			Spec:          spec,
		})

		if len(genVal.filters) > 0 {
			e.applyFilters(st, block, instrIdx+1, drawnVal, genVal.filters, 0)
			return callTerminate
		}
		return callContinue
	}

	// 3. (*rapid.T) methods
	if method, ok := rapidmodel.IsRapidTMethod(callee); ok {
		switch method {
		case "Fatal", "Fatalf", "Error", "Errorf", "Fail", "FailNow":
			reason := e.extractRapidFailureReason(frame, method, ins.Call.Args)
			e.reportFailure(st, reason, ins.Pos())
			return callTerminate
		case "Skip", "Skipf", "SkipNow":
			e.pathsExplored++
			return callTerminate
		case "Log", "Logf", "Helper":
			return callContinue
		default:
			e.addUnknown(fmt.Sprintf("unsupported (*rapid.T).%s call at %s", method, e.posStr(ins.Pos())))
			return callTerminate
		}
	}

	// 4. Non-integer rapid.* constructors: String, StringN, SampledFrom, SliceOf, SliceOfN, Custom.
	baseName := callee.Name()
	if idx := strings.IndexByte(baseName, '['); idx >= 0 {
		baseName = baseName[:idx]
	}
	switch baseName {
	case "String":
		frame.env[ins] = symVal{
			kind: valGenerator,
			gen: rapidmodel.GenSpec{
				Kind: rapidmodel.GenString, TypeName: "string", MinLen: 0, MaxLen: -1,
			},
		}
		return callContinue
	case "StringN":
		if len(ins.Call.Args) != 3 {
			e.addUnknown(fmt.Sprintf("unexpected rapid.StringN arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		minR, ok1 := e.evalConstInt(ins.Call.Args[0])
		maxR, ok2 := e.evalConstInt(ins.Call.Args[1])
		maxB, ok3 := e.evalConstInt(ins.Call.Args[2])
		if !ok1 || !ok2 || !ok3 {
			e.addUnknown(fmt.Sprintf("non-constant bounds in rapid.StringN at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		minL := int(minR)
		if minL < 0 {
			minL = 0
		}
		maxL := int(maxR)
		if maxB >= 0 && (maxL < 0 || int(maxB) < maxL) {
			maxL = int(maxB)
		}
		frame.env[ins] = symVal{
			kind: valGenerator,
			gen: rapidmodel.GenSpec{
				Kind: rapidmodel.GenString, TypeName: "string", MinLen: minL, MaxLen: maxL,
			},
		}
		return callContinue
	case "SampledFrom":
		if len(ins.Call.Args) != 1 {
			e.addUnknown(fmt.Sprintf("unexpected rapid.SampledFrom arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		slVal, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok || (slVal.kind != valSlice && slVal.kind != valArray) {
			e.addUnknown(fmt.Sprintf("unsupported slice passed to rapid.SampledFrom at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		lenLit, isConstLen := slVal.sliceLen.(smt.BVLit)
		if !isConstLen {
			e.addUnknown(fmt.Sprintf("symbolic slice length in rapid.SampledFrom at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		n := int(smt.SignExtendValue(lenLit.Value, e.intBits()))
		if n <= 0 {
			e.reportFailure(st, "empty slice passed to SampledFrom", ins.Pos())
			return callTerminate
		}
		elems := slVal.sliceElems[:n]
		frame.env[ins] = symVal{
			kind:        valGenerator,
			sampleElems: elems,
			gen: rapidmodel.GenSpec{
				Kind:       rapidmodel.GenSampledFrom,
				SampleSize: n,
			},
		}
		return callContinue
	case "SliceOf", "SliceOfN":
		if (baseName == "SliceOf" && len(ins.Call.Args) != 1) || (baseName == "SliceOfN" && len(ins.Call.Args) != 3) {
			e.addUnknown(fmt.Sprintf("unexpected rapid.%s arity at %s", baseName, e.posStr(ins.Pos())))
			return callTerminate
		}
		elemGen, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok || elemGen.kind != valGenerator {
			e.addUnknown(fmt.Sprintf("unsupported element generator in rapid.%s at %s", baseName, e.posStr(ins.Pos())))
			return callTerminate
		}
		minL, maxL := 0, -1
		if baseName == "SliceOfN" {
			mn, ok1 := e.evalConstInt(ins.Call.Args[1])
			mx, ok2 := e.evalConstInt(ins.Call.Args[2])
			if !ok1 || !ok2 {
				e.addUnknown(fmt.Sprintf("non-constant bounds in rapid.SliceOfN at %s", e.posStr(ins.Pos())))
				return callTerminate
			}
			if mn > 0 {
				minL = int(mn)
			}
			maxL = int(mx)
		}
		elemSpecCopy := elemGen.gen
		frame.env[ins] = symVal{
			kind: valGenerator,
			gen: rapidmodel.GenSpec{
				Kind:     rapidmodel.GenSlice,
				TypeName: elemSpecCopy.TypeName,
				MinLen:   minL,
				MaxLen:   maxL,
				ElemSpec: &elemSpecCopy,
			},
		}
		return callContinue
	case "Custom":
		if len(ins.Call.Args) != 1 {
			e.addUnknown(fmt.Sprintf("unexpected rapid.Custom arity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		fnVal, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok || fnVal.kind != valClosure || fnVal.fn == nil || fnVal.fn.Blocks == nil {
			e.addUnknown(fmt.Sprintf("unsupported generator function in rapid.Custom at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		cp := fnVal
		frame.env[ins] = symVal{kind: valCustomGen, customFn: &cp}
		return callContinue
	}

	// 5. Supported rapid.* integer/bool generator constructors (constant OR dependent symbolic bounds).
	info, ok := rapidmodel.LookupConstructor(callee.Name(), e.target.Sizes)
	if !ok {
		e.addUnknown(fmt.Sprintf("unsupported rapid call rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
		return callTerminate
	}

	var minExpr, maxExpr smt.Expr
	switch info.Mode {
	case rapidmodel.BoundNone:
	case rapidmodel.BoundMin:
		if len(ins.Call.Args) != 1 {
			e.addUnknown(fmt.Sprintf("unexpected argument count for rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return callTerminate
		}
		v, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok || v.kind != valInt {
			e.addUnknown(fmt.Sprintf("unsupported bound in rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return callTerminate
		}
		minExpr = v.expr
	case rapidmodel.BoundMax:
		if len(ins.Call.Args) != 1 {
			e.addUnknown(fmt.Sprintf("unexpected argument count for rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return callTerminate
		}
		v, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok || v.kind != valInt {
			e.addUnknown(fmt.Sprintf("unsupported bound in rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return callTerminate
		}
		maxExpr = v.expr
	case rapidmodel.BoundRange:
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected argument count for rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return callTerminate
		}
		v0, ok0 := e.evalValue(frame, ins.Call.Args[0])
		v1, ok1 := e.evalValue(frame, ins.Call.Args[1])
		if !ok0 || !ok1 || v0.kind != valInt || v1.kind != valInt {
			e.addUnknown(fmt.Sprintf("unsupported bounds in rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return callTerminate
		}
		minExpr, maxExpr = v0.expr, v1.expr
	}

	spec, err := rapidmodel.BuildSymbolicGenSpec(info, minExpr, maxExpr)
	if err != nil {
		e.reportFailure(st, err.Error(), ins.Pos())
		return callTerminate
	}

	// For symbolic bounds, Rapid panics if min > max. Check feasibility of invalid range!
	if spec.HasSymbolicBounds {
		var invalidRange smt.Expr
		if spec.Signed {
			invalidRange = smt.BVSGt(spec.MinExpr, spec.MaxExpr)
		} else {
			invalidRange = smt.BVUGt(spec.MinExpr, spec.MaxExpr)
		}
		sat, err := e.checkFeasible(invalidRange)
		if err != nil {
			e.addUnknown(fmt.Sprintf("solver error checking range validity at %s: %v", e.posStr(ins.Pos()), err))
			return callTerminate
		}
		if sat == smt.StatusUnknown {
			e.addUnknown(fmt.Sprintf("solver returned unknown checking range validity at %s", e.posStr(ins.Pos())))
			return callTerminate
		}
		if sat == smt.StatusSat {
			if err := e.solver.Push(); err == nil {
				_ = e.solver.Assert(invalidRange)
				if s2, err2 := e.solver.CheckSat(e.ctx); err2 == nil && s2 == smt.StatusSat {
					e.reportFailure(st, "invalid integer range", ins.Pos())
				}
				_ = e.solver.Pop()
			}
			if e.foundFail != nil {
				return callTerminate
			}
		}
		if err := e.solver.Assert(smt.Not(invalidRange)); err != nil {
			e.addUnknown(fmt.Sprintf("solver assert valid range failed: %v", err))
			return callTerminate
		}
	}

	frame.env[ins] = symVal{kind: valGenerator, gen: spec}
	return callContinue
}

// applyFilters evaluates attached rapid.Filter predicates in order, asserting each returns true,
// and then resumes the caller block at resumeIdx.
func (e *Engine) applyFilters(st *execState, resumeBlock *ssa.BasicBlock, resumeIdx int, drawn symVal, filters []symVal, idx int) {
	if idx >= len(filters) {
		e.runFrom(st, resumeBlock, resumeIdx)
		return
	}
	pred := filters[idx]
	predFrame := &callFrame{
		fn:          pred.fn,
		env:         make(map[ssa.Value]symVal, len(pred.fn.Params)+len(pred.fn.FreeVars)),
		blockVisits: make(map[*ssa.BasicBlock]int),
		onReturn: func(st *execState, ret symVal) {
			if ret.kind != valBool {
				e.addUnknown("rapid.Filter predicate did not return bool")
				return
			}
			sat, err := e.checkFeasible(ret.expr)
			if err != nil {
				e.addUnknown(fmt.Sprintf("solver error checking rapid.Filter: %v", err))
				return
			}
			if sat == smt.StatusUnknown {
				e.addUnknown("solver returned unknown checking rapid.Filter")
				return
			}
			if sat == smt.StatusUnsat {
				// Filter rejects this path; discard cleanly.
				e.pathsExplored++
				return
			}
			if err := e.solver.Push(); err != nil {
				e.addUnknown(fmt.Sprintf("solver push error: %v", err))
				return
			}
			if err := e.solver.Assert(ret.expr); err != nil {
				_ = e.solver.Pop()
				e.addUnknown(fmt.Sprintf("solver assert filter error: %v", err))
				return
			}
			e.applyFilters(st, resumeBlock, resumeIdx, drawn, filters, idx+1)
			_ = e.solver.Pop()
		},
	}
	if len(pred.fn.Params) == 1 {
		predFrame.env[pred.fn.Params[0]] = drawn
	}
	for i, fv := range pred.fn.FreeVars {
		if i < len(pred.bindings) {
			predFrame.env[fv] = pred.bindings[i]
		}
	}
	st.frames = append(st.frames, predFrame)
	e.enterBlock(st, pred.fn.Blocks[0], -1)
}

func (e *Engine) execIf(st *execState, block *ssa.BasicBlock, ins *ssa.If) {
	frame := st.top()
	condVal, ok := e.evalValue(frame, ins.Cond)
	if !ok {
		return
	}
	if condVal.kind != valBool {
		e.addUnknown(fmt.Sprintf("non-boolean branch condition at %s", e.posStr(ins.Pos())))
		return
	}

	thenBlock := block.Succs[0]
	elseBlock := block.Succs[1]

	if lit, isLit := condVal.expr.(smt.BoolLit); isLit {
		if lit {
			e.enterBlock(st, thenBlock, predIndexOf(thenBlock, block))
		} else {
			e.enterBlock(st, elseBlock, predIndexOf(elseBlock, block))
		}
		return
	}

	thenSat, err := e.checkFeasible(condVal.expr)
	if err != nil {
		e.addUnknown(fmt.Sprintf("solver error at branch %s: %v", e.posStr(ins.Pos()), err))
		return
	}
	elseSat, err := e.checkFeasible(smt.Not(condVal.expr))
	if err != nil {
		e.addUnknown(fmt.Sprintf("solver error at branch %s: %v", e.posStr(ins.Pos()), err))
		return
	}

	if thenSat == smt.StatusUnknown {
		e.addUnknown(fmt.Sprintf("solver returned unknown on true branch at %s", e.posStr(ins.Pos())))
	}
	if elseSat == smt.StatusUnknown {
		e.addUnknown(fmt.Sprintf("solver returned unknown on false branch at %s", e.posStr(ins.Pos())))
	}

	if e.pathsExplored >= e.cfg.MaxPaths {
		e.addBounded(fmt.Sprintf("path bound exceeded (max %d paths)", e.cfg.MaxPaths))
		return
	}

	bothFeasible := thenSat == smt.StatusSat && elseSat == smt.StatusSat
	var elseState *execState
	if bothFeasible {
		elseState = st.clone()
	}

	if thenSat == smt.StatusSat && e.foundFail == nil {
		if err := e.solver.Push(); err != nil {
			e.addUnknown(fmt.Sprintf("solver push error: %v", err))
			return
		}
		if err := e.solver.Assert(condVal.expr); err != nil {
			_ = e.solver.Pop()
			e.addUnknown(fmt.Sprintf("solver assert error: %v", err))
			return
		}
		e.enterBlock(st, thenBlock, predIndexOf(thenBlock, block))
		if err := e.solver.Pop(); err != nil {
			e.addUnknown(fmt.Sprintf("solver pop error: %v", err))
			return
		}
	}

	if elseSat == smt.StatusSat && e.foundFail == nil {
		if e.pathsExplored >= e.cfg.MaxPaths {
			e.addBounded(fmt.Sprintf("path bound exceeded (max %d paths)", e.cfg.MaxPaths))
			return
		}
		nextState := st
		if bothFeasible {
			nextState = elseState
		}
		if err := e.solver.Push(); err != nil {
			e.addUnknown(fmt.Sprintf("solver push error: %v", err))
			return
		}
		if err := e.solver.Assert(smt.Not(condVal.expr)); err != nil {
			_ = e.solver.Pop()
			e.addUnknown(fmt.Sprintf("solver assert error: %v", err))
			return
		}
		e.enterBlock(nextState, elseBlock, predIndexOf(elseBlock, block))
		if err := e.solver.Pop(); err != nil {
			e.addUnknown(fmt.Sprintf("solver pop error: %v", err))
			return
		}
	}
}

func (e *Engine) checkFeasible(cond smt.Expr) (smt.Status, error) {
	if err := e.solver.Push(); err != nil {
		return smt.StatusUnknown, err
	}
	if err := e.solver.Assert(cond); err != nil {
		_ = e.solver.Pop()
		return smt.StatusUnknown, err
	}
	st, err := e.solver.CheckSat(e.ctx)
	popErr := e.solver.Pop()
	if err != nil {
		return smt.StatusUnknown, err
	}
	if popErr != nil {
		return smt.StatusUnknown, popErr
	}
	return st, nil
}

func (e *Engine) reportFailure(st *execState, reason string, pos token.Pos) {
	e.pathsExplored++

	status, err := e.solver.CheckSat(e.ctx)
	if err != nil {
		e.addUnknown(fmt.Sprintf("solver error extracting counterexample: %v", err))
		return
	}
	if status != smt.StatusSat {
		if status == smt.StatusUnknown {
			e.addUnknown(fmt.Sprintf("solver returned unknown extracting counterexample at %s", e.posStr(pos)))
		}
		return
	}

	var vars []smt.Var
	intW := e.intBits()
	for _, d := range st.draws {
		switch d.Spec.Kind {
		case rapidmodel.GenBool:
			vars = append(vars, smt.Var{Name: d.VarName, Sort_: smt.BoolSort})
		case rapidmodel.GenString:
			vars = append(vars, smt.Var{Name: d.LenVarName, Sort_: smt.BVSort(intW)})
			for _, ev := range d.ElemVars {
				vars = append(vars, smt.Var{Name: ev, Sort_: smt.BVSort(8)})
			}
		case rapidmodel.GenSampledFrom:
			vars = append(vars, smt.Var{Name: d.VarName, Sort_: smt.BVSort(intW)})
		case rapidmodel.GenSlice:
			vars = append(vars, smt.Var{Name: d.LenVarName, Sort_: smt.BVSort(intW)})
			if d.Spec.ElemSpec != nil {
				for _, ev := range d.ElemVars {
					if d.Spec.ElemSpec.Kind == rapidmodel.GenBool {
						vars = append(vars, smt.Var{Name: ev, Sort_: smt.BoolSort})
					} else {
						vars = append(vars, smt.Var{Name: ev, Sort_: smt.BVSort(d.Spec.ElemSpec.BitWidth)})
					}
				}
			}
		default:
			bvSort := smt.BVSort(d.Spec.BitWidth)
			vars = append(vars, smt.Var{Name: d.VarName, Sort_: bvSort})
			if d.MinVarName != "" {
				vars = append(vars, smt.Var{Name: d.MinVarName, Sort_: bvSort})
			}
			if d.MaxVarName != "" {
				vars = append(vars, smt.Var{Name: d.MaxVarName, Sort_: bvSort})
			}
		}
	}

	vals, err := e.solver.GetValues(e.ctx, vars)
	if err != nil {
		e.addUnknown(fmt.Sprintf("solver get-value failed: %v", err))
		return
	}

	draws := make([]ConcreteDraw, len(st.draws))
	for i, d := range st.draws {
		spec := d.Spec
		switch spec.Kind {
		case rapidmodel.GenString:
			n := int(vals[d.LenVarName].Signed())
			if n < 0 {
				n = 0
			}
			if n > len(d.ElemVars) {
				n = len(d.ElemVars)
			}
			buf := make([]byte, n)
			for j := 0; j < n; j++ {
				buf[j] = byte(vals[d.ElemVars[j]].Uint64)
			}
			draws[i] = ConcreteDraw{
				Index:  d.Index,
				Label:  d.Label,
				Spec:   spec,
				StrVal: string(buf),
			}
		case rapidmodel.GenSampledFrom:
			idx := int(vals[d.VarName].Signed())
			sampleStr := ""
			if idx >= 0 && idx < len(d.ElemVars) {
				sampleStr = d.ElemVars[idx]
			}
			draws[i] = ConcreteDraw{
				Index:       d.Index,
				Label:       d.Label,
				Spec:        spec,
				SampleIndex: idx,
				SampleStr:   sampleStr,
			}
		case rapidmodel.GenSlice:
			n := int(vals[d.LenVarName].Signed())
			if n < 0 {
				n = 0
			}
			if n > len(d.ElemVars) {
				n = len(d.ElemVars)
			}
			elDraws := make([]ConcreteDraw, n)
			for j := 0; j < n; j++ {
				elDraws[j] = ConcreteDraw{
					Index: j,
					Spec:  *spec.ElemSpec,
					Value: vals[d.ElemVars[j]],
				}
			}
			draws[i] = ConcreteDraw{
				Index:     d.Index,
				Label:     d.Label,
				Spec:      spec,
				SliceVals: elDraws,
			}
		default:
			if spec.HasSymbolicBounds {
				if spec.Signed {
					spec.SMin = vals[d.MinVarName].Signed()
					spec.SMax = vals[d.MaxVarName].Signed()
				} else {
					spec.UMin = vals[d.MinVarName].Uint64
					spec.UMax = vals[d.MaxVarName].Uint64
				}
				spec.HasSymbolicBounds = false
			}
			draws[i] = ConcreteDraw{
				Index: d.Index,
				Label: d.Label,
				Spec:  spec,
				Value: vals[d.VarName],
			}
		}
		draws[i].HiddenFromLog = d.HiddenFromLog
	}

	cand := Counterexample{
		Draws:   draws,
		Reason:  reason,
		FailPos: e.target.Program.Fset.Position(pos),
	}

	// Concrete replay is mandatory.
	if e.replay == nil {
		e.addUnknown("concrete replay verifier not configured")
		return
	}

	confirmed, detail, err := e.replay(cand)
	if err != nil {
		e.addUnknown(fmt.Sprintf("concrete replay failed: %v", err))
		return
	}
	if !confirmed {
		msg := "candidate counterexample was not confirmed by concrete replay"
		if detail != "" {
			msg += ": " + detail
		}
		e.addUnknown(msg)
		return
	}

	cand.ReplayConfirm = true
	cand.ReplayDetail = detail
	e.foundFail = &cand
}

func (e *Engine) evalValue(frame *callFrame, v ssa.Value) (symVal, bool) {
	if existing, ok := frame.env[v]; ok {
		if existing.kind == valUnsupported {
			e.addUnknown(existing.reason)
			return symVal{}, false
		}
		return existing, true
	}

	switch c := v.(type) {
	case *ssa.Const:
		return e.evalConst(c)
	case *ssa.Function:
		return symVal{kind: valClosure, fn: c}, true
	default:
		e.addUnknown(fmt.Sprintf("unsupported SSA value %T (%s)", v, v.Type()))
		return symVal{}, false
	}
}

func (e *Engine) evalConst(c *ssa.Const) (symVal, bool) {
	v, ok := e.evalConstSilent(c)
	if ok {
		return v, true
	}
	if c.Value == nil {
		e.addUnknown(fmt.Sprintf("unsupported nil constant of type %s", c.Type()))
	} else {
		e.addUnknown(fmt.Sprintf("unsupported constant kind %v (%s)", c.Value.Kind(), c.Type()))
	}
	return symVal{}, false
}

func (e *Engine) evalConstSilent(c *ssa.Const) (symVal, bool) {
	if c.Value == nil {
		if _, isPtr := c.Type().Underlying().(*types.Pointer); isPtr {
			return symVal{kind: valNilPtr}, true
		}
		return symVal{}, false
	}
	switch c.Value.Kind() {
	case constant.Bool:
		return symVal{kind: valBool, expr: smt.BoolLit(constant.BoolVal(c.Value))}, true
	case constant.String:
		return symVal{kind: valStringConst, str: constant.StringVal(c.Value)}, true
	case constant.Int:
		width, signed, isInt := e.intTypeInfo(c.Type())
		if !isInt {
			return symVal{}, false
		}
		if signed {
			iv, ok := constant.Int64Val(c.Value)
			if !ok {
				return symVal{}, false
			}
			return symVal{
				kind:   valInt,
				expr:   smt.NewSignedBVLit(iv, width),
				width:  width,
				signed: true,
			}, true
		}
		uv, ok := constant.Uint64Val(c.Value)
		if !ok {
			return symVal{}, false
		}
		return symVal{
			kind:   valInt,
			expr:   smt.NewBVLit(uv, width),
			width:  width,
			signed: false,
		}, true
	default:
		return symVal{}, false
	}
}

func (e *Engine) evalConstInt(v ssa.Value) (int64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil || c.Value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(c.Value)
}

func (e *Engine) intTypeInfo(t types.Type) (width int, signed bool, ok bool) {
	basic, isBasic := t.Underlying().(*types.Basic)
	if !isBasic {
		return 0, false, false
	}
	intBits := 64
	ptrBits := 64
	if e.target.Sizes != nil {
		intBits = int(e.target.Sizes.Sizeof(types.Typ[types.Int]) * 8)
		ptrBits = int(e.target.Sizes.Sizeof(types.Typ[types.Uintptr]) * 8)
	}
	switch basic.Kind() {
	case types.Int:
		return intBits, true, true
	case types.Int8:
		return 8, true, true
	case types.Int16:
		return 16, true, true
	case types.Int32:
		return 32, true, true
	case types.Int64:
		return 64, true, true
	case types.Uint:
		return intBits, false, true
	case types.Uint8:
		return 8, false, true
	case types.Uint16:
		return 16, false, true
	case types.Uint32:
		return 32, false, true
	case types.Uint64:
		return 64, false, true
	case types.Uintptr:
		return ptrBits, false, true
	default:
		return 0, false, false
	}
}

func (e *Engine) extractRapidFailureReason(frame *callFrame, method string, args []ssa.Value) string {
	switch method {
	case "Fail", "FailNow":
		return fmt.Sprintf("t.%s()", method)
	case "Fatalf", "Errorf":
		if len(args) >= 2 {
			if v, ok := e.evalValue(frame, args[1]); ok && v.kind == valStringConst {
				return v.str
			}
		}
		return fmt.Sprintf("t.%s(...)", method)
	case "Fatal", "Error":
		if len(args) >= 2 {
			if v, ok := e.evalValue(frame, args[1]); ok {
				if msg := extractMsg(v); msg != "" {
					return msg
				}
			}
		}
		return fmt.Sprintf("t.%s(...)", method)
	default:
		return method
	}
}

func extractMsg(v symVal) string {
	switch v.kind {
	case valStringConst:
		return v.str
	case valAnyBox:
		if v.boxed != nil {
			return extractMsg(*v.boxed)
		}
	case valVarargsSlice, valVarargsArray:
		var parts []string
		for _, el := range v.varargs {
			if s := extractMsg(el); s != "" {
				parts = append(parts, s)
			}
		}
		return strings.Join(parts, " ")
	}
	return ""
}

func (e *Engine) posStr(pos token.Pos) string {
	if !pos.IsValid() || e.target.Program == nil {
		return "<unknown>"
	}
	p := e.target.Program.Fset.Position(pos)
	return fmt.Sprintf("%s:%d", p.Filename, p.Line)
}

func predIndexOf(succ, pred *ssa.BasicBlock) int {
	for i, p := range succ.Preds {
		if p == pred {
			return i
		}
	}
	return -1
}
