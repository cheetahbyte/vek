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
	valGenerator
	valRapidT
	valTuple
	valVarargsArray
	valVarargsElemPtr
	valVarargsSlice
	valAnyBox
)

type symVal struct {
	kind    valKind
	expr    smt.Expr
	width   int
	signed  bool
	str     string
	gen     rapidmodel.GenSpec
	tuple   []symVal
	varargs []symVal
	elemIdx int
	boxed   *symVal
}

type callFrame struct {
	fn          *ssa.Function
	env         map[ssa.Value]symVal
	blockVisits map[*ssa.BasicBlock]int

	// Return continuation into the caller frame (nil for root frame).
	resumeBlock *ssa.BasicBlock
	resumeIdx   int
	callInstr   *ssa.Call
}

func (f *callFrame) clone() *callFrame {
	envCopy := make(map[ssa.Value]symVal, len(f.env))
	for k, v := range f.env {
		if v.kind == valVarargsArray {
			arr := make([]symVal, len(v.varargs))
			copy(arr, v.varargs)
			v.varargs = arr
		}
		envCopy[k] = v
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
	}
}

type execState struct {
	frames []*callFrame
	draws  []rapidmodel.DrawEvent
	steps  int
}

func (s *execState) clone() *execState {
	frames := make([]*callFrame, len(s.frames))
	for i, f := range s.frames {
		frames[i] = f.clone()
	}
	draws := make([]rapidmodel.DrawEvent, len(s.draws))
	copy(draws, s.draws)
	return &execState{
		frames: frames,
		draws:  draws,
		steps:  s.steps,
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
	if len(target.FreeVars) > 0 {
		res.Outcome = OutcomeUnknown
		res.Details = []string{"rapid.Check callback captures outer variables (closures with free variables are unsupported in v0.1)"}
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
			if e.execCall(st, block, instrIdx, ins) {
				// Callee took over execution (and will resume at instrIdx+1 on return).
				return
			}
			// If execCall returned false, either it completed inline (rapid call) or errored.
			if e.foundFail != nil {
				return
			}
			if _, ok := frame.env[ins]; !ok && !isVoidCall(ins) {
				// Error or skip terminated this path.
				return
			}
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

		// Lightweight handling ONLY for varargs arrays created for t.Fatal("...") / t.Error("...") diagnostics.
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
			e.addUnknown(fmt.Sprintf("unsupported allocation (%s) at %s", ins.Type(), e.posStr(ins.Pos())))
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
			e.addUnknown(fmt.Sprintf("unsupported indexing at %s", e.posStr(ins.Pos())))
			return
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
			e.addUnknown(fmt.Sprintf("unsupported slice operation at %s", e.posStr(ins.Pos())))
			return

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
				return
			}

			// Pop callee frame and resume caller after the call instruction.
			resumeBlock := frame.resumeBlock
			resumeIdx := frame.resumeIdx
			callInstr := frame.callInstr

			st.frames = st.frames[:len(st.frames)-1]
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

func isVoidCall(ins *ssa.Call) bool {
	sig := ins.Call.Signature()
	return sig != nil && sig.Results().Len() == 0
}

// execCall executes a call instruction.
// It returns true if control transferred into a callee (which will resume caller on return),
// or false if handled inline (rapid calls) or terminated due to failure/skip/unknown.
func (e *Engine) execCall(st *execState, block *ssa.BasicBlock, instrIdx int, ins *ssa.Call) bool {
	frame := st.top()
	if ins.Call.IsInvoke() {
		e.addUnknown(fmt.Sprintf("unsupported interface method call %s at %s", ins.Call.Method.Name(), e.posStr(ins.Pos())))
		return true // stop current loop
	}

	callee := ins.Call.StaticCallee()
	if callee == nil {
		e.addUnknown(fmt.Sprintf("unsupported dynamic function call at %s", e.posStr(ins.Pos())))
		return true
	}

	// 1. Handle pgregory.net/rapid calls inline.
	if rapidmodel.IsRapidPkg(callee) {
		ok := e.execRapidCall(st, ins, callee)
		return !ok // if !ok, terminate current path
	}

	// 2. Direct call to a pure helper function whose SSA body is available.
	if callee.Blocks == nil {
		e.addUnknown(fmt.Sprintf("unsupported external function call %s at %s", callee.String(), e.posStr(ins.Pos())))
		return true
	}
	if len(st.frames) >= e.cfg.MaxCallDepth {
		e.addBounded(fmt.Sprintf("call depth bound exceeded (%d) calling %s", e.cfg.MaxCallDepth, callee.Name()))
		return true
	}

	args := make([]symVal, len(ins.Call.Args))
	for i, arg := range ins.Call.Args {
		v, ok := e.evalValue(frame, arg)
		if !ok {
			return true
		}
		args[i] = v
	}

	calleeFrame := &callFrame{
		fn:          callee,
		env:         make(map[ssa.Value]symVal, len(callee.Params)),
		blockVisits: make(map[*ssa.BasicBlock]int),
		resumeBlock: block,
		resumeIdx:   instrIdx + 1,
		callInstr:   ins,
	}
	for i, param := range callee.Params {
		calleeFrame.env[param] = args[i]
	}

	st.frames = append(st.frames, calleeFrame)
	e.enterBlock(st, callee.Blocks[0], -1)
	return true
}

// execRapidCall handles pgregory.net/rapid calls inline.
// Returns true to continue executing the current block, false to terminate this path.
func (e *Engine) execRapidCall(st *execState, ins *ssa.Call, callee *ssa.Function) bool {
	frame := st.top()

	// 1. (*Generator[V]).Draw(t, label)
	if rapidmodel.IsGeneratorDraw(callee) {
		if len(ins.Call.Args) != 3 {
			e.addUnknown(fmt.Sprintf("unexpected rapid.Draw arity at %s", e.posStr(ins.Pos())))
			return false
		}
		genVal, ok := e.evalValue(frame, ins.Call.Args[0])
		if !ok {
			return false
		}
		if genVal.kind != valGenerator {
			e.addUnknown(fmt.Sprintf("unsupported generator passed to Draw at %s", e.posStr(ins.Pos())))
			return false
		}
		labelVal, ok := e.evalValue(frame, ins.Call.Args[2])
		if !ok {
			return false
		}
		label := ""
		if labelVal.kind == valStringConst {
			label = labelVal.str
		}
		if label == "" {
			label = fmt.Sprintf("#%d", len(st.draws))
		}

		e.nextVarID++
		varName := fmt.Sprintf("draw_%d", e.nextVarID)
		spec := genVal.gen

		var smtVar smt.Var
		if spec.Kind == rapidmodel.GenBool {
			smtVar = smt.Var{Name: varName, Sort_: smt.BoolSort}
		} else {
			smtVar = smt.Var{Name: varName, Sort_: smt.BVSort(spec.BitWidth)}
		}

		if err := e.solver.DeclareConst(smtVar); err != nil {
			e.addUnknown(fmt.Sprintf("solver declare-const failed: %v", err))
			return false
		}

		// Assert exact generator domain constraints.
		switch spec.Kind {
		case rapidmodel.GenSignedInt:
			lo := smt.NewSignedBVLit(spec.SMin, spec.BitWidth)
			hi := smt.NewSignedBVLit(spec.SMax, spec.BitWidth)
			if err := e.solver.Assert(smt.And(smt.BVSGe(smtVar, lo), smt.BVSLe(smtVar, hi))); err != nil {
				e.addUnknown(fmt.Sprintf("solver assert domain failed: %v", err))
				return false
			}
			frame.env[ins] = symVal{kind: valInt, expr: smtVar, width: spec.BitWidth, signed: true}
		case rapidmodel.GenUnsignedInt:
			lo := smt.NewBVLit(spec.UMin, spec.BitWidth)
			hi := smt.NewBVLit(spec.UMax, spec.BitWidth)
			if err := e.solver.Assert(smt.And(smt.BVUGe(smtVar, lo), smt.BVULe(smtVar, hi))); err != nil {
				e.addUnknown(fmt.Sprintf("solver assert domain failed: %v", err))
				return false
			}
			frame.env[ins] = symVal{kind: valInt, expr: smtVar, width: spec.BitWidth, signed: false}
		case rapidmodel.GenBool:
			frame.env[ins] = symVal{kind: valBool, expr: smtVar}
		}

		st.draws = append(st.draws, rapidmodel.DrawEvent{
			Index:   len(st.draws),
			Label:   label,
			VarName: varName,
			Spec:    spec,
		})
		return true
	}

	// 2. (*rapid.T) methods
	if method, ok := rapidmodel.IsRapidTMethod(callee); ok {
		switch method {
		case "Fatal", "Fatalf", "Error", "Errorf", "Fail", "FailNow":
			reason := e.extractRapidFailureReason(frame, method, ins.Call.Args)
			e.reportFailure(st, reason, ins.Pos())
			return false
		case "Skip", "Skipf", "SkipNow":
			// Valid assumption rejection — discard path without failing.
			e.pathsExplored++
			return false
		case "Log", "Logf", "Helper":
			return true
		default:
			e.addUnknown(fmt.Sprintf("unsupported (*rapid.T).%s call at %s", method, e.posStr(ins.Pos())))
			return false
		}
	}

	// 3. Supported rapid.* generator constructors
	info, ok := rapidmodel.LookupConstructor(callee.Name(), e.target.Sizes)
	if !ok {
		e.addUnknown(fmt.Sprintf("unsupported rapid call rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
		return false
	}

	var arg0, arg1 uint64
	switch info.Mode {
	case rapidmodel.BoundNone:
		// no args
	case rapidmodel.BoundMin, rapidmodel.BoundMax:
		if len(ins.Call.Args) != 1 {
			e.addUnknown(fmt.Sprintf("unexpected argument count for rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return false
		}
		v, ok := e.evalConstBits(frame, ins.Call.Args[0])
		if !ok {
			e.addUnknown(fmt.Sprintf("non-constant bound in rapid.%s at %s (dynamic bounds unsupported in v0.1)", callee.Name(), e.posStr(ins.Pos())))
			return false
		}
		arg0 = v
	case rapidmodel.BoundRange:
		if len(ins.Call.Args) != 2 {
			e.addUnknown(fmt.Sprintf("unexpected argument count for rapid.%s at %s", callee.Name(), e.posStr(ins.Pos())))
			return false
		}
		v0, ok0 := e.evalConstBits(frame, ins.Call.Args[0])
		v1, ok1 := e.evalConstBits(frame, ins.Call.Args[1])
		if !ok0 || !ok1 {
			e.addUnknown(fmt.Sprintf("non-constant bounds in rapid.%s at %s (dynamic bounds unsupported in v0.1)", callee.Name(), e.posStr(ins.Pos())))
			return false
		}
		arg0, arg1 = v0, v1
	}

	spec, err := rapidmodel.BuildGenSpec(info, arg0, arg1)
	if err != nil {
		// Invalid range causes rapid to panic at runtime.
		e.reportFailure(st, err.Error(), ins.Pos())
		return false
	}
	frame.env[ins] = symVal{kind: valGenerator, gen: spec}
	return true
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

	// Fast path for constant boolean conditions.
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

	// Check path budget before exploring branches.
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

	vars := make([]smt.Var, len(st.draws))
	for i, d := range st.draws {
		if d.Spec.Kind == rapidmodel.GenBool {
			vars[i] = smt.Var{Name: d.VarName, Sort_: smt.BoolSort}
		} else {
			vars[i] = smt.Var{Name: d.VarName, Sort_: smt.BVSort(d.Spec.BitWidth)}
		}
	}

	vals, err := e.solver.GetValues(e.ctx, vars)
	if err != nil {
		e.addUnknown(fmt.Sprintf("solver get-value failed: %v", err))
		return
	}

	draws := make([]ConcreteDraw, len(st.draws))
	for i, d := range st.draws {
		draws[i] = ConcreteDraw{
			Index: d.Index,
			Label: d.Label,
			Spec:  d.Spec,
			Value: vals[d.VarName],
		}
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
		return existing, true
	}

	switch c := v.(type) {
	case *ssa.Const:
		return e.evalConst(c)
	default:
		e.addUnknown(fmt.Sprintf("unsupported SSA value %T (%s)", v, v.Type()))
		return symVal{}, false
	}
}

func (e *Engine) evalConst(c *ssa.Const) (symVal, bool) {
	if c.Value == nil {
		e.addUnknown(fmt.Sprintf("unsupported nil constant of type %s", c.Type()))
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
			e.addUnknown(fmt.Sprintf("unsupported integer constant type %s", c.Type()))
			return symVal{}, false
		}
		if signed {
			iv, ok := constant.Int64Val(c.Value)
			if !ok {
				e.addUnknown(fmt.Sprintf("signed integer constant out of int64 range: %s", c.Value))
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
			e.addUnknown(fmt.Sprintf("unsigned integer constant out of uint64 range: %s", c.Value))
			return symVal{}, false
		}
		return symVal{
			kind:   valInt,
			expr:   smt.NewBVLit(uv, width),
			width:  width,
			signed: false,
		}, true
	default:
		e.addUnknown(fmt.Sprintf("unsupported constant kind %v (%s)", c.Value.Kind(), c.Type()))
		return symVal{}, false
	}
}

func (e *Engine) evalConstBits(frame *callFrame, v ssa.Value) (uint64, bool) {
	val, ok := e.evalValue(frame, v)
	if !ok || val.kind != valInt {
		return 0, false
	}
	lit, ok := val.expr.(smt.BVLit)
	if !ok {
		return 0, false
	}
	return lit.Value, true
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
	// args[0] is receiver (*rapid.T).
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

// Unused import guard: constant is used in evalConst/evalConstInt.
var _ = constant.Int
