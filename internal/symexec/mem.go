package symexec

import (
	"fmt"
	"go/types"

	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/smt"
	"golang.org/x/tools/go/ssa"
)

var intBasicType = types.Typ[types.Int]

// cloneSymVal performs a deep copy of mutable containers inside a symVal (structs, arrays, slices, varargs).
func cloneSymVal(v symVal) symVal {
	switch v.kind {
	case valStruct:
		fields := make([]symVal, len(v.fields))
		for i, f := range v.fields {
			fields[i] = cloneSymVal(f)
		}
		v.fields = fields
	case valArray, valSlice:
		elems := make([]symVal, len(v.sliceElems))
		for i, el := range v.sliceElems {
			elems[i] = cloneSymVal(el)
		}
		v.sliceElems = elems
	case valSymString:
		bs := make([]smt.Expr, len(v.strBytes))
		copy(bs, v.strBytes)
		v.strBytes = bs
	case valVarargsArray, valVarargsSlice:
		arr := make([]symVal, len(v.varargs))
		copy(arr, v.varargs)
		v.varargs = arr
	case valPtr:
		if len(v.fieldPath) > 0 {
			fp := make([]int, len(v.fieldPath))
			copy(fp, v.fieldPath)
			v.fieldPath = fp
		}
	case valClosure:
		if len(v.bindings) > 0 {
			bs := make([]symVal, len(v.bindings))
			for i, b := range v.bindings {
				bs[i] = cloneSymVal(b)
			}
			v.bindings = bs
		}
	case valGenerator:
		if len(v.filters) > 0 {
			fs := make([]symVal, len(v.filters))
			for i, f := range v.filters {
				fs[i] = cloneSymVal(f)
			}
			v.filters = fs
		}
	}
	return v
}

// allocCell allocates a new memory cell in st initialized to val and returns a valPtr to it.
func (st *execState) allocCell(val symVal) symVal {
	st.nextAddr++
	addr := st.nextAddr
	if st.mem == nil {
		st.mem = make(map[int]symVal)
	}
	st.mem[addr] = val
	return symVal{kind: valPtr, addr: addr}
}

// readPtr reads the value at ptr (following nested struct fieldPath / array index if any).
func (st *execState) readPtr(ptr symVal) (symVal, bool) {
	root, ok := st.mem[ptr.addr]
	if !ok {
		return symVal{}, false
	}
	cur := root
	for _, idx := range ptr.fieldPath {
		switch cur.kind {
		case valStruct:
			if idx < 0 || idx >= len(cur.fields) {
				return symVal{}, false
			}
			cur = cur.fields[idx]
		case valArray, valSlice:
			if idx < 0 || idx >= len(cur.sliceElems) {
				return symVal{}, false
			}
			cur = cur.sliceElems[idx]
		default:
			return symVal{}, false
		}
	}
	return cur, true
}

// writePtr writes val to ptr (updating nested struct fieldPath / array index if any).
func (st *execState) writePtr(ptr symVal, val symVal) bool {
	if len(ptr.fieldPath) == 0 {
		st.mem[ptr.addr] = val
		return true
	}
	root, ok := st.mem[ptr.addr]
	if !ok {
		return false
	}
	updated, ok := setNestedElement(root, ptr.fieldPath, val)
	if !ok {
		return false
	}
	st.mem[ptr.addr] = updated
	return true
}

func setNestedElement(cur symVal, path []int, val symVal) (symVal, bool) {
	idx := path[0]
	switch cur.kind {
	case valStruct:
		if idx < 0 || idx >= len(cur.fields) {
			return symVal{}, false
		}
		fields := make([]symVal, len(cur.fields))
		copy(fields, cur.fields)
		if len(path) == 1 {
			fields[idx] = val
		} else {
			sub, ok := setNestedElement(fields[idx], path[1:], val)
			if !ok {
				return symVal{}, false
			}
			fields[idx] = sub
		}
		cur.fields = fields
		return cur, true
	case valArray, valSlice:
		if idx < 0 || idx >= len(cur.sliceElems) {
			return symVal{}, false
		}
		elems := make([]symVal, len(cur.sliceElems))
		copy(elems, cur.sliceElems)
		if len(path) == 1 {
			elems[idx] = val
		} else {
			sub, ok := setNestedElement(elems[idx], path[1:], val)
			if !ok {
				return symVal{}, false
			}
			elems[idx] = sub
		}
		cur.sliceElems = elems
		return cur, true
	default:
		return symVal{}, false
	}
}

// zeroValue constructs the exact Go zero value for supported types (bool, ints, structs, pointers).
// For unsupported field types inside a struct, it creates a valUnsupported sentinel so reading
// that field reports UNKNOWN while unrelated supported fields remain usable.
func (e *Engine) zeroValue(t types.Type, allowUnsupportedField bool) (symVal, bool) {
	u := t.Underlying()
	if basic, ok := u.(*types.Basic); ok {
		if basic.Kind() == types.Bool {
			return symVal{kind: valBool, expr: smt.BoolLit(false)}, true
		}
		if basic.Kind() == types.String {
			return symVal{kind: valStringConst, str: ""}, true
		}
		if w, signed, isInt := e.intTypeInfo(t); isInt {
			return symVal{
				kind:   valInt,
				expr:   smt.NewBVLit(0, w),
				width:  w,
				signed: signed,
			}, true
		}
	}
	if _, ok := u.(*types.Pointer); ok {
		return symVal{kind: valNilPtr}, true
	}
	if sl, ok := u.(*types.Slice); ok {
		return symVal{
			kind:       valSlice,
			sliceLen:   smt.NewSignedBVLit(0, e.intBits()),
			sliceElems: nil,
			elemType:   sl.Elem(),
		}, true
	}
	if arr, ok := u.(*types.Array); ok && arr.Len() <= 64 {
		elems := make([]symVal, arr.Len())
		for i := range elems {
			ev, ok := e.zeroValue(arr.Elem(), allowUnsupportedField)
			if !ok {
				return symVal{}, false
			}
			elems[i] = ev
		}
		return symVal{
			kind:       valArray,
			sliceLen:   smt.NewSignedBVLit(arr.Len(), e.intBits()),
			sliceElems: elems,
			elemType:   arr.Elem(),
		}, true
	}
	if st, ok := u.(*types.Struct); ok {
		fields := make([]symVal, st.NumFields())
		for i := 0; i < st.NumFields(); i++ {
			ft := st.Field(i).Type()
			fv, ok := e.zeroValue(ft, true)
			if !ok {
				if !allowUnsupportedField {
					return symVal{}, false
				}
				fv = symVal{
					kind:   valUnsupported,
					reason: fmt.Sprintf("unsupported struct field %s (%s)", st.Field(i).Name(), ft),
				}
			}
			fields[i] = fv
		}
		return symVal{kind: valStruct, structType: st, fields: fields}, true
	}
	if allowUnsupportedField {
		return symVal{
			kind:   valUnsupported,
			reason: fmt.Sprintf("unsupported type %s", t),
		}, true
	}
	return symVal{}, false
}

// bindOuterFreeVars resolves captured closure variables from target.OuterFunc into rootFrame.
func (e *Engine) bindOuterFreeVars(st *execState, rootFrame *callFrame) {
	if len(e.target.FreeVars) == 0 {
		return
	}
	propFn := e.target.PropFunc
	if len(propFn.FreeVars) != len(e.target.FreeVars) {
		e.addUnknown("closure free-variable count mismatch")
		return
	}

	// Collect any FreeVars written to inside PropFunc (cross-iteration mutable state is unsound to freeze).
	mutatedFV := findMutatedFreeVars(propFn)

	for i, fvParam := range propFn.FreeVars {
		outerVal := e.target.FreeVars[i]
		if mutatedFV[fvParam] {
			rootFrame.env[fvParam] = symVal{
				kind:   valUnsupported,
				reason: fmt.Sprintf("captured outer variable %s is mutated inside rapid.Check callback", fvParam.Name()),
			}
			continue
		}
		resolved, ok := e.resolveOuterValue(st, outerVal, 0)
		if !ok {
			rootFrame.env[fvParam] = symVal{
				kind:   valUnsupported,
				reason: fmt.Sprintf("unsupported captured outer variable %s (%s)", fvParam.Name(), outerVal.Type()),
			}
			continue
		}
		rootFrame.env[fvParam] = resolved
	}
}

func findMutatedFreeVars(fn *ssa.Function) map[*ssa.FreeVar]bool {
	mutated := make(map[*ssa.FreeVar]bool)
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			store, ok := ins.(*ssa.Store)
			if !ok {
				continue
			}
			if fv := rootFreeVar(store.Addr); fv != nil {
				mutated[fv] = true
			}
		}
	}
	return mutated
}

func rootFreeVar(v ssa.Value) *ssa.FreeVar {
	for v != nil {
		switch x := v.(type) {
		case *ssa.FreeVar:
			return x
		case *ssa.FieldAddr:
			v = x.X
		case *ssa.IndexAddr:
			v = x.X
		default:
			return nil
		}
	}
	return nil
}

// resolveOuterValue statically resolves a read-only SSA value from the enclosing Test* function.
func (e *Engine) resolveOuterValue(st *execState, v ssa.Value, depth int) (symVal, bool) {
	if depth > 16 || v == nil {
		return symVal{}, false
	}
	switch x := v.(type) {
	case *ssa.Const:
		return e.evalConstSilent(x)
	case *ssa.Function:
		return symVal{kind: valClosure, fn: x}, true
	case *ssa.MakeClosure:
		fn, ok := x.Fn.(*ssa.Function)
		if !ok {
			return symVal{}, false
		}
		bindings := make([]symVal, len(x.Bindings))
		for i, b := range x.Bindings {
			bv, ok := e.resolveOuterValue(st, b, depth+1)
			if !ok {
				return symVal{}, false
			}
			bindings[i] = bv
		}
		return symVal{kind: valClosure, fn: fn, bindings: bindings}, true
	case *ssa.Alloc:
		// Resolve local alloc in outer Test* if it has zero or one simple store (not in a loop).
		ptrType, ok := x.Type().Underlying().(*types.Pointer)
		if !ok {
			return symVal{}, false
		}
		initVal, ok := e.zeroValue(ptrType.Elem(), false)
		if !ok {
			return symVal{}, false
		}
		refs := x.Referrers()
		if refs == nil {
			return st.allocCell(initVal), true
		}
		var stores []*ssa.Store
		for _, r := range *refs {
			switch ri := r.(type) {
			case *ssa.Store:
				if ri.Addr == x {
					stores = append(stores, ri)
				}
			case *ssa.FieldAddr, *ssa.IndexAddr:
				// Field/element mutation in outer func; only safe if we don't miss writes.
				return symVal{}, false
			}
		}
		if len(stores) > 1 {
			return symVal{}, false
		}
		if len(stores) == 1 {
			sv, ok := e.resolveOuterValue(st, stores[0].Val, depth+1)
			if !ok {
				return symVal{}, false
			}
			initVal = sv
		}
		return st.allocCell(initVal), true
	case *ssa.Call:
		// Support captured rapid.* generator constructors (e.g. g := rapid.IntRange(1, 10)).
		callee := x.Call.StaticCallee()
		if callee == nil || !rapidmodel.IsRapidPkg(callee) {
			return symVal{}, false
		}
		info, ok := rapidmodel.LookupConstructor(callee.Name(), e.target.Sizes)
		if !ok {
			return symVal{}, false
		}
		var minExpr, maxExpr smt.Expr
		switch info.Mode {
		case rapidmodel.BoundNone:
		case rapidmodel.BoundMin:
			if len(x.Call.Args) != 1 {
				return symVal{}, false
			}
			v0, ok := e.resolveOuterValue(st, x.Call.Args[0], depth+1)
			if !ok || v0.kind != valInt {
				return symVal{}, false
			}
			minExpr = v0.expr
		case rapidmodel.BoundMax:
			if len(x.Call.Args) != 1 {
				return symVal{}, false
			}
			v0, ok := e.resolveOuterValue(st, x.Call.Args[0], depth+1)
			if !ok || v0.kind != valInt {
				return symVal{}, false
			}
			maxExpr = v0.expr
		case rapidmodel.BoundRange:
			if len(x.Call.Args) != 2 {
				return symVal{}, false
			}
			v0, ok0 := e.resolveOuterValue(st, x.Call.Args[0], depth+1)
			v1, ok1 := e.resolveOuterValue(st, x.Call.Args[1], depth+1)
			if !ok0 || !ok1 || v0.kind != valInt || v1.kind != valInt {
				return symVal{}, false
			}
			minExpr, maxExpr = v0.expr, v1.expr
		}
		spec, err := rapidmodel.BuildSymbolicGenSpec(info, minExpr, maxExpr)
		if err != nil {
			return symVal{}, false
		}
		return symVal{kind: valGenerator, gen: spec}, true
	}
	return symVal{}, false
}
