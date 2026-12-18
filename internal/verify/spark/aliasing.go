package spark

import (
	"fmt"
	"reflect"
	"strconv"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/smt"
)

// Entities are references: two variables, or a variable and an element of a
// list, can be one object. What is known about a variable is therefore only
// kept across a write made some other way while the variable is the one way
// to reach its entity (it is not in symEnv.shared).

// holds reports whether goal is known to be true in env.
func (v *verifier) holds(env *symEnv, goal smt.BoolExpr) bool {
	if bc, ok := goal.(smt.BoolConst); ok {
		return bc.Val
	}
	return smt.CheckSat(smt.And(smt.Int64Pins(), env.pathCond(), smt.Not(goal))).Status == smt.StatusUnsat
}

// forgetEntity keeps of the entity variable name only what its type says:
// the ranges of its fields. Its invariants are kept too when they are known
// to hold now and the entity is flat, and so are those of the flat entities
// in its fields: every write that could have reached one has proved them
// again (proveSharedEntity, a callee's exit).
func (v *verifier) forgetEntity(env *symEnv, name string) {
	et := env.entTypes[name]
	if et == nil {
		// Not an entity the kernel has bound: a list, or a value whose
		// type is not known.
		for _, k := range sortedKeys(env.intTerms) {
			if strings.HasPrefix(k, name+".") {
				t := smt.Var(env.freshVar(k))
				env.intTerms[k] = t
				env.assume(smt.FitsInt64(t))
			}
		}
		for _, k := range sortedKeys(env.boolTerms) {
			// The keys of the map a variable holds stay in it, whatever
			// is written through another name (forgetMapLens).
			if strings.HasPrefix(k, name+".") && !strings.HasPrefix(k, name+inMark) {
				env.boolTerms[k] = smt.BoolVar{Name: env.freshVar(k)}
			}
		}
		return
	}
	valid := v.isFlatEntity(et)
	for _, inv := range et.Invariants {
		valid = valid && v.holds(env, v.evalBoolWithPrefix(inv, env, name+"."))
	}
	var parts []flatPart
	if !valid {
		parts = v.validFlatParts(env, et, name, map[*sema.EntityType]bool{})
	}
	saved := v.noInvariants
	v.noInvariants = !valid
	v.bindFresh(env, name, et)
	v.noInvariants = saved
	for _, part := range parts {
		for _, inv := range part.et.Invariants {
			env.assume(v.evalBoolWithPrefix(inv, env, part.path+"."))
		}
	}
}

// flatPart is a flat entity in a field, at any depth, of an entity variable.
type flatPart struct {
	path string
	et   *sema.EntityType
}

// validFlatParts lists the flat entities inside the entity at path whose
// invariants are known to hold now. They still hold after a write made some
// other way, for the same reason as those of a flat variable.
func (v *verifier) validFlatParts(env *symEnv, et *sema.EntityType, path string, seen map[*sema.EntityType]bool) []flatPart {
	if seen[et] {
		return nil
	}
	seen[et] = true
	defer delete(seen, et)
	var out []flatPart
	for _, f := range et.Fields {
		ft, ok := f.Type.(*sema.EntityType)
		if !ok {
			continue
		}
		sub := path + "." + f.Name
		if !v.isFlatEntity(ft) {
			out = append(out, v.validFlatParts(env, ft, sub, seen)...)
			continue
		}
		valid := len(ft.Invariants) > 0
		for _, inv := range ft.Invariants {
			valid = valid && v.holds(env, v.evalBoolWithPrefix(inv, env, sub+"."))
		}
		if valid {
			out = append(out, flatPart{sub, ft})
		}
	}
	return out
}

// forgetAliases is called when the entity obj evaluates to has been written,
// or handed to a callee as mut. A shared variable other than the one written
// through may be that entity, or one inside it.
func (v *verifier) forgetAliases(obj ast.Expr, env *symEnv) {
	written := ""
	if id, ok := obj.(*ast.Ident); ok {
		// Written through a variable that is the one way to reach its
		// entity, which holds nothing another variable could be.
		if !env.shared[id.Name] && v.isFlatEntity(v.info.ExprTypes[id]) {
			return
		}
		written = id.Name
	} else if root := mutRoot(obj); root != nil {
		// box.inner, rows[i]: the object may be one a shared variable names.
		written = root.Name
	}
	for _, name := range sortedKeys(env.shared) {
		if name != written {
			v.forgetEntity(env, name)
		}
	}
}

// isFlatEntity reports whether t is an entity whose fields are all numbers,
// booleans and strings, and that has no relation to another entity: nothing
// reachable from it can be shared on its own.
func (v *verifier) isFlatEntity(t sema.Type) bool {
	et, ok := t.(*sema.EntityType)
	if !ok || len(et.Relations) > 0 {
		return false
	}
	for _, f := range et.Fields {
		if !isScalar(f.Type) {
			return false
		}
	}
	return true
}

// forgetWrittenAliases applies forgetAliases for every entity that the code
// under node may write: a field assignment or a mut argument.
func (v *verifier) forgetWrittenAliases(node any, env *symEnv) {
	visitNodes(reflect.ValueOf(node), func(n any) {
		switch x := n.(type) {
		case *ast.FieldAssignStmt:
			v.forgetAliases(x.Object, env)
		case *ast.CompoundAssignStmt:
			if fe, ok := x.Target.(*ast.FieldExpr); ok {
				v.forgetAliases(fe.Object, env)
			}
		}
	})
	visitExprs(reflect.ValueOf(node), func(e ast.Expr) bool {
		args, _ := callArgs(e)
		for _, a := range args {
			if a.Mut {
				v.forgetAliases(a.Value, env)
			}
		}
		return true
	})
}

// isScalar reports whether a value of type t is a number, a boolean or a
// string: something that cannot be written in place.
func isScalar(t sema.Type) bool {
	switch t.(type) {
	case *sema.IntType, sema.BoolType, sema.StrType:
		return true
	}
	return false
}

// How much of a variable may be what a parameter that is not mut was given.
const (
	roNone = iota
	// roBelow: a `with` copy. Its own fields are new, the entities it holds
	// are the original's.
	roBelow
	// roAll: the value itself, or part of it.
	roAll
)

// readonlyNames lists the variables of a function that may hold (part of)
// what a parameter that is not mut was given: the parameter itself, and
// what is taken out of it by an assignment, a loop or a match.
func (v *verifier) readonlyNames(params []sema.FuncParamInfo, body any) map[string]int {
	ro := map[string]int{}
	for _, p := range params {
		if !p.Mut && !p.Own && !isScalar(p.Type) {
			ro[p.Name] = roAll
		}
	}
	var derived func(e ast.Expr) int
	anyDerived := func(es ...ast.Expr) int {
		for _, e := range es {
			if derived(e) != roNone {
				return roAll
			}
		}
		return roNone
	}
	derived = func(e ast.Expr) int {
		if e == nil || isScalar(v.info.ExprTypes[e]) {
			return roNone
		}
		if root := mutRoot(e); root != nil {
			level := ro[root.Name]
			if _, bare := e.(*ast.Ident); level == roBelow && !bare {
				// Something inside the copy.
				return roAll
			}
			return level
		}
		switch x := e.(type) {
		case *ast.TryExpr:
			return derived(x.Inner)
		case *ast.WithExpr:
			// The copy shares the entities inside the original, if any.
			if v.isFlatEntity(v.info.ExprTypes[x.Base]) || derived(x.Base) == roNone {
				return roNone
			}
			return roBelow
		case *ast.PipeExpr:
			if c, ok := x.Right.(*ast.CallExpr); ok {
				// map allocates a fresh list. Scalar results cannot alias the input.
				_, direct := c.Callee.(*ast.Ident)
				if v.stageName(c) == "map" && (!direct || v.info.Funcs["map"] == nil) {
					if lt, ok := v.info.ExprTypes[x].(*sema.ListType); ok && isScalar(lt.Elem) {
						return roNone
					}
				}
				if fe, ok := c.Callee.(*ast.FieldExpr); ok && fe.Field == "append" {
					if lt, ok := v.info.ExprTypes[fe.Object].(*sema.ListType); ok {
						if isScalar(lt.Elem) {
							return roNone
						}
						if derived(fe.Object) != roNone || derived(x.Left) != roNone {
							return roBelow
						}
						return roNone
					}
				}
			}
			return anyDerived(x.Left, x.Right)
		case *ast.MatchExpr:
			level := roNone
			for _, arm := range x.Arms {
				level = max(level, derived(arm.Value))
			}
			return level
		case *ast.ListLit:
			return anyDerived(x.Elems...)
		case *ast.MapLit:
			for _, en := range x.Entries {
				if derived(en.Value) != roNone {
					return roAll
				}
			}
		default:
			// A call may hand back what it was given (or part of its receiver).
			if c, ok := e.(*ast.CallExpr); ok {
				if fe, ok := c.Callee.(*ast.FieldExpr); ok {
					if fe.Field == "append" {
						if lt, ok := v.info.ExprTypes[fe.Object].(*sema.ListType); ok {
							if isScalar(lt.Elem) {
								return roNone
							}
							if derived(fe.Object) != roNone {
								return roBelow
							}
							for _, a := range c.Args {
								if derived(a.Value) != roNone {
									return roBelow
								}
							}
							return roNone
						}
					}
					if derived(fe.Object) != roNone {
						return roAll
					}
				}
			}
			args, _ := callArgs(e)
			for _, a := range args {
				if derived(a.Value) != roNone {
					return roAll
				}
			}
		}
		return roNone
	}
	for changed := true; changed; {
		changed = false
		add := func(name string, level int) {
			if ro[name] < level {
				ro[name] = level
				changed = true
			}
		}
		bindPatterns := func(subject ast.Expr, pats ...ast.Pattern) {
			if derived(subject) == roNone {
				return
			}
			for _, pat := range pats {
				visitNodes(reflect.ValueOf(pat), func(n any) {
					if vp, ok := n.(*ast.VarPat); ok {
						add(vp.Name, roAll)
					}
				})
			}
		}
		visitNodes(reflect.ValueOf(body), func(n any) {
			switch x := n.(type) {
			case *ast.LetAssignStmt:
				add(x.Name, derived(x.Value))
			case *ast.ForStmt:
				if derived(x.Iterable) != roNone {
					add(x.Var, roAll)
				}
			case *ast.MatchStmt:
				for _, arm := range x.Arms {
					bindPatterns(x.Subject, arm.Pattern)
				}
			case *ast.MatchExpr:
				for _, arm := range x.Arms {
					bindPatterns(x.Subject, arm.Pattern)
				}
			}
		})
	}
	return ro
}

// checkReadonlyWrites rejects a write made through a variable that may hold
// what a parameter that is not mut was given. The caller keeps what it
// knows about such an argument across the call.
func (v *verifier) checkReadonlyWrites(params []sema.FuncParamInfo, body any, scope string) {
	ro := v.readonlyNames(params, body)
	// reject is given the object that is written; whole says that anything
	// reachable from it may be (it is passed as mut).
	reject := func(obj ast.Expr, whole bool, span ast.Span) {
		root := mutRoot(obj)
		if root == nil || ro[root.Name] == roNone {
			return
		}
		if _, bare := obj.(*ast.Ident); ro[root.Name] == roBelow && bare && !whole {
			// A field of the copy itself.
			return
		}
		v.record(fmt.Sprintf("%s.readonly_%s", scope, root.Name), scope, span, "a value received without mut is not written", VCFailed,
			fmt.Sprintf("%s may hold a value this function received through a parameter that is not `mut`, so it cannot be written here", root.Name), nil)
	}
	visitNodes(reflect.ValueOf(body), func(n any) {
		switch x := n.(type) {
		case *ast.FieldAssignStmt:
			reject(x.Object, false, x.Span)
		case *ast.IndexAssignStmt:
			reject(x.List, false, x.Span)
		case *ast.CompoundAssignStmt:
			switch t := x.Target.(type) {
			case *ast.FieldExpr:
				reject(t.Object, false, x.Span)
			case *ast.IndexExpr:
				reject(t.List, false, x.Span)
			}
		}
	})
	visitExprs(reflect.ValueOf(body), func(e ast.Expr) bool {
		args, _ := callArgs(e)
		for _, a := range args {
			if a.Mut {
				reject(a.Value, true, e.GetSpan())
			}
		}
		if target := v.mutatedTarget(e); target != nil {
			reject(target, false, e.GetSpan())
		}
		return true
	})
}

// checkMutAliases rejects a call that passes as mut something another of
// its arguments may reach too. The callee is verified with its parameters
// taken for separate values, which the caller therefore has to guarantee:
// of a mut argument and any other argument that can hold an entity, one at
// least is rooted in a variable that is not shared.
func (v *verifier) checkMutAliases(groups [][]ast.Expr, env *symEnv, scope string) {
	unshared := func(e ast.Expr) bool {
		r := mutRoot(e)
		return r != nil && !env.shared[r.Name]
	}
	visitExprs(reflect.ValueOf(groups), func(e ast.Expr) bool {
		if _, ok := e.(*ast.LambdaExpr); ok {
			// Its parameters are not this function's variables.
			return false
		}
		var args []ast.CallArg
		name := "call"
		switch x := e.(type) {
		case *ast.PipeExpr:
			if c := v.pipedCall(x); c != nil {
				args = c.Args
				if id, ok := c.Callee.(*ast.Ident); ok {
					name = id.Name
				}
			}
		case *ast.CallExpr:
			args = x.Args
			if id, ok := x.Callee.(*ast.Ident); ok {
				name = id.Name
			}
		case *ast.RunWorkflowExpr:
			args, name = x.Args, x.Name
		}
		for i, m := range args {
			if !m.Mut || !mayHoldEntity(v.info.ExprTypes[m.Value]) || unshared(m.Value) {
				continue
			}
			for j, o := range args {
				if i == j || !mayHoldEntity(v.info.ExprTypes[o.Value]) || v.isFreshValue(o.Value) || unshared(o.Value) {
					continue
				}
				if !typesMayAlias(v.info.ExprTypes[m.Value], v.info.ExprTypes[o.Value]) {
					continue
				}
				v.record(fmt.Sprintf("%s.call_%s_mut_alias", scope, name), scope, e.GetSpan(), "a mut argument is not reachable from another argument", VCFailed,
					fmt.Sprintf("in the call of %s, the mut argument %d and argument %d may be, or hold, the same entity", name, i+1, j+1), nil)
				return true
			}
		}
		return true
	})
}

// A list, a string and a byte view never change their length. A map does,
// when a key is inserted, and so may a value whose type is not known.
func hasFixedLen(t sema.Type) bool {
	switch t.(type) {
	case *sema.ListType, sema.StrType, *sema.HandleType:
		return true
	}
	return false
}

// forgetMapLens is called when a key may have been inserted into the map
// that written evaluates to, or into one it holds. Maps are references: the
// lengths that are no longer known are those under the variable written
// through when nothing else reaches its value, every map length otherwise.
func (e *symEnv) forgetMapLens(written ast.Expr) {
	root := mutRoot(written)
	for _, k := range sortedKeys(e.mapLens) {
		if root != nil && !e.shared[root.Name] && k != root.Name && !strings.HasPrefix(k, root.Name+".") {
			continue
		}
		e.listLens[k] = e.freshLen(k)
	}
	// A key that was not in such a map may be in it now.
	for _, k := range sortedKeys(e.boolTerms) {
		if !strings.Contains(k, inMark) {
			continue
		}
		if root != nil && !e.shared[root.Name] && !strings.HasPrefix(k, root.Name+".") {
			continue
		}
		// A map only gains keys: one that was in it still is.
		now := smt.BoolVar{Name: e.freshVar("in")}
		e.assume(smt.Implies(e.boolTerms[k], now))
		e.boolTerms[k] = now
	}
}

// mutatedTarget returns the receiver of an in-place mutating method call
// (such as m.delete(k) on a map), or nil for any other expression.
func (v *verifier) mutatedTarget(e ast.Expr) ast.Expr {
	c, ok := e.(*ast.CallExpr)
	if !ok {
		return nil
	}
	fe, ok := c.Callee.(*ast.FieldExpr)
	if !ok {
		return nil
	}
	if fe.Field == "delete" {
		if _, isMap := v.info.ExprTypes[fe.Object].(*sema.MapType); isMap {
			return fe.Object
		}
	}
	return nil
}

// forgetMapKeys is called when a key may have been removed from the map that
// written evaluates to, or from one it holds. Unlike forgetMapLens, keys that
// were known to be in the map are no longer assumed to stay in it.
// When shrinkOnly is true (direct map.delete), each affected map's new length
// is constrained to be at most its previous length.
func (e *symEnv) forgetMapKeys(written ast.Expr) {
	e.forgetMapKeysMode(written, false, "")
}

func (e *symEnv) forgetMapDelete(written ast.Expr, literal string) {
	e.forgetMapKeysMode(written, true, literal)
}

func (e *symEnv) forgetMapKeysMode(written ast.Expr, shrinkOnly bool, deleted string) {
	root := mutRoot(written)
	for _, k := range sortedKeys(e.mapLens) {
		if root != nil && !e.shared[root.Name] && k != root.Name && !strings.HasPrefix(k, root.Name+".") {
			continue
		}
		oldLen := e.lenOf(k)
		newLen := e.freshLen(k)
		if shrinkOnly {
			e.assume(smt.Le(newLen, oldLen))
		}
		e.listLens[k] = newLen
	}
	for _, k := range sortedKeys(e.boolTerms) {
		_, key, member := strings.Cut(k, inMark)
		if !member {
			continue
		}
		if deleted != "" && key != deleted {
			// Symbolic keys may equal the deleted key at runtime.
			if _, err := strconv.ParseInt(key, 10, 64); err == nil || strings.HasPrefix(key, `"`) {
				continue
			}
		}
		if root != nil && !e.shared[root.Name] && !strings.HasPrefix(k, root.Name+".") {
			continue
		}
		e.boolTerms[k] = smt.BoolVar{Name: e.freshVar("in")}
	}
}

// forgetInsertedMapLens applies forgetMapLens for every insertion and
// forgetMapKeys for every deletion or mut call the code under node can make.
func (v *verifier) forgetInsertedMapLens(node any, env *symEnv) {
	visitNodes(reflect.ValueOf(node), func(n any) {
		switch x := n.(type) {
		case *ast.IndexAssignStmt:
			if !hasFixedLen(v.info.ExprTypes[x.List]) {
				env.forgetMapLens(x.List)
			}
		case *ast.CompoundAssignStmt:
			if ix, ok := x.Target.(*ast.IndexExpr); ok && !hasFixedLen(v.info.ExprTypes[ix.List]) {
				env.forgetMapLens(ix.List)
			}
		}
	})
	visitExprs(reflect.ValueOf(node), func(e ast.Expr) bool {
		args, _ := callArgs(e)
		for _, a := range args {
			if a.Mut {
				env.forgetMapKeys(a.Value)
			}
		}
		if target := v.mutatedTarget(e); target != nil {
			env.forgetMapKeys(target)
		}
		return true
	})
}
