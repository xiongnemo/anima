package loader

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/pkg"
	"github.com/xiongnemo/anima/internal/stdlib"
)

type loadedModule struct {
	absPath string
	prefix  string
	exports map[string]bool
}

type linker struct {
	features    []string
	imports     pkg.ImportResolver
	allowedRoot string // when non-empty, local imports must stay within this directory
	visiting    map[string]bool
	loaded      map[string]*loadedModule
	nextModID   int
	stdImports  map[string]string // alias -> canonical std path
	stdDecls    []*ast.ImportDecl
	outDecls    []ast.Decl
}

// Load parses filePath and recursively resolves and links any local .anm imports.
func Load(filePath string) (*ast.Program, error) {
	raw, err := os.ReadFile(filePath)
	if err != nil {
		return nil, err
	}
	return LoadSource(filePath, string(raw))
}

// LoadSource parses src as filePath and recursively resolves any local .anm imports
// relative to filepath.Dir(filePath).
func LoadSource(filePath, src string) (*ast.Program, error) {
	return loadSourceWithRoot(filePath, src, "")
}

// LoadSourceConfined parses src as filePath and recursively resolves local .anm imports,
// rejecting any resolved path (including symlink targets) outside allowedRoot.
func LoadSourceConfined(filePath, src, allowedRoot string) (*ast.Program, error) {
	absAllowed, err := filepath.Abs(allowedRoot)
	if err != nil {
		return nil, err
	}
	if realAllowed, err := filepath.EvalSymlinks(absAllowed); err == nil {
		absAllowed = realAllowed
	}
	return loadSourceWithRoot(filePath, src, absAllowed)
}

func loadSourceWithRoot(filePath, src, allowedRoot string) (*ast.Program, error) {
	return LoadConfigured(filePath, src, allowedRoot, nil)
}

func LoadConfigured(filePath, src, allowedRoot string, features []string) (*ast.Program, error) {
	l := &linker{allowedRoot: allowedRoot, features: features}
	prog, err := l.parse(filePath, src, true)
	if err != nil {
		return nil, err
	}
	return link(prog, allowedRoot, features)
}

// Link resolves imports in a parsed program. It rewrites the AST in place.
func Link(prog *ast.Program, allowedRoot string) (*ast.Program, error) {
	return link(prog, allowedRoot, nil)
}

func link(prog *ast.Program, allowedRoot string, features []string) (*ast.Program, error) {
	filePath := prog.File
	needsLink := false
	for _, d := range prog.Decls {
		if imp, ok := d.(*ast.ImportDecl); ok && !isIntrinsic(imp.Path) {
			needsLink = true
			break
		}
	}
	if !needsLink {
		return prog, nil
	}

	absRoot, err := filepath.Abs(filePath)
	if err != nil {
		absRoot = filepath.Clean(filePath)
	}
	l := &linker{
		features:    features,
		allowedRoot: allowedRoot,
		visiting:    map[string]bool{absRoot: true},
		loaded:      map[string]*loadedModule{},
		stdImports:  map[string]string{},
	}
	if _, err := l.linkProgram(absRoot, prog, true); err != nil {
		return nil, err
	}
	decls := make([]ast.Decl, 0, len(l.stdDecls)+len(l.outDecls))
	for _, sd := range l.stdDecls {
		decls = append(decls, sd)
	}
	decls = append(decls, l.outDecls...)
	return &ast.Program{File: prog.File, Decls: decls}, nil
}

func isWithinRoot(root, target string) bool {
	checkPath := target
	if realTarget, err := filepath.EvalSymlinks(target); err == nil {
		checkPath = realTarget
	}
	rel, err := filepath.Rel(root, checkPath)
	if err != nil {
		return false
	}
	if rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return false
	}
	return true
}

func isIntrinsic(path string) bool {
	_, bundled := stdlib.Source(path)
	return strings.HasPrefix(path, "std.") && !bundled
}

func canonicalStdPath(path string) string {
	if path == "std.http" {
		return "std.requests"
	}
	return path
}

// ResolveImportPath resolves non-stdlib imports without fetching dependencies.
func ResolveImportPath(fromFile, impPath string) (string, error) {
	return new(linker).resolveImportPath(fromFile, impPath)
}

func (l *linker) resolveImportPath(fromFile, impPath string) (string, error) {
	target, handled, err := l.imports.Resolve(fromFile, impPath)
	if err != nil {
		return "", err
	}
	if !handled {
		if !strings.HasSuffix(impPath, ".anm") {
			impPath = strings.ReplaceAll(impPath, ".", string(filepath.Separator)) + ".anm"
		}
		target = filepath.Join(filepath.Dir(fromFile), impPath)
	}
	if err := l.imports.CheckImport(fromFile, target); err != nil {
		return "", err
	}
	return target, nil
}

func collectTopLevelSymbols(prog *ast.Program) map[string]bool {
	syms := map[string]bool{}
	for _, d := range prog.Decls {
		switch decl := d.(type) {
		case *ast.TypeDecl:
			syms[decl.Name] = true
			for _, v := range decl.Variants {
				syms[v.Name] = true
			}
		case *ast.EntityDecl:
			syms[decl.Name] = true
		case *ast.PortDecl:
			syms[decl.Name] = true
		case *ast.FuncDecl:
			syms[decl.Name] = true
		case *ast.MachineDecl:
			syms[decl.Name] = true
		case *ast.PropertyDecl:
			syms[decl.Name] = true
		case *ast.ProgressDecl:
			syms[decl.Name] = true
		case *ast.WorkflowDecl:
			syms[decl.Name] = true
		case *ast.SystemDecl:
			syms[decl.Name] = true
		case *ast.ModelDecl:
			syms[decl.Name] = true
		case *ast.ProtocolDecl:
			syms[decl.Name] = true
		}
	}
	return syms
}

func (l *linker) linkProgram(absPath string, prog *ast.Program, isRoot bool) (*loadedModule, error) {
	prefix := ""
	if !isRoot {
		prefix = fmt.Sprintf("__mod%d__", l.nextModID)
		l.nextModID++
	}

	localAliases := map[string]*loadedModule{}
	aliases := map[string]bool{}
	stdAliasRewrite := map[string]string{}
	var bodyDecls []ast.Decl

	for _, d := range prog.Decls {
		imp, ok := d.(*ast.ImportDecl)
		if !ok {
			bodyDecls = append(bodyDecls, d)
			continue
		}
		if aliases[imp.Alias] {
			return nil, fmt.Errorf("%s: duplicate import alias %q", imp.Span, imp.Alias)
		}
		aliases[imp.Alias] = true
		if isIntrinsic(imp.Path) {
			canon := canonicalStdPath(imp.Path)
			alias := imp.Alias
			if existing, exists := l.stdImports[alias]; exists {
				if existing != canon {
					newAlias := prefix + alias
					if newAlias == alias {
						newAlias = fmt.Sprintf("__std%d_%s", l.nextModID, alias)
						l.nextModID++
					}
					stdAliasRewrite[alias] = newAlias
					l.stdImports[newAlias] = canon
					l.stdDecls = append(l.stdDecls, &ast.ImportDecl{
						Span:  imp.Span,
						Path:  imp.Path,
						Alias: newAlias,
					})
				}
			} else {
				l.stdImports[alias] = canon
				l.stdDecls = append(l.stdDecls, imp)
			}
			continue
		}

		src, bundled := stdlib.Source(imp.Path)
		absTarget := imp.Path
		if !bundled {
			target, err := l.resolveImportPath(absPath, imp.Path)
			if err != nil {
				return nil, fmt.Errorf("%s: resolve import %q: %w", imp.Span, imp.Path, err)
			}
			absTarget, err = filepath.Abs(target)
			if err != nil {
				return nil, fmt.Errorf("%s: resolve import %q: %w", imp.Span, imp.Path, err)
			}
			if l.allowedRoot != "" && !isWithinRoot(l.allowedRoot, absTarget) {
				return nil, fmt.Errorf("%s: import %q escapes allowed project root", imp.Span, imp.Path)
			}
		}
		if l.visiting[absTarget] {
			return nil, fmt.Errorf("%s: circular import involving %q", imp.Span, imp.Path)
		}
		if mod, ok := l.loaded[absTarget]; ok {
			localAliases[imp.Alias] = mod
			continue
		}
		if !bundled {
			raw, err := os.ReadFile(absTarget)
			if err != nil {
				return nil, fmt.Errorf("%s: cannot load module %q (%s): %w", imp.Span, imp.Path, absTarget, err)
			}
			src = string(raw)
		}
		subProg, err := l.parse(absTarget, src, true)
		if err != nil {
			return nil, fmt.Errorf("in imported module %s: %w", imp.Path, err)
		}
		l.visiting[absTarget] = true
		mod, err := l.linkProgram(absTarget, subProg, false)
		delete(l.visiting, absTarget)
		if err != nil {
			return nil, err
		}
		if bundled {
			for name := range mod.exports {
				if strings.HasPrefix(name, "_") {
					delete(mod.exports, name)
				}
			}
		}
		l.loaded[absTarget] = mod
		localAliases[imp.Alias] = mod
	}

	exports := collectTopLevelSymbols(prog)
	rw := &rewriter{
		prefix:          prefix,
		isRoot:          isRoot,
		ownSymbols:      exports,
		localAliases:    localAliases,
		stdAliasRewrite: stdAliasRewrite,
	}

	for _, d := range bodyDecls {
		if err := rw.rewriteDecl(d); err != nil {
			return nil, err
		}
		l.outDecls = append(l.outDecls, d)
	}

	return &loadedModule{
		absPath: absPath,
		prefix:  prefix,
		exports: exports,
	}, nil
}

type rewriter struct {
	prefix          string
	isRoot          bool
	ownSymbols      map[string]bool
	localAliases    map[string]*loadedModule
	stdAliasRewrite map[string]string
	scopes          []map[string]bool
}

func (r *rewriter) pushScope() {
	r.scopes = append(r.scopes, map[string]bool{})
}

func (r *rewriter) popScope() {
	if len(r.scopes) > 0 {
		r.scopes = r.scopes[:len(r.scopes)-1]
	}
}

func (r *rewriter) bindLocal(name string) {
	if len(r.scopes) > 0 && name != "" && name != "_" {
		r.scopes[len(r.scopes)-1][name] = true
	}
}

func (r *rewriter) isLocal(name string) bool {
	for i := len(r.scopes) - 1; i >= 0; i-- {
		if r.scopes[i][name] {
			return true
		}
	}
	return false
}

func (r *rewriter) qualifyOwn(name string) string {
	if r.isRoot || !r.ownSymbols[name] {
		return name
	}
	return r.prefix + name
}

func (r *rewriter) tryQualifyRelabelPrefix(prefix string, instMod *loadedModule) (string, bool) {
	if dot := strings.IndexByte(prefix, '.'); dot > 0 {
		alias := prefix[:dot]
		sym := prefix[dot+1:]
		if mod, ok := r.localAliases[alias]; ok && mod.exports[sym] {
			return mod.prefix + sym, true
		}
		return prefix, false
	}
	if r.ownSymbols[prefix] {
		return r.qualifyOwn(prefix), true
	}
	if instMod != nil && instMod.exports[prefix] {
		return instMod.prefix + prefix, true
	}
	return prefix, false
}

func (r *rewriter) resolveQualifiedName(span ast.Span, name string) (string, error) {
	if idx := strings.IndexByte(name, '.'); idx > 0 {
		alias := name[:idx]
		sym := name[idx+1:]
		if mod, ok := r.localAliases[alias]; ok {
			if !mod.exports[sym] {
				return "", fmt.Errorf("%s: module %q has no exported symbol %q", span, alias, sym)
			}
			return mod.prefix + sym, nil
		}
		if newStd, ok := r.stdAliasRewrite[alias]; ok {
			return newStd + "." + sym, nil
		}
		return name, nil
	}
	return r.qualifyOwn(name), nil
}

func (r *rewriter) rewriteDecl(d ast.Decl) error {
	switch decl := d.(type) {
	case *ast.TypeDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		if decl.Alias != nil {
			if err := r.rewriteType(decl.Alias); err != nil {
				return err
			}
		}
		for i := range decl.Variants {
			decl.Variants[i].Name = r.qualifyOwn(decl.Variants[i].Name)
			for j := range decl.Variants[i].Fields {
				if err := r.rewriteType(decl.Variants[i].Fields[j].Type); err != nil {
					return err
				}
			}
		}
	case *ast.EntityDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		r.pushScope()
		r.bindLocal("self")
		for i := range decl.Fields {
			r.bindLocal(decl.Fields[i].Name)
			if err := r.rewriteType(decl.Fields[i].Type); err != nil {
				r.popScope()
				return err
			}
		}
		for i := range decl.Relations {
			r.bindLocal(decl.Relations[i].Name)
			if decl.Relations[i].Target != "" {
				q, err := r.resolveQualifiedName(decl.Relations[i].Span, decl.Relations[i].Target)
				if err != nil {
					r.popScope()
					return err
				}
				decl.Relations[i].Target = q
			}
		}
		for i, inv := range decl.Invariants {
			e, err := r.rewriteExpr(inv)
			if err != nil {
				r.popScope()
				return err
			}
			decl.Invariants[i] = e
		}
		r.popScope()
	case *ast.PortDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		for i := range decl.Externs {
			for j := range decl.Externs[i].Params {
				if err := r.rewriteType(decl.Externs[i].Params[j].Type); err != nil {
					return err
				}
			}
			if decl.Externs[i].ReturnType != nil {
				if err := r.rewriteType(decl.Externs[i].ReturnType); err != nil {
					return err
				}
			}
		}
	case *ast.FuncDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		return r.rewriteFuncBody(decl, false)
	case *ast.WorkflowDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		r.pushScope()
		for i := range decl.Params {
			r.bindLocal(decl.Params[i].Name)
			if err := r.rewriteType(decl.Params[i].Type); err != nil {
				r.popScope()
				return err
			}
		}
		if decl.ReturnType != nil {
			if err := r.rewriteType(decl.ReturnType); err != nil {
				r.popScope()
				return err
			}
		}
		for _, n := range decl.Nodes {
			if err := r.rewriteFlowNode(n); err != nil {
				r.popScope()
				return err
			}
		}
		r.popScope()
	case *ast.MachineDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		r.pushScope()
		for i := range decl.ControlVars {
			r.bindLocal(decl.ControlVars[i].Name)
			if err := r.rewriteType(decl.ControlVars[i].Type); err != nil {
				r.popScope()
				return err
			}
			if decl.ControlVars[i].Init != nil {
				e, err := r.rewriteExpr(decl.ControlVars[i].Init)
				if err != nil {
					r.popScope()
					return err
				}
				decl.ControlVars[i].Init = e
			}
		}
		for i := range decl.States {
			for k := range decl.States[i].Invariants {
				e, err := r.rewriteExpr(decl.States[i].Invariants[k])
				if err != nil {
					r.popScope()
					return err
				}
				decl.States[i].Invariants[k] = e
			}
			for j := range decl.States[i].Transitions {
				tr := &decl.States[i].Transitions[j]
				if tr.Guard != nil {
					e, err := r.rewriteExpr(tr.Guard)
					if err != nil {
						r.popScope()
						return err
					}
					tr.Guard = e
				}
				if err := r.rewriteStmts(tr.Body); err != nil {
					r.popScope()
					return err
				}
			}
		}
		r.popScope()
	case *ast.SystemDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		for i := range decl.Instances {
			origType := decl.Instances[i].TypeName
			q, err := r.resolveQualifiedName(decl.Instances[i].Span, origType)
			if err != nil {
				return err
			}
			decl.Instances[i].TypeName = q
			var instMod *loadedModule
			if dot := strings.IndexByte(origType, '.'); dot > 0 {
				instMod = r.localAliases[origType[:dot]]
			}
			for j := range decl.Instances[i].Relabels {
				from := decl.Instances[i].Relabels[j].From
				if dot := strings.LastIndexByte(from, '.'); dot > 0 {
					prefix := from[:dot]
					act := from[dot+1:]
					if qp, ok := r.tryQualifyRelabelPrefix(prefix, instMod); ok {
						decl.Instances[i].Relabels[j].From = qp + "." + act
					}
				}
			}
		}
		for i := range decl.Checks {
			if decl.Checks[i].Target != "" {
				q, err := r.resolveQualifiedName(decl.Checks[i].Span, decl.Checks[i].Target)
				if err != nil {
					return err
				}
				decl.Checks[i].Target = q
			}
		}
	case *ast.ModelDecl:
		decl.Name = r.qualifyOwn(decl.Name)
		if len(decl.EntityScopes) > 0 {
			newScopes := make(map[string]int, len(decl.EntityScopes))
			for name, sc := range decl.EntityScopes {
				q, err := r.resolveQualifiedName(decl.Span, name)
				if err != nil {
					return err
				}
				newScopes[q] = sc
			}
			decl.EntityScopes = newScopes
		}
		for i := range decl.Facts {
			if err := r.rewriteRelFormula(decl.Facts[i].Formula); err != nil {
				return err
			}
		}
		for i := range decl.Asserts {
			if err := r.rewriteRelFormula(decl.Asserts[i].Formula); err != nil {
				return err
			}
		}
		for i := range decl.Runs {
			if err := r.rewriteRelFormula(decl.Runs[i].Formula); err != nil {
				return err
			}
		}
	case *ast.PropertyDecl:
		decl.Name = r.qualifyOwn(decl.Name)
	case *ast.ProgressDecl:
		decl.Name = r.qualifyOwn(decl.Name)
	case *ast.ProtocolDecl:
		decl.Name = r.qualifyOwn(decl.Name)
	}
	return nil
}

func (r *rewriter) rewriteFuncBody(fn *ast.FuncDecl, isMethod bool) error {
	r.pushScope()
	defer r.popScope()
	if isMethod {
		r.bindLocal("self")
	}
	for i := range fn.Params {
		r.bindLocal(fn.Params[i].Name)
		if err := r.rewriteType(fn.Params[i].Type); err != nil {
			return err
		}
	}
	if fn.ReturnType != nil {
		if err := r.rewriteType(fn.ReturnType); err != nil {
			return err
		}
	}
	for i, req := range fn.Requires {
		e, err := r.rewriteExpr(req)
		if err != nil {
			return err
		}
		fn.Requires[i] = e
	}
	r.bindLocal("result")
	for i, ens := range fn.Ensures {
		e, err := r.rewriteExpr(ens)
		if err != nil {
			return err
		}
		fn.Ensures[i] = e
	}
	if fn.Decreases != nil {
		e, err := r.rewriteExpr(fn.Decreases)
		if err != nil {
			return err
		}
		fn.Decreases = e
	}
	return r.rewriteStmts(fn.Body)
}

func (r *rewriter) rewriteRelFormula(f ast.RelFormula) error {
	if f == nil {
		return nil
	}
	switch fm := f.(type) {
	case *ast.RelQuantFormula:
		if fm.Entity != "" {
			q, err := r.resolveQualifiedName(fm.Span, fm.Entity)
			if err != nil {
				return err
			}
			fm.Entity = q
		}
		r.pushScope()
		r.bindLocal(fm.Var)
		err := r.rewriteRelFormula(fm.Body)
		r.popScope()
		return err
	case *ast.RelBinFormula:
		if err := r.rewriteRelFormula(fm.Left); err != nil {
			return err
		}
		return r.rewriteRelFormula(fm.Right)
	case *ast.RelNotFormula:
		return r.rewriteRelFormula(fm.Inner)
	case *ast.RelPredFormula:
		if fm.Entity != "" {
			q, err := r.resolveQualifiedName(fm.Span, fm.Entity)
			if err != nil {
				return err
			}
			fm.Entity = q
		}
	case *ast.RelInFormula:
		return r.rewriteRelExpr(fm.Set)
	case *ast.RelSubsetFormula:
		if err := r.rewriteRelExpr(fm.Left); err != nil {
			return err
		}
		return r.rewriteRelExpr(fm.Right)
	case *ast.RelEmptyFormula:
		return r.rewriteRelExpr(fm.Set)
	case *ast.RelCardFormula:
		return r.rewriteRelExpr(fm.Set)
	case *ast.RelSetEqFormula:
		if err := r.rewriteRelExpr(fm.Left); err != nil {
			return err
		}
		return r.rewriteRelExpr(fm.Right)
	}
	return nil
}

func (r *rewriter) rewriteRelExpr(e ast.RelExpr) error {
	if e == nil {
		return nil
	}
	switch ex := e.(type) {
	case *ast.RelVarExpr:
		if !r.isLocal(ex.Name) {
			q, err := r.resolveQualifiedName(ex.Span, ex.Name)
			if err != nil {
				return err
			}
			ex.Name = q
		}
	case *ast.RelNavExpr:
		return r.rewriteRelExpr(ex.Base)
	case *ast.RelSetOpExpr:
		if err := r.rewriteRelExpr(ex.Left); err != nil {
			return err
		}
		return r.rewriteRelExpr(ex.Right)
	}
	return nil
}

func (r *rewriter) rewriteFlowNode(n ast.WorkflowNode) error {
	switch node := n.(type) {
	case *ast.StartNode:
		return r.rewriteStmts(node.Body)
	case *ast.StepNode:
		return r.rewriteStmts(node.Body)
	case *ast.ChoiceNode:
		for i := range node.Branches {
			if node.Branches[i].Guard != nil {
				e, err := r.rewriteExpr(node.Branches[i].Guard)
				if err != nil {
					return err
				}
				node.Branches[i].Guard = e
			}
		}
	case *ast.ForkNode:
		for i := range node.Branches {
			for j := range node.Branches[i].Ops {
				op := &node.Branches[i].Ops[j]
				if op.Kind == ast.BranchSync && op.Target != "" {
					if dot := strings.LastIndexByte(op.Target, '.'); dot > 0 {
						mon := op.Target[:dot]
						act := op.Target[dot+1:]
						q, err := r.resolveQualifiedName(op.Span, mon)
						if err != nil {
							return err
						}
						op.Target = q + "." + act
					}
				}
				if op.Stmt != nil {
					if err := r.rewriteStmt(op.Stmt); err != nil {
						return err
					}
				}
			}
		}
	}
	return nil
}

func (r *rewriter) rewriteType(t ast.TypeExpr) error {
	if t == nil {
		return nil
	}
	switch ty := t.(type) {
	case *ast.SimpleType:
		q, err := r.resolveQualifiedName(ty.Span, ty.Name)
		if err != nil {
			return err
		}
		ty.Name = q
	case *ast.GenericType:
		q, err := r.resolveQualifiedName(ty.Span, ty.Name)
		if err != nil {
			return err
		}
		ty.Name = q
		for _, a := range ty.Args {
			if err := r.rewriteType(a); err != nil {
				return err
			}
		}
	case *ast.FuncType:
		for _, p := range ty.Params {
			if err := r.rewriteType(p); err != nil {
				return err
			}
		}
		if ty.ReturnType != nil {
			if err := r.rewriteType(ty.ReturnType); err != nil {
				return err
			}
		}
	}
	return nil
}

func (r *rewriter) rewriteStmts(stmts []ast.Stmt) error {
	for _, s := range stmts {
		if err := r.rewriteStmt(s); err != nil {
			return err
		}
	}
	return nil
}

func (r *rewriter) rewriteStmt(s ast.Stmt) error {
	switch st := s.(type) {
	case *ast.LetAssignStmt:
		if st.TypeAnno != nil {
			if err := r.rewriteType(st.TypeAnno); err != nil {
				return err
			}
		}
		e, err := r.rewriteExpr(st.Value)
		if err != nil {
			return err
		}
		st.Value = e
		r.bindLocal(st.Name)
	case *ast.CompoundAssignStmt:
		tgt, err := r.rewriteExpr(st.Target)
		if err != nil {
			return err
		}
		st.Target = tgt
		e, err := r.rewriteExpr(st.Value)
		if err != nil {
			return err
		}
		st.Value = e
	case *ast.FieldAssignStmt:
		obj, err := r.rewriteExpr(st.Object)
		if err != nil {
			return err
		}
		st.Object = obj
		val, err := r.rewriteExpr(st.Value)
		if err != nil {
			return err
		}
		st.Value = val
	case *ast.IndexAssignStmt:
		lst, err := r.rewriteExpr(st.List)
		if err != nil {
			return err
		}
		st.List = lst
		idx, err := r.rewriteExpr(st.Index)
		if err != nil {
			return err
		}
		st.Index = idx
		val, err := r.rewriteExpr(st.Value)
		if err != nil {
			return err
		}
		st.Value = val
	case *ast.IfStmt:
		for i := range st.Branches {
			c, err := r.rewriteExpr(st.Branches[i].Cond)
			if err != nil {
				return err
			}
			st.Branches[i].Cond = c
			r.pushScope()
			err = r.rewriteStmts(st.Branches[i].Body)
			r.popScope()
			if err != nil {
				return err
			}
		}
		if len(st.Else) > 0 {
			r.pushScope()
			err := r.rewriteStmts(st.Else)
			r.popScope()
			if err != nil {
				return err
			}
		}
	case *ast.MatchStmt:
		subj, err := r.rewriteExpr(st.Subject)
		if err != nil {
			return err
		}
		st.Subject = subj
		for i := range st.Arms {
			r.pushScope()
			if err := r.rewritePattern(st.Arms[i].Pattern); err != nil {
				r.popScope()
				return err
			}
			if st.Arms[i].Guard != nil {
				g, err := r.rewriteExpr(st.Arms[i].Guard)
				if err != nil {
					r.popScope()
					return err
				}
				st.Arms[i].Guard = g
			}
			err := r.rewriteStmts(st.Arms[i].Body)
			r.popScope()
			if err != nil {
				return err
			}
		}
	case *ast.ForStmt:
		it, err := r.rewriteExpr(st.Iterable)
		if err != nil {
			return err
		}
		st.Iterable = it
		r.pushScope()
		r.bindLocal(st.Var)
		err = r.rewriteStmts(st.Body)
		r.popScope()
		if err != nil {
			return err
		}
	case *ast.WhileStmt:
		c, err := r.rewriteExpr(st.Cond)
		if err != nil {
			return err
		}
		st.Cond = c
		for i, inv := range st.Invariants {
			e, err := r.rewriteExpr(inv)
			if err != nil {
				return err
			}
			st.Invariants[i] = e
		}
		if st.Decreases != nil {
			e, err := r.rewriteExpr(st.Decreases)
			if err != nil {
				return err
			}
			st.Decreases = e
		}
		r.pushScope()
		err = r.rewriteStmts(st.Body)
		r.popScope()
		if err != nil {
			return err
		}
	case *ast.ReturnStmt:
		if st.Value != nil {
			e, err := r.rewriteExpr(st.Value)
			if err != nil {
				return err
			}
			st.Value = e
		}
	case *ast.ExprStmt:
		e, err := r.rewriteExpr(st.Expr)
		if err != nil {
			return err
		}
		st.Expr = e
	case *ast.CallStmt:
		e, err := r.rewriteExpr(st.Call)
		if err != nil {
			return err
		}
		if ce, ok := e.(*ast.CallExpr); ok {
			st.Call = ce
		}
	}
	return nil
}

func (r *rewriter) rewritePattern(p ast.Pattern) error {
	switch pat := p.(type) {
	case *ast.VarPat:
		r.bindLocal(pat.Name)
	case *ast.VariantPat:
		q, err := r.resolveQualifiedName(pat.Span, pat.Name)
		if err != nil {
			return err
		}
		pat.Name = q
		for _, sub := range pat.Fields {
			if err := r.rewritePattern(sub); err != nil {
				return err
			}
		}
	}
	return nil
}

func (r *rewriter) rewriteExpr(e ast.Expr) (ast.Expr, error) {
	if e == nil {
		return nil, nil
	}
	switch ex := e.(type) {
	case *ast.Ident:
		if !r.isLocal(ex.Name) {
			if newStd, ok := r.stdAliasRewrite[ex.Name]; ok {
				ex.Name = newStd
			} else if !r.isRoot && r.ownSymbols[ex.Name] {
				ex.Name = r.prefix + ex.Name
			}
		}
		return ex, nil
	case *ast.FieldExpr:
		if id, ok := ex.Object.(*ast.Ident); ok && !r.isLocal(id.Name) {
			if mod, isLocalMod := r.localAliases[id.Name]; isLocalMod {
				if !mod.exports[ex.Field] {
					return nil, fmt.Errorf("%s: module %q has no exported symbol %q", ex.Span, id.Name, ex.Field)
				}
				return &ast.Ident{Span: ex.Span, Name: mod.prefix + ex.Field}, nil
			}
			if newStd, isRenamedStd := r.stdAliasRewrite[id.Name]; isRenamedStd {
				id.Name = newStd
				return ex, nil
			}
		}
		obj, err := r.rewriteExpr(ex.Object)
		if err != nil {
			return nil, err
		}
		ex.Object = obj
		return ex, nil
	case *ast.FStrExpr:
		for i := range ex.Parts {
			if ex.Parts[i].IsExpr {
				v, err := r.rewriteExpr(ex.Parts[i].Expr)
				if err != nil {
					return nil, err
				}
				ex.Parts[i].Expr = v
			}
		}
		return ex, nil
	case *ast.OldExpr:
		in, err := r.rewriteExpr(ex.Inner)
		if err != nil {
			return nil, err
		}
		ex.Inner = in
		return ex, nil
	case *ast.UnaryExpr:
		in, err := r.rewriteExpr(ex.Expr)
		if err != nil {
			return nil, err
		}
		ex.Expr = in
		return ex, nil
	case *ast.BinaryExpr:
		l, err := r.rewriteExpr(ex.Left)
		if err != nil {
			return nil, err
		}
		ex.Left = l
		rv, err := r.rewriteExpr(ex.Right)
		if err != nil {
			return nil, err
		}
		ex.Right = rv
		return ex, nil
	case *ast.RangeExpr:
		lo, err := r.rewriteExpr(ex.Lo)
		if err != nil {
			return nil, err
		}
		ex.Lo = lo
		hi, err := r.rewriteExpr(ex.Hi)
		if err != nil {
			return nil, err
		}
		ex.Hi = hi
		return ex, nil
	case *ast.IndexExpr:
		lst, err := r.rewriteExpr(ex.List)
		if err != nil {
			return nil, err
		}
		ex.List = lst
		idx, err := r.rewriteExpr(ex.Index)
		if err != nil {
			return nil, err
		}
		ex.Index = idx
		return ex, nil
	case *ast.CallExpr:
		callee, err := r.rewriteExpr(ex.Callee)
		if err != nil {
			return nil, err
		}
		ex.Callee = callee
		for _, ta := range ex.TypeArgs {
			if err := r.rewriteType(ta); err != nil {
				return nil, err
			}
		}
		for i := range ex.Args {
			v, err := r.rewriteExpr(ex.Args[i].Value)
			if err != nil {
				return nil, err
			}
			ex.Args[i].Value = v
		}
		return ex, nil
	case *ast.LambdaExpr:
		r.pushScope()
		for _, p := range ex.Params {
			r.bindLocal(p)
		}
		b, err := r.rewriteExpr(ex.Body)
		r.popScope()
		if err != nil {
			return nil, err
		}
		ex.Body = b
		return ex, nil
	case *ast.PipeExpr:
		l, err := r.rewriteExpr(ex.Left)
		if err != nil {
			return nil, err
		}
		ex.Left = l
		rv, err := r.rewriteExpr(ex.Right)
		if err != nil {
			return nil, err
		}
		ex.Right = rv
		return ex, nil
	case *ast.TryExpr:
		in, err := r.rewriteExpr(ex.Inner)
		if err != nil {
			return nil, err
		}
		ex.Inner = in
		return ex, nil
	case *ast.ListLit:
		for i := range ex.Elems {
			v, err := r.rewriteExpr(ex.Elems[i])
			if err != nil {
				return nil, err
			}
			ex.Elems[i] = v
		}
		return ex, nil
	case *ast.MapLit:
		for i := range ex.Entries {
			k, err := r.rewriteExpr(ex.Entries[i].Key)
			if err != nil {
				return nil, err
			}
			ex.Entries[i].Key = k
			v, err := r.rewriteExpr(ex.Entries[i].Value)
			if err != nil {
				return nil, err
			}
			ex.Entries[i].Value = v
		}
		return ex, nil
	case *ast.MatchExpr:
		subj, err := r.rewriteExpr(ex.Subject)
		if err != nil {
			return nil, err
		}
		ex.Subject = subj
		for i := range ex.Arms {
			r.pushScope()
			if err := r.rewritePattern(ex.Arms[i].Pattern); err != nil {
				r.popScope()
				return nil, err
			}
			if ex.Arms[i].Guard != nil {
				g, err := r.rewriteExpr(ex.Arms[i].Guard)
				if err != nil {
					r.popScope()
					return nil, err
				}
				ex.Arms[i].Guard = g
			}
			v, err := r.rewriteExpr(ex.Arms[i].Value)
			r.popScope()
			if err != nil {
				return nil, err
			}
			ex.Arms[i].Value = v
		}
		return ex, nil
	case *ast.RunWorkflowExpr:
		q, err := r.resolveQualifiedName(ex.Span, ex.Name)
		if err != nil {
			return nil, err
		}
		ex.Name = q
		for _, ta := range ex.TypeArgs {
			if err := r.rewriteType(ta); err != nil {
				return nil, err
			}
		}
		for i := range ex.Args {
			v, err := r.rewriteExpr(ex.Args[i].Value)
			if err != nil {
				return nil, err
			}
			ex.Args[i].Value = v
		}
		return ex, nil
	case *ast.WithExpr:
		b, err := r.rewriteExpr(ex.Base)
		if err != nil {
			return nil, err
		}
		ex.Base = b
		for i := range ex.Fields {
			v, err := r.rewriteExpr(ex.Fields[i].Value)
			if err != nil {
				return nil, err
			}
			ex.Fields[i].Value = v
		}
		return ex, nil
	}
	return e, nil
}
