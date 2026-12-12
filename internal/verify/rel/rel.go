package rel

import (
	"fmt"
	"sort"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/smt"
)

// CheckStatus is the outcome of a single bounded relational check.
type CheckStatus string

const (
	StatusProved CheckStatus = "PROVED"
	StatusFailed CheckStatus = "FAILED"
)

type Edge struct {
	From string `json:"from"`
	To   string `json:"to"`
}

type Instance struct {
	Entities  map[string][]string `json:"entities"`
	Relations map[string][]Edge   `json:"relations"`
}

// CheckResult records one consistency, assert, or run check inside a model.
type CheckResult struct {
	Name    string      `json:"name"`
	Kind    string      `json:"kind"` // "satisfiable", "assert", "run"
	Span    ast.Span    `json:"span"`
	Status  CheckStatus `json:"status"`
	Explain string      `json:"explain"`
	Witness string      `json:"witness,omitempty"`
	Graph   *Instance   `json:"graph,omitempty"`
}

// ModelReport summarizes verification of one `model` declaration.
type ModelReport struct {
	Name   string        `json:"name"`
	Scope  int           `json:"scope"`
	Checks []CheckResult `json:"checks"`
}

// Report is the aggregate bounded relational verification report.
type Report struct {
	Models []ModelReport `json:"models"`
	Proved int           `json:"proved"`
	Failed int           `json:"failed"`
}

func (r *Report) OK() bool {
	return r == nil || r.Failed == 0
}

func (r *Report) Errors() []string {
	if r == nil {
		return nil
	}
	var errs []string
	for _, m := range r.Models {
		for _, c := range m.Checks {
			if c.Status == StatusFailed {
				msg := fmt.Sprintf("[%s] %s (%s): %s", m.Name, c.Name, c.Span, c.Explain)
				if c.Witness != "" {
					msg += " | counterexample: " + c.Witness
				}
				errs = append(errs, msg)
			}
		}
	}
	return errs
}

// Verify runs bounded relational analysis on all `model` declarations in info.
func Verify(info *sema.ProgramInfo) *Report {
	rep := &Report{}
	if info == nil || info.Program == nil {
		return rep
	}
	for _, d := range info.Program.Decls {
		m, ok := d.(*ast.ModelDecl)
		if !ok {
			continue
		}
		mr := verifyModel(info, m)
		for _, c := range mr.Checks {
			if c.Status == StatusProved {
				rep.Proved++
			} else {
				rep.Failed++
			}
		}
		rep.Models = append(rep.Models, mr)
	}
	return rep
}

// cnfBuilder builds a propositional CNF with Tseitin transformations.
// Variable 1 is reserved as constant TRUE (forced by unit clause [1]), so -1 is FALSE.
type cnfBuilder struct {
	numVars int
	clauses [][]int
}

const (
	litTrue  = 1
	litFalse = -1
)

func newCNFBuilder() *cnfBuilder {
	b := &cnfBuilder{numVars: 1}
	b.clauses = append(b.clauses, []int{litTrue})
	return b
}

func (b *cnfBuilder) newVar() int {
	b.numVars++
	return b.numVars
}

func (b *cnfBuilder) addClause(lits ...int) {
	b.clauses = append(b.clauses, lits)
}

func (b *cnfBuilder) mkAnd(lits ...int) int {
	var rem []int
	for _, l := range lits {
		if l == litFalse {
			return litFalse
		}
		if l == litTrue {
			continue
		}
		rem = append(rem, l)
	}
	if len(rem) == 0 {
		return litTrue
	}
	if len(rem) == 1 {
		return rem[0]
	}
	g := b.newVar()
	negAll := make([]int, 0, len(rem)+1)
	negAll = append(negAll, g)
	for _, l := range rem {
		b.addClause(-g, l)
		negAll = append(negAll, -l)
	}
	b.addClause(negAll...)
	return g
}

func (b *cnfBuilder) mkOr(lits ...int) int {
	var rem []int
	for _, l := range lits {
		if l == litTrue {
			return litTrue
		}
		if l == litFalse {
			continue
		}
		rem = append(rem, l)
	}
	if len(rem) == 0 {
		return litFalse
	}
	if len(rem) == 1 {
		return rem[0]
	}
	g := b.newVar()
	posAll := make([]int, 0, len(rem)+1)
	posAll = append(posAll, -g)
	for _, l := range rem {
		b.addClause(g, -l)
		posAll = append(posAll, l)
	}
	b.addClause(posAll...)
	return g
}

func (b *cnfBuilder) mkImplies(a, c int) int {
	return b.mkOr(-a, c)
}

func (b *cnfBuilder) mkIff(a, c int) int {
	return b.mkAnd(b.mkImplies(a, c), b.mkImplies(c, a))
}

// mkAtLeast returns a literal true iff at least k of lits are true.
func (b *cnfBuilder) mkAtLeast(lits []int, k int) int {
	n := len(lits)
	if k <= 0 {
		return litTrue
	}
	if k > n {
		return litFalse
	}
	if k == 1 {
		return b.mkOr(lits...)
	}
	if k == n {
		return b.mkAnd(lits...)
	}
	// DP: dp[j] = "at least j of processed literals are true"
	dp := make([]int, k+1)
	dp[0] = litTrue
	for j := 1; j <= k; j++ {
		dp[j] = litFalse
	}
	for _, lit := range lits {
		next := make([]int, k+1)
		next[0] = litTrue
		for j := 1; j <= k; j++ {
			next[j] = b.mkOr(dp[j], b.mkAnd(lit, dp[j-1]))
		}
		dp = next
	}
	return dp[k]
}

// mkAtMost returns a literal true iff at most k of lits are true.
func (b *cnfBuilder) mkAtMost(lits []int, k int) int {
	if k < 0 {
		return litFalse
	}
	n := len(lits)
	if k >= n {
		return litTrue
	}
	neg := make([]int, n)
	for i, l := range lits {
		neg[i] = -l
	}
	return b.mkAtLeast(neg, n-k)
}

type relKey struct {
	ent string
	rel string
}

type atomBinding struct {
	ent string
	idx int
}

type modelEncoder struct {
	info      *sema.ProgramInfo
	model     *ast.ModelDecl
	cnf       *cnfBuilder
	entities  []string // sorted list of active entities in this model
	scopes    map[string]int
	existVars map[string][]int   // entity -> [S] var
	relVars   map[relKey][][]int // (src, rel) -> [S_src][S_tgt] var
	relTarget map[relKey]string  // (src, rel) -> tgt entity
	tcCache   map[relKey][][]int // cached transitive closure R^+
	rtcCache  map[relKey][][]int // cached reflexive-transitive closure R^*
}

func newModelEncoder(info *sema.ProgramInfo, m *ast.ModelDecl) *modelEncoder {
	defaultScope := m.Scope
	if defaultScope <= 0 {
		defaultScope = sema.DefaultRelScope
	}
	entSet := collectModelEntities(info, m)
	entities := make([]string, 0, len(entSet))
	for e := range entSet {
		entities = append(entities, e)
	}
	sort.Strings(entities)

	enc := &modelEncoder{
		info:      info,
		model:     m,
		cnf:       newCNFBuilder(),
		entities:  entities,
		scopes:    map[string]int{},
		existVars: map[string][]int{},
		relVars:   map[relKey][][]int{},
		relTarget: map[relKey]string{},
		tcCache:   map[relKey][][]int{},
		rtcCache:  map[relKey][][]int{},
	}

	for _, e := range entities {
		sc := defaultScope
		if override, ok := m.EntityScopes[e]; ok && override > 0 {
			sc = override
		}
		enc.scopes[e] = sc
		vars := make([]int, sc)
		for i := 0; i < sc; i++ {
			vars[i] = enc.cnf.newVar()
		}
		// Symmetry breaking on entity atom existence: exist[i+1] => exist[i].
		for i := 0; i+1 < sc; i++ {
			enc.cnf.addClause(-vars[i+1], vars[i])
		}
		enc.existVars[e] = vars
	}

	// Allocate relation matrices and encode domain/codomain + multiplicity bounds.
	for _, e := range entities {
		et := info.Entities[e]
		if et == nil || et.Decl == nil {
			continue
		}
		sSrc := enc.scopes[e]
		for _, r := range et.Decl.Relations {
			sTgt, ok := enc.scopes[r.Target]
			if !ok {
				continue
			}
			key := relKey{ent: e, rel: r.Name}
			enc.relTarget[key] = r.Target
			mat := make([][]int, sSrc)
			for i := 0; i < sSrc; i++ {
				row := make([]int, sTgt)
				for j := 0; j < sTgt; j++ {
					v := enc.cnf.newVar()
					row[j] = v
					// Domain/codomain guard: R[i][j] => exist[src][i] && exist[tgt][j]
					enc.cnf.addClause(-v, enc.existVars[e][i])
					enc.cnf.addClause(-v, enc.existVars[r.Target][j])
				}
				mat[i] = row
			}
			enc.relVars[key] = mat

			lo, hi, err := sema.RelationBounds(r)
			if err != nil {
				continue
			}
			for i := 0; i < sSrc; i++ {
				if lo > 0 {
					atL := enc.cnf.mkAtLeast(mat[i], int(lo))
					enc.cnf.addClause(-enc.existVars[e][i], atL)
				}
				if hi >= 0 {
					atM := enc.cnf.mkAtMost(mat[i], int(hi))
					enc.cnf.addClause(-enc.existVars[e][i], atM)
				}
			}
		}
	}

	// Encode all model facts.
	for _, fact := range m.Facts {
		lit := enc.evalFormula(fact.Formula, map[string]atomBinding{})
		enc.cnf.addClause(lit)
	}
	return enc
}

func collectModelEntities(info *sema.ProgramInfo, m *ast.ModelDecl) map[string]bool {
	set := map[string]bool{}
	for e := range m.EntityScopes {
		set[e] = true
	}
	var walkExpr func(ast.RelExpr, map[string]string) string
	walkExpr = func(e ast.RelExpr, env map[string]string) string {
		switch x := e.(type) {
		case *ast.RelVarExpr:
			if boundEnt, ok := env[x.Name]; ok {
				return boundEnt
			}
			if _, ok := info.Entities[x.Name]; ok {
				set[x.Name] = true
				return x.Name
			}
		case *ast.RelNavExpr:
			baseEnt := walkExpr(x.Base, env)
			if baseEnt == "" {
				return ""
			}
			switch x.Op {
			case ".":
				if et := info.Entities[baseEnt]; et != nil && et.Decl != nil {
					for _, r := range et.Decl.Relations {
						if r.Name == x.Field {
							set[r.Target] = true
							return r.Target
						}
					}
				}
			case ".^", ".*":
				return baseEnt
			case ".~":
				for _, d := range info.Program.Decls {
					if ed, ok := d.(*ast.EntityDecl); ok {
						for _, r := range ed.Relations {
							if r.Name == x.Field && r.Target == baseEnt {
								set[ed.Name] = true
								return ed.Name
							}
						}
					}
				}
			}
		case *ast.RelSetOpExpr:
			lt := walkExpr(x.Left, env)
			walkExpr(x.Right, env)
			return lt
		}
		return ""
	}
	var walkFormula func(ast.RelFormula, map[string]string)
	walkFormula = func(f ast.RelFormula, env map[string]string) {
		switch x := f.(type) {
		case *ast.RelQuantFormula:
			set[x.Entity] = true
			next := make(map[string]string, len(env)+1)
			for k, v := range env {
				next[k] = v
			}
			next[x.Var] = x.Entity
			walkFormula(x.Body, next)
		case *ast.RelBinFormula:
			walkFormula(x.Left, env)
			walkFormula(x.Right, env)
		case *ast.RelNotFormula:
			walkFormula(x.Inner, env)
		case *ast.RelInFormula:
			walkExpr(x.Set, env)
		case *ast.RelSubsetFormula:
			walkExpr(x.Left, env)
			walkExpr(x.Right, env)
		case *ast.RelEmptyFormula:
			walkExpr(x.Set, env)
		case *ast.RelCardFormula:
			walkExpr(x.Set, env)
		case *ast.RelSetEqFormula:
			walkExpr(x.Left, env)
			walkExpr(x.Right, env)
		case *ast.RelPredFormula:
			set[x.Entity] = true
		}
	}
	emptyEnv := map[string]string{}
	for _, f := range m.Facts {
		walkFormula(f.Formula, emptyEnv)
	}
	for _, a := range m.Asserts {
		walkFormula(a.Formula, emptyEnv)
	}
	for _, r := range m.Runs {
		walkFormula(r.Formula, emptyEnv)
	}
	// If no entity was explicitly named yet, include all entities with relations.
	if len(set) == 0 {
		for _, d := range info.Program.Decls {
			if ed, ok := d.(*ast.EntityDecl); ok && len(ed.Relations) > 0 {
				set[ed.Name] = true
			}
		}
	}
	// Close transitively over relation targets.
	changed := true
	for changed {
		changed = false
		for e := range set {
			et := info.Entities[e]
			if et == nil || et.Decl == nil {
				continue
			}
			for _, r := range et.Decl.Relations {
				if !set[r.Target] {
					set[r.Target] = true
					changed = true
				}
			}
		}
	}
	return set
}

func (e *modelEncoder) transitiveClosure(key relKey) [][]int {
	if cached, ok := e.tcCache[key]; ok {
		return cached
	}
	base := e.relVars[key]
	n := len(base)
	cur := make([][]int, n)
	for i := 0; i < n; i++ {
		cur[i] = append([]int(nil), base[i]...)
	}
	// Iterative squaring: at most ceil(log2(n)) steps covers all paths of length <= n.
	for step := 1; step < n; step *= 2 {
		next := make([][]int, n)
		for i := 0; i < n; i++ {
			row := make([]int, n)
			for j := 0; j < n; j++ {
				terms := make([]int, 0, n+1)
				terms = append(terms, cur[i][j])
				for k := 0; k < n; k++ {
					terms = append(terms, e.cnf.mkAnd(cur[i][k], cur[k][j]))
				}
				row[j] = e.cnf.mkOr(terms...)
			}
			next[i] = row
		}
		cur = next
	}
	e.tcCache[key] = cur
	return cur
}

func (e *modelEncoder) reflTransitiveClosure(key relKey) [][]int {
	if cached, ok := e.rtcCache[key]; ok {
		return cached
	}
	tc := e.transitiveClosure(key)
	n := len(tc)
	res := make([][]int, n)
	for i := 0; i < n; i++ {
		row := make([]int, n)
		for j := 0; j < n; j++ {
			if i == j {
				row[j] = e.existVars[key.ent][i]
			} else {
				row[j] = tc[i][j]
			}
		}
		res[i] = row
	}
	e.rtcCache[key] = res
	return res
}

func (e *modelEncoder) findReverseRelKey(targetEnt, relName string) relKey {
	for k, tgt := range e.relTarget {
		if k.rel == relName && tgt == targetEnt {
			return k
		}
	}
	return relKey{}
}

func (e *modelEncoder) evalExpr(expr ast.RelExpr, env map[string]atomBinding) (string, []int) {
	switch x := expr.(type) {
	case *ast.RelVarExpr:
		if b, ok := env[x.Name]; ok {
			n := e.scopes[b.ent]
			vec := make([]int, n)
			for i := 0; i < n; i++ {
				if i == b.idx {
					vec[i] = litTrue
				} else {
					vec[i] = litFalse
				}
			}
			return b.ent, vec
		}
		return x.Name, append([]int(nil), e.existVars[x.Name]...)
	case *ast.RelNavExpr:
		baseEnt, vec := e.evalExpr(x.Base, env)
		switch x.Op {
		case ".":
			key := relKey{ent: baseEnt, rel: x.Field}
			mat := e.relVars[key]
			tgt := e.relTarget[key]
			sTgt := e.scopes[tgt]
			out := make([]int, sTgt)
			for j := 0; j < sTgt; j++ {
				terms := make([]int, 0, len(vec))
				for i, vi := range vec {
					terms = append(terms, e.cnf.mkAnd(vi, mat[i][j]))
				}
				out[j] = e.cnf.mkOr(terms...)
			}
			return tgt, out
		case ".~":
			key := e.findReverseRelKey(baseEnt, x.Field)
			mat := e.relVars[key]
			src := key.ent
			sSrc := e.scopes[src]
			out := make([]int, sSrc)
			for i := 0; i < sSrc; i++ {
				terms := make([]int, 0, len(vec))
				for j, vj := range vec {
					terms = append(terms, e.cnf.mkAnd(vj, mat[i][j]))
				}
				out[i] = e.cnf.mkOr(terms...)
			}
			return src, out
		case ".^":
			key := relKey{ent: baseEnt, rel: x.Field}
			mat := e.transitiveClosure(key)
			n := e.scopes[baseEnt]
			out := make([]int, n)
			for j := 0; j < n; j++ {
				terms := make([]int, 0, len(vec))
				for i, vi := range vec {
					terms = append(terms, e.cnf.mkAnd(vi, mat[i][j]))
				}
				out[j] = e.cnf.mkOr(terms...)
			}
			return baseEnt, out
		case ".*":
			key := relKey{ent: baseEnt, rel: x.Field}
			mat := e.reflTransitiveClosure(key)
			n := e.scopes[baseEnt]
			out := make([]int, n)
			for j := 0; j < n; j++ {
				terms := make([]int, 0, len(vec))
				for i, vi := range vec {
					terms = append(terms, e.cnf.mkAnd(vi, mat[i][j]))
				}
				out[j] = e.cnf.mkOr(terms...)
			}
			return baseEnt, out
		}
	case *ast.RelSetOpExpr:
		lt, lv := e.evalExpr(x.Left, env)
		_, rv := e.evalExpr(x.Right, env)
		out := make([]int, len(lv))
		for i := range lv {
			switch x.Op {
			case "|":
				out[i] = e.cnf.mkOr(lv[i], rv[i])
			case "&":
				out[i] = e.cnf.mkAnd(lv[i], rv[i])
			case "-":
				out[i] = e.cnf.mkAnd(lv[i], -rv[i])
			}
		}
		return lt, out
	}
	return "", nil
}

func (e *modelEncoder) evalFormula(f ast.RelFormula, env map[string]atomBinding) int {
	switch x := f.(type) {
	case *ast.RelQuantFormula:
		n := e.scopes[x.Entity]
		ex := e.existVars[x.Entity]
		terms := make([]int, 0, n)
		for i := 0; i < n; i++ {
			next := make(map[string]atomBinding, len(env)+1)
			for k, v := range env {
				next[k] = v
			}
			next[x.Var] = atomBinding{ent: x.Entity, idx: i}
			bodyLit := e.evalFormula(x.Body, next)
			if x.Kind == "forall" {
				terms = append(terms, e.cnf.mkImplies(ex[i], bodyLit))
			} else {
				terms = append(terms, e.cnf.mkAnd(ex[i], bodyLit))
			}
		}
		switch x.Kind {
		case "forall":
			return e.cnf.mkAnd(terms...)
		case "exists":
			return e.cnf.mkOr(terms...)
		case "no":
			return -e.cnf.mkOr(terms...)
		case "lone":
			var pairs []int
			for i := 0; i < len(terms); i++ {
				for j := i + 1; j < len(terms); j++ {
					pairs = append(pairs, -e.cnf.mkAnd(terms[i], terms[j]))
				}
			}
			return e.cnf.mkAnd(pairs...)
		case "one":
			atLeastOne := e.cnf.mkOr(terms...)
			var pairs []int
			pairs = append(pairs, atLeastOne)
			for i := 0; i < len(terms); i++ {
				for j := i + 1; j < len(terms); j++ {
					pairs = append(pairs, -e.cnf.mkAnd(terms[i], terms[j]))
				}
			}
			return e.cnf.mkAnd(pairs...)
		}
	case *ast.RelBinFormula:
		l := e.evalFormula(x.Left, env)
		r := e.evalFormula(x.Right, env)
		switch x.Op {
		case "and":
			return e.cnf.mkAnd(l, r)
		case "or":
			return e.cnf.mkOr(l, r)
		case "=>":
			return e.cnf.mkImplies(l, r)
		case "<=>":
			return e.cnf.mkIff(l, r)
		}
	case *ast.RelNotFormula:
		return -e.evalFormula(x.Inner, env)
	case *ast.RelAtomEqFormula:
		eq := env[x.Left].idx == env[x.Right].idx
		if x.Neg {
			eq = !eq
		}
		if eq {
			return litTrue
		}
		return litFalse
	case *ast.RelInFormula:
		b := env[x.Elem]
		_, vec := e.evalExpr(x.Set, env)
		lit := vec[b.idx]
		if x.Neg {
			return -lit
		}
		return lit
	case *ast.RelSubsetFormula:
		_, lv := e.evalExpr(x.Left, env)
		_, rv := e.evalExpr(x.Right, env)
		terms := make([]int, len(lv))
		for i := range lv {
			terms[i] = e.cnf.mkImplies(lv[i], rv[i])
		}
		return e.cnf.mkAnd(terms...)
	case *ast.RelEmptyFormula:
		_, vec := e.evalExpr(x.Set, env)
		any := e.cnf.mkOr(vec...)
		if x.NonEmpty {
			return any
		}
		return -any
	case *ast.RelCardFormula:
		_, vec := e.evalExpr(x.Set, env)
		switch x.Kind {
		case "no":
			return -e.cnf.mkOr(vec...)
		case "some":
			return e.cnf.mkOr(vec...)
		case "lone":
			var pairs []int
			for i := 0; i < len(vec); i++ {
				for j := i + 1; j < len(vec); j++ {
					pairs = append(pairs, -e.cnf.mkAnd(vec[i], vec[j]))
				}
			}
			return e.cnf.mkAnd(pairs...)
		case "one":
			parts := []int{e.cnf.mkOr(vec...)}
			for i := 0; i < len(vec); i++ {
				for j := i + 1; j < len(vec); j++ {
					parts = append(parts, -e.cnf.mkAnd(vec[i], vec[j]))
				}
			}
			return e.cnf.mkAnd(parts...)
		}
	case *ast.RelSetEqFormula:
		_, lv := e.evalExpr(x.Left, env)
		_, rv := e.evalExpr(x.Right, env)
		terms := make([]int, len(lv))
		for i := range lv {
			terms[i] = e.cnf.mkIff(lv[i], rv[i])
		}
		eq := e.cnf.mkAnd(terms...)
		if x.Neg {
			return -eq
		}
		return eq
	case *ast.RelPredFormula:
		return e.evalBuiltinPred(x)
	}
	return litTrue
}

func (e *modelEncoder) evalBuiltinPred(x *ast.RelPredFormula) int {
	key := relKey{ent: x.Entity, rel: x.Relation}
	mat := e.relVars[key]
	tgt := e.relTarget[key]
	sSrc := e.scopes[x.Entity]
	sTgt := e.scopes[tgt]
	exSrc := e.existVars[x.Entity]
	exTgt := e.existVars[tgt]

	var terms []int
	switch x.Pred {
	case "acyclic":
		tc := e.transitiveClosure(key)
		for i := 0; i < sSrc; i++ {
			terms = append(terms, -tc[i][i])
		}
	case "irreflexive":
		for i := 0; i < sSrc; i++ {
			terms = append(terms, -mat[i][i])
		}
	case "reflexive":
		for i := 0; i < sSrc; i++ {
			terms = append(terms, e.cnf.mkImplies(exSrc[i], mat[i][i]))
		}
	case "symmetric":
		for i := 0; i < sSrc; i++ {
			for j := 0; j < sSrc; j++ {
				if i != j {
					terms = append(terms, e.cnf.mkImplies(mat[i][j], mat[j][i]))
				}
			}
		}
	case "antisymmetric":
		for i := 0; i < sSrc; i++ {
			for j := i + 1; j < sSrc; j++ {
				terms = append(terms, e.cnf.mkOr(-mat[i][j], -mat[j][i]))
			}
		}
	case "transitive":
		for i := 0; i < sSrc; i++ {
			for k := 0; k < sSrc; k++ {
				for j := 0; j < sSrc; j++ {
					terms = append(terms, e.cnf.mkImplies(e.cnf.mkAnd(mat[i][k], mat[k][j]), mat[i][j]))
				}
			}
		}
	case "injective":
		for j := 0; j < sTgt; j++ {
			col := make([]int, sSrc)
			for i := 0; i < sSrc; i++ {
				col[i] = mat[i][j]
			}
			terms = append(terms, e.cnf.mkAtMost(col, 1))
		}
	case "surjective":
		for j := 0; j < sTgt; j++ {
			col := make([]int, sSrc)
			for i := 0; i < sSrc; i++ {
				col[i] = mat[i][j]
			}
			terms = append(terms, e.cnf.mkImplies(exTgt[j], e.cnf.mkOr(col...)))
		}
	case "functional":
		for i := 0; i < sSrc; i++ {
			terms = append(terms, e.cnf.mkAtMost(mat[i], 1))
		}
	case "total":
		for i := 0; i < sSrc; i++ {
			terms = append(terms, e.cnf.mkImplies(exSrc[i], e.cnf.mkOr(mat[i]...)))
		}
	}
	return e.cnf.mkAnd(terms...)
}

func (e *modelEncoder) witness(model []bool) (string, *Instance) {
	graph := &Instance{Entities: map[string][]string{}, Relations: map[string][]Edge{}}
	var parts []string
	for _, ent := range e.entities {
		atoms := []string{}
		for i, v := range e.existVars[ent] {
			if v < len(model) && model[v] {
				atoms = append(atoms, fmt.Sprintf("%s#%d", ent, i))
			}
		}
		graph.Entities[ent] = atoms
		parts = append(parts, fmt.Sprintf("%s={%s}", ent, strings.Join(atoms, ",")))
	}
	var keys []relKey
	for k := range e.relVars {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool {
		if keys[i].ent != keys[j].ent {
			return keys[i].ent < keys[j].ent
		}
		return keys[i].rel < keys[j].rel
	})
	for _, k := range keys {
		mat := e.relVars[k]
		tgt := e.relTarget[k]
		name := k.ent + "." + k.rel
		graph.Relations[name] = []Edge{}
		var edges []string
		for i := range mat {
			for j, v := range mat[i] {
				if v < len(model) && model[v] {
					edge := Edge{From: fmt.Sprintf("%s#%d", k.ent, i), To: fmt.Sprintf("%s#%d", tgt, j)}
					graph.Relations[name] = append(graph.Relations[name], edge)
					edges = append(edges, edge.From+"->"+edge.To)
				}
			}
		}
		parts = append(parts, fmt.Sprintf("%s.%s=[%s]", k.ent, k.rel, strings.Join(edges, ", ")))
	}
	return strings.Join(parts, "; "), graph
}

func verifyModel(info *sema.ProgramInfo, m *ast.ModelDecl) ModelReport {
	defaultScope := m.Scope
	if defaultScope <= 0 {
		defaultScope = sema.DefaultRelScope
	}
	mr := ModelReport{
		Name:  m.Name,
		Scope: defaultScope,
	}

	// 1. Non-vacuity / model consistency check (at least one entity has an atom).
	{
		enc := newModelEncoder(info, m)
		var anyAtom []int
		for _, ent := range enc.entities {
			if len(enc.existVars[ent]) > 0 {
				anyAtom = append(anyAtom, enc.existVars[ent][0])
			}
		}
		if len(anyAtom) == 0 {
			mr.Checks = append(mr.Checks, CheckResult{
				Name:    m.Name + ".satisfiable",
				Kind:    "satisfiable",
				Span:    m.Span,
				Status:  StatusFailed,
				Explain: "vacuous model: model references no entities, so no non-empty instance can exist",
			})
		} else {
			enc.cnf.addClause(anyAtom...)
			sat, model := smt.SolveCNF(enc.cnf.numVars, enc.cnf.clauses)
			if sat {
				text, graph := enc.witness(model)
				mr.Checks = append(mr.Checks, CheckResult{
					Name:    m.Name + ".satisfiable",
					Kind:    "satisfiable",
					Span:    m.Span,
					Status:  StatusProved,
					Explain: fmt.Sprintf("non-empty witness exists within scope %d", defaultScope),
					Witness: text, Graph: graph,
				})
			} else {
				mr.Checks = append(mr.Checks, CheckResult{
					Name:    m.Name + ".satisfiable",
					Kind:    "satisfiable",
					Span:    m.Span,
					Status:  StatusFailed,
					Explain: fmt.Sprintf("vacuous model: no non-empty instance satisfies facts and multiplicities within scope %d", defaultScope),
				})
			}
		}
	}

	// 2. Assertions: check facts && !assert for counterexample.
	for _, a := range m.Asserts {
		enc := newModelEncoder(info, m)
		lit := enc.evalFormula(a.Formula, map[string]atomBinding{})
		enc.cnf.addClause(-lit)
		sat, model := smt.SolveCNF(enc.cnf.numVars, enc.cnf.clauses)
		if !sat {
			mr.Checks = append(mr.Checks, CheckResult{
				Name:    m.Name + "." + a.Name,
				Kind:    "assert",
				Span:    a.Span,
				Status:  StatusProved,
				Explain: fmt.Sprintf("no counterexample within scope %d", defaultScope),
			})
		} else {
			text, graph := enc.witness(model)
			mr.Checks = append(mr.Checks, CheckResult{
				Name:    m.Name + "." + a.Name,
				Kind:    "assert",
				Span:    a.Span,
				Status:  StatusFailed,
				Explain: fmt.Sprintf("assertion violated within scope %d", defaultScope),
				Witness: text, Graph: graph,
			})
		}
	}

	// 3. Runs: check facts && run for witness instance.
	for _, r := range m.Runs {
		enc := newModelEncoder(info, m)
		lit := enc.evalFormula(r.Formula, map[string]atomBinding{})
		enc.cnf.addClause(lit)
		sat, model := smt.SolveCNF(enc.cnf.numVars, enc.cnf.clauses)
		if sat {
			text, graph := enc.witness(model)
			mr.Checks = append(mr.Checks, CheckResult{
				Name:    m.Name + "." + r.Name,
				Kind:    "run",
				Span:    r.Span,
				Status:  StatusProved,
				Explain: fmt.Sprintf("instance found within scope %d", defaultScope),
				Witness: text, Graph: graph,
			})
		} else {
			mr.Checks = append(mr.Checks, CheckResult{
				Name:    m.Name + "." + r.Name,
				Kind:    "run",
				Span:    r.Span,
				Status:  StatusFailed,
				Explain: fmt.Sprintf("no instance satisfies run predicate within scope %d", defaultScope),
			})
		}
	}

	return mr
}
