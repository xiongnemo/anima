package ast

// ModelDecl is a top-level Alloy-inspired bounded relational model block.
// It verifies structural properties over the program's declared entities and
// their `rel` associations up to a finite atom scope per entity.
type ModelDecl struct {
	Span         Span
	Name         string
	HasScope     bool
	Scope        int            // default atom bound per entity (0 means default 4)
	EntityScopes map[string]int // optional per-entity atom bounds
	Facts        []RelFact
	Asserts      []RelAssert
	Runs         []RelRun
}

func (*ModelDecl) declNode()       {}
func (d *ModelDecl) GetSpan() Span { return d.Span }

type RelFact struct {
	Span    Span
	Name    string // optional label
	Formula RelFormula
}

type RelAssert struct {
	Span    Span
	Name    string
	Formula RelFormula
}

type RelRun struct {
	Span    Span
	Name    string
	Formula RelFormula
}

// RelFormula is a first-order relational logic formula.
type RelFormula interface {
	relFormulaNode()
	GetSpan() Span
}

type RelQuantFormula struct {
	Span   Span
	Kind   string // "forall", "exists", "no", "one", "lone"
	Var    string
	Entity string
	Body   RelFormula
}

func (*RelQuantFormula) relFormulaNode() {}
func (f *RelQuantFormula) GetSpan() Span { return f.Span }

type RelBinFormula struct {
	Span  Span
	Op    string // "and", "or", "=>", "<=>"
	Left  RelFormula
	Right RelFormula
}

func (*RelBinFormula) relFormulaNode() {}
func (f *RelBinFormula) GetSpan() Span { return f.Span }

type RelNotFormula struct {
	Span  Span
	Inner RelFormula
}

func (*RelNotFormula) relFormulaNode() {}
func (f *RelNotFormula) GetSpan() Span { return f.Span }

type RelAtomEqFormula struct {
	Span  Span
	Left  string
	Right string
	Neg   bool // true for !=
}

func (*RelAtomEqFormula) relFormulaNode() {}
func (f *RelAtomEqFormula) GetSpan() Span { return f.Span }

type RelInFormula struct {
	Span Span
	Elem string // quantified atom variable
	Set  RelExpr
	Neg  bool // true for `not in`
}

func (*RelInFormula) relFormulaNode() {}
func (f *RelInFormula) GetSpan() Span { return f.Span }

type RelSubsetFormula struct {
	Span  Span
	Left  RelExpr
	Right RelExpr
}

func (*RelSubsetFormula) relFormulaNode() {}
func (f *RelSubsetFormula) GetSpan() Span { return f.Span }

type RelEmptyFormula struct {
	Span     Span
	Set      RelExpr
	NonEmpty bool // false for empty(...), true for nonempty(...)
}

func (*RelEmptyFormula) relFormulaNode() {}
func (f *RelEmptyFormula) GetSpan() Span { return f.Span }

// RelSetEqFormula checks set equality (==) or inequality (!=) between two relational expressions.
type RelSetEqFormula struct {
	Span  Span
	Left  RelExpr
	Right RelExpr
	Neg   bool
}

func (*RelSetEqFormula) relFormulaNode() {}
func (f *RelSetEqFormula) GetSpan() Span { return f.Span }

// RelCardFormula checks Alloy set multiplicity predicates: one(S), lone(S), some(S), no(S).
type RelCardFormula struct {
	Span Span
	Kind string // "one", "lone", "some", "no"
	Set  RelExpr
}

func (*RelCardFormula) relFormulaNode() {}
func (f *RelCardFormula) GetSpan() Span { return f.Span }

type RelPredFormula struct {
	Span     Span
	Pred     string // acyclic, irreflexive, reflexive, symmetric, antisymmetric, transitive, injective, surjective, functional, total
	Entity   string
	Relation string
}

func (*RelPredFormula) relFormulaNode() {}
func (f *RelPredFormula) GetSpan() Span { return f.Span }

// RelExpr is a set-valued relational navigation expression.
type RelExpr interface {
	relExprNode()
	GetSpan() Span
}

type RelVarExpr struct {
	Span Span
	Name string // quantified variable or entity name
}

func (*RelVarExpr) relExprNode()      {}
func (e *RelVarExpr) GetSpan() Span   { return e.Span }

type RelNavExpr struct {
	Span  Span
	Base  RelExpr
	Op    string // ".", ".~", ".^", ".*"
	Field string
}

func (*RelNavExpr) relExprNode()      {}
func (e *RelNavExpr) GetSpan() Span   { return e.Span }

type RelSetOpExpr struct {
	Span  Span
	Op    string // "|", "&", "-"
	Left  RelExpr
	Right RelExpr
}

func (*RelSetOpExpr) relExprNode()    {}
func (e *RelSetOpExpr) GetSpan() Span { return e.Span }
