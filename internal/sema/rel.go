package sema

import (
	"fmt"

	"github.com/xiongnemo/anima/internal/ast"
)

const (
	DefaultRelScope = 4
	MaxRelScope     = 8
)

// RelationBounds parses a relation multiplicity string ("1", "0..1", "1..*",
// "n", "n..m", "0..m", "*") into inclusive lower and upper bounds (-1 means
// unbounded).
func RelationBounds(rel ast.RelationDecl) (int64, int64, error) {
	return relationBounds(rel)
}

func (c *checker) checkRelModels() error {
	for _, d := range c.info.Program.Decls {
		m, ok := d.(*ast.ModelDecl)
		if !ok {
			continue
		}
		if err := c.checkRelModel(m); err != nil {
			return err
		}
	}
	return nil
}

func (c *checker) checkRelModel(m *ast.ModelDecl) error {
	if m.HasScope && (m.Scope < 1 || m.Scope > MaxRelScope) {
		return fmt.Errorf("%s: model %s scope %d must be in 1..%d", m.Span, m.Name, m.Scope, MaxRelScope)
	}
	for ent, sc := range m.EntityScopes {
		if _, ok := c.info.Entities[ent]; !ok {
			return fmt.Errorf("%s: model %s scope references unknown entity %q", m.Span, m.Name, ent)
		}
		if sc < 1 || sc > MaxRelScope {
			return fmt.Errorf("%s: model %s scope for entity %s (%d) must be in 1..%d", m.Span, m.Name, ent, sc, MaxRelScope)
		}
	}
	for _, f := range m.Facts {
		if err := c.checkRelFormula(f.Formula, map[string]string{}); err != nil {
			return err
		}
	}
	seenAssert := map[string]bool{}
	for _, a := range m.Asserts {
		if seenAssert[a.Name] {
			return fmt.Errorf("%s: duplicate assert %q in model %s", a.Span, a.Name, m.Name)
		}
		seenAssert[a.Name] = true
		if err := c.checkRelFormula(a.Formula, map[string]string{}); err != nil {
			return err
		}
	}
	seenRun := map[string]bool{}
	for _, r := range m.Runs {
		if seenRun[r.Name] {
			return fmt.Errorf("%s: duplicate run %q in model %s", r.Span, r.Name, m.Name)
		}
		seenRun[r.Name] = true
		if err := c.checkRelFormula(r.Formula, map[string]string{}); err != nil {
			return err
		}
	}
	return nil
}

func (c *checker) lookupEntityRel(entName, relName string) (ast.RelationDecl, bool) {
	et, ok := c.info.Entities[entName]
	if !ok || et.Decl == nil {
		return ast.RelationDecl{}, false
	}
	for _, r := range et.Decl.Relations {
		if r.Name == relName {
			return r, true
		}
	}
	return ast.RelationDecl{}, false
}

func (c *checker) lookupReverseRel(targetEnt, relName string) (string, ast.RelationDecl, error) {
	var foundEnt string
	var foundRel ast.RelationDecl
	matches := 0
	for _, d := range c.info.Program.Decls {
		ed, ok := d.(*ast.EntityDecl)
		if !ok {
			continue
		}
		for _, r := range ed.Relations {
			if r.Name == relName && r.Target == targetEnt {
				foundEnt = ed.Name
				foundRel = r
				matches++
			}
		}
	}
	if matches == 0 {
		return "", ast.RelationDecl{}, fmt.Errorf("no relation %q targets entity %s", relName, targetEnt)
	}
	if matches > 1 {
		return "", ast.RelationDecl{}, fmt.Errorf("reverse navigation .~%s on entity %s is ambiguous (%d relations match)", relName, targetEnt, matches)
	}
	return foundEnt, foundRel, nil
}

func (c *checker) checkRelFormula(f ast.RelFormula, env map[string]string) error {
	switch x := f.(type) {
	case *ast.RelQuantFormula:
		if _, ok := c.info.Entities[x.Entity]; !ok {
			return fmt.Errorf("%s: quantifier %s references unknown entity %q", x.Span, x.Kind, x.Entity)
		}
		next := make(map[string]string, len(env)+1)
		for k, v := range env {
			next[k] = v
		}
		next[x.Var] = x.Entity
		return c.checkRelFormula(x.Body, next)
	case *ast.RelBinFormula:
		if err := c.checkRelFormula(x.Left, env); err != nil {
			return err
		}
		return c.checkRelFormula(x.Right, env)
	case *ast.RelNotFormula:
		return c.checkRelFormula(x.Inner, env)
	case *ast.RelAtomEqFormula:
		lt, ok := env[x.Left]
		if !ok {
			return fmt.Errorf("%s: unbound variable %q in relational equality", x.Span, x.Left)
		}
		rt, ok := env[x.Right]
		if !ok {
			return fmt.Errorf("%s: unbound variable %q in relational equality", x.Span, x.Right)
		}
		if lt != rt {
			return fmt.Errorf("%s: cannot compare %s (%s) and %s (%s) of different entities", x.Span, x.Left, lt, x.Right, rt)
		}
		return nil
	case *ast.RelInFormula:
		lt, ok := env[x.Elem]
		if !ok {
			return fmt.Errorf("%s: unbound variable %q on left of 'in'", x.Span, x.Elem)
		}
		rt, err := c.checkRelExpr(x.Set, env)
		if err != nil {
			return err
		}
		if lt != rt {
			return fmt.Errorf("%s: membership %s (%s) in set of %s has mismatched entities", x.Span, x.Elem, lt, rt)
		}
		return nil
	case *ast.RelSubsetFormula:
		lt, err := c.checkRelExpr(x.Left, env)
		if err != nil {
			return err
		}
		rt, err := c.checkRelExpr(x.Right, env)
		if err != nil {
			return err
		}
		if lt != rt {
			return fmt.Errorf("%s: subset compares sets of different entities (%s vs %s)", x.Span, lt, rt)
		}
		return nil
	case *ast.RelEmptyFormula:
		_, err := c.checkRelExpr(x.Set, env)
		return err
	case *ast.RelCardFormula:
		_, err := c.checkRelExpr(x.Set, env)
		return err
	case *ast.RelSetEqFormula:
		lt, err := c.checkRelExpr(x.Left, env)
		if err != nil {
			return err
		}
		rt, err := c.checkRelExpr(x.Right, env)
		if err != nil {
			return err
		}
		if lt != rt {
			return fmt.Errorf("%s: cannot compare sets of different entities (%s vs %s)", x.Span, lt, rt)
		}
		return nil
	case *ast.RelPredFormula:
		if _, ok := c.info.Entities[x.Entity]; !ok {
			return fmt.Errorf("%s: %s references unknown entity %q", x.Span, x.Pred, x.Entity)
		}
		rel, ok := c.lookupEntityRel(x.Entity, x.Relation)
		if !ok {
			return fmt.Errorf("%s: entity %s has no relation %q", x.Span, x.Entity, x.Relation)
		}
		switch x.Pred {
		case "acyclic", "irreflexive", "reflexive", "symmetric", "antisymmetric", "transitive":
			if rel.Target != x.Entity {
				return fmt.Errorf("%s: %s(%s.%s) requires a homogeneous relation (%s -> %s), got %s -> %s",
					x.Span, x.Pred, x.Entity, x.Relation, x.Entity, x.Entity, x.Entity, rel.Target)
			}
		case "injective", "surjective", "functional", "total":
			// valid for any relation
		default:
			return fmt.Errorf("%s: unknown relational predicate %q", x.Span, x.Pred)
		}
		return nil
	default:
		return fmt.Errorf("unsupported relational formula %T", f)
	}
}

func (c *checker) checkRelExpr(e ast.RelExpr, env map[string]string) (string, error) {
	switch x := e.(type) {
	case *ast.RelVarExpr:
		if ent, ok := env[x.Name]; ok {
			return ent, nil
		}
		if _, ok := c.info.Entities[x.Name]; ok {
			return x.Name, nil
		}
		return "", fmt.Errorf("%s: unknown relational variable or entity %q", x.Span, x.Name)
	case *ast.RelNavExpr:
		baseEnt, err := c.checkRelExpr(x.Base, env)
		if err != nil {
			return "", err
		}
		switch x.Op {
		case ".":
			rel, ok := c.lookupEntityRel(baseEnt, x.Field)
			if !ok {
				return "", fmt.Errorf("%s: entity %s has no relation %q", x.Span, baseEnt, x.Field)
			}
			return rel.Target, nil
		case ".~":
			srcEnt, _, err := c.lookupReverseRel(baseEnt, x.Field)
			if err != nil {
				return "", fmt.Errorf("%s: %v", x.Span, err)
			}
			return srcEnt, nil
		case ".^", ".*":
			rel, ok := c.lookupEntityRel(baseEnt, x.Field)
			if !ok {
				return "", fmt.Errorf("%s: entity %s has no relation %q", x.Span, baseEnt, x.Field)
			}
			if rel.Target != baseEnt {
				return "", fmt.Errorf("%s: closure %s%s requires homogeneous relation (%s -> %s), got %s -> %s",
					x.Span, x.Op, x.Field, baseEnt, baseEnt, baseEnt, rel.Target)
			}
			return baseEnt, nil
		default:
			return "", fmt.Errorf("%s: unsupported navigation op %q", x.Span, x.Op)
		}
	case *ast.RelSetOpExpr:
		lt, err := c.checkRelExpr(x.Left, env)
		if err != nil {
			return "", err
		}
		rt, err := c.checkRelExpr(x.Right, env)
		if err != nil {
			return "", err
		}
		if lt != rt {
			return "", fmt.Errorf("%s: set operator %q requires identical entity types, got %s and %s", x.Span, x.Op, lt, rt)
		}
		return lt, nil
	default:
		return "", fmt.Errorf("unsupported relational expression %T", e)
	}
}
