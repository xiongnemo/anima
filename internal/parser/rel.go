package parser

import (
	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/lexer"
)

func (p *Parser) parseModelDecl() (*ast.ModelDecl, error) {
	start := p.advance() // "model"
	nameTok, err := p.expectIdent()
	if err != nil {
		return nil, err
	}
	if _, err := p.expect(lexer.TokColon); err != nil {
		return nil, err
	}
	if err := p.expectEndOfLine(); err != nil {
		return nil, err
	}
	if _, err := p.expect(lexer.TokIndent); err != nil {
		return nil, err
	}

	m := &ast.ModelDecl{
		Span:         start.Span,
		Name:         nameTok.Text,
		EntityScopes: map[string]int{},
	}

	p.skipNewlines()
	for !p.at(lexer.TokDedent) && !p.at(lexer.TokEOF) {
		switch {
		case p.atWord("scope"):
			p.advance()
			if p.at(lexer.TokInt) {
				tok := p.advance()
				m.HasScope = true
				m.Scope = int(tok.Int)
			} else {
				for {
					entTok, err := p.expectIdent()
					if err != nil {
						return nil, err
					}
					if _, err := p.expect(lexer.TokAssign); err != nil {
						return nil, err
					}
					nTok, err := p.expect(lexer.TokInt)
					if err != nil {
						return nil, err
					}
					m.EntityScopes[entTok.Text] = int(nTok.Int)
					if !p.match(lexer.TokComma) {
						break
					}
				}
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
		case p.atWord("fact"):
			ftok := p.advance()
			label := ""
			if p.at(lexer.TokIdent) && p.peek(1).Kind == lexer.TokColon {
				label = p.advance().Text
				p.advance() // ':'
			}
			f, err := p.parseRelFormula()
			if err != nil {
				return nil, err
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
			m.Facts = append(m.Facts, ast.RelFact{Span: ftok.Span, Name: label, Formula: f})
		case p.atWord("assert"):
			atok := p.advance()
			aName, err := p.expectIdent()
			if err != nil {
				return nil, err
			}
			if _, err := p.expect(lexer.TokColon); err != nil {
				return nil, err
			}
			f, err := p.parseRelFormula()
			if err != nil {
				return nil, err
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
			m.Asserts = append(m.Asserts, ast.RelAssert{Span: atok.Span, Name: aName.Text, Formula: f})
		case p.atWord("run"):
			rtok := p.advance()
			rName, err := p.expectIdent()
			if err != nil {
				return nil, err
			}
			if _, err := p.expect(lexer.TokColon); err != nil {
				return nil, err
			}
			f, err := p.parseRelFormula()
			if err != nil {
				return nil, err
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
			m.Runs = append(m.Runs, ast.RelRun{Span: rtok.Span, Name: rName.Text, Formula: f})
		default:
			return nil, p.errAt(p.cur(), "unexpected token %s in model %s (expected scope, fact, assert, or run)", p.cur(), m.Name)
		}
		p.skipNewlines()
	}
	if _, err := p.expect(lexer.TokDedent); err != nil {
		return nil, err
	}
	return m, nil
}

func (p *Parser) parseRelFormula() (ast.RelFormula, error) {
	return p.parseRelIff()
}

func (p *Parser) parseRelIff() (ast.RelFormula, error) {
	left, err := p.parseRelImplies()
	if err != nil {
		return nil, err
	}
	for {
		if p.atWord("iff") {
			tok := p.advance()
			right, err := p.parseRelImplies()
			if err != nil {
				return nil, err
			}
			left = &ast.RelBinFormula{Span: tok.Span, Op: "<=>", Left: left, Right: right}
		} else if p.at(lexer.TokLe) && p.peek(1).Kind == lexer.TokGt {
			tok := p.advance()
			p.advance()
			right, err := p.parseRelImplies()
			if err != nil {
				return nil, err
			}
			left = &ast.RelBinFormula{Span: tok.Span, Op: "<=>", Left: left, Right: right}
		} else {
			break
		}
	}
	return left, nil
}

func (p *Parser) parseRelImplies() (ast.RelFormula, error) {
	left, err := p.parseRelOr()
	if err != nil {
		return nil, err
	}
	if p.at(lexer.TokFatArrow) {
		tok := p.advance()
		right, err := p.parseRelImplies()
		if err != nil {
			return nil, err
		}
		return &ast.RelBinFormula{Span: tok.Span, Op: "=>", Left: left, Right: right}, nil
	}
	return left, nil
}

func (p *Parser) parseRelOr() (ast.RelFormula, error) {
	left, err := p.parseRelAnd()
	if err != nil {
		return nil, err
	}
	for p.at(lexer.TokOr) {
		tok := p.advance()
		right, err := p.parseRelAnd()
		if err != nil {
			return nil, err
		}
		left = &ast.RelBinFormula{Span: tok.Span, Op: "or", Left: left, Right: right}
	}
	return left, nil
}

func (p *Parser) parseRelAnd() (ast.RelFormula, error) {
	left, err := p.parseRelNot()
	if err != nil {
		return nil, err
	}
	for p.at(lexer.TokAnd) {
		tok := p.advance()
		right, err := p.parseRelNot()
		if err != nil {
			return nil, err
		}
		left = &ast.RelBinFormula{Span: tok.Span, Op: "and", Left: left, Right: right}
	}
	return left, nil
}

func (p *Parser) parseRelNot() (ast.RelFormula, error) {
	if p.at(lexer.TokNot) {
		tok := p.advance()
		inner, err := p.parseRelNot()
		if err != nil {
			return nil, err
		}
		return &ast.RelNotFormula{Span: tok.Span, Inner: inner}, nil
	}
	return p.parseRelAtom()
}

var relBuiltinPreds = map[string]bool{
	"acyclic":       true,
	"irreflexive":   true,
	"reflexive":     true,
	"symmetric":     true,
	"antisymmetric": true,
	"transitive":    true,
	"injective":     true,
	"surjective":    true,
	"functional":    true,
	"total":         true,
}

func (p *Parser) isRelQuantifierStart() bool {
	if !(p.atWord("forall") || p.atWord("all") || p.atWord("exists") || p.atWord("some") ||
		p.atWord("no") || p.atWord("one") || p.atWord("lone")) {
		return false
	}
	if p.peek(1).Kind != lexer.TokIdent {
		return false
	}
	next2 := p.peek(2).Kind
	return next2 == lexer.TokColon || next2 == lexer.TokComma
}

func (p *Parser) parseRelAtom() (ast.RelFormula, error) {
	// Quantifiers: forall/all, exists/some, no, one, lone x[, y...]: Entity => formula
	if p.isRelQuantifierStart() {
		qtok := p.advance()
		kind := qtok.Text
		switch kind {
		case "all":
			kind = "forall"
		case "some":
			kind = "exists"
		}
		vTok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		vars := []string{vTok.Text}
		for p.match(lexer.TokComma) {
			if kind == "one" || kind == "lone" {
				return nil, p.errAt(qtok, "quantifier %q supports a single variable; nest quantifiers for multiple variables", kind)
			}
			nv, err := p.expectIdent()
			if err != nil {
				return nil, err
			}
			vars = append(vars, nv.Text)
		}
		if _, err := p.expect(lexer.TokColon); err != nil {
			return nil, err
		}
		eTok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokFatArrow); err != nil {
			return nil, err
		}
		body, err := p.parseRelFormula()
		if err != nil {
			return nil, err
		}
		// Desugar multi-variable quantifiers right-to-left.
		// `no x, y: E => F` means `forall x: E => no y: E => F`.
		res := body
		for i := len(vars) - 1; i >= 0; i-- {
			k := kind
			if kind == "no" && i < len(vars)-1 {
				k = "forall"
			}
			res = &ast.RelQuantFormula{
				Span:   qtok.Span,
				Kind:   k,
				Var:    vars[i],
				Entity: eTok.Text,
				Body:   res,
			}
		}
		return res, nil
	}

	// Parenthesized formula: ( ... ) — save/backtrack if it is actually a
	// parenthesized set expression like `(a.r | b.r) subset T`.
	if p.at(lexer.TokLParen) {
		saved := p.pos
		p.advance()
		f, err := p.parseRelFormula()
		if err == nil && p.match(lexer.TokRParen) &&
			!p.atWord("subset") && !p.at(lexer.TokEq) && !p.at(lexer.TokNeq) && !p.at(lexer.TokDot) && !p.at(lexer.TokBar) && !p.at(lexer.TokAmp) && !p.at(lexer.TokMinus) {
			return f, nil
		}
		p.pos = saved
	}

	// Built-in relational predicates: acyclic(Entity.rel), etc.
	if p.at(lexer.TokIdent) && relBuiltinPreds[p.cur().Text] && p.peek(1).Kind == lexer.TokLParen {
		ptok := p.advance()
		p.advance() // '('
		eTok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokDot); err != nil {
			return nil, err
		}
		rTok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokRParen); err != nil {
			return nil, err
		}
		return &ast.RelPredFormula{
			Span:     ptok.Span,
			Pred:     ptok.Text,
			Entity:   eTok.Text,
			Relation: rTok.Text,
		}, nil
	}

	// Alloy cardinality predicates: one(expr), lone(expr), some(expr), no(expr)
	if (p.atWord("one") || p.atWord("lone") || p.atWord("some") || p.atWord("no")) && p.peek(1).Kind == lexer.TokLParen {
		ctok := p.advance()
		p.advance() // '('
		setExpr, err := p.parseRelExpr()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokRParen); err != nil {
			return nil, err
		}
		return &ast.RelCardFormula{
			Span: ctok.Span,
			Kind: ctok.Text,
			Set:  setExpr,
		}, nil
	}

	// empty(expr) / nonempty(expr)
	if (p.atWord("empty") || p.atWord("nonempty")) && p.peek(1).Kind == lexer.TokLParen {
		etok := p.advance()
		p.advance() // '('
		setExpr, err := p.parseRelExpr()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokRParen); err != nil {
			return nil, err
		}
		return &ast.RelEmptyFormula{
			Span:     etok.Span,
			Set:      setExpr,
			NonEmpty: etok.Text == "nonempty",
		}, nil
	}

	// Otherwise parse a relational expression, followed by ==, !=, in, not in, or subset.
	leftExpr, err := p.parseRelExpr()
	if err != nil {
		return nil, err
	}
	if p.at(lexer.TokEq) || p.at(lexer.TokNeq) {
		opTok := p.advance()
		rhs, err := p.parseRelExpr()
		if err != nil {
			return nil, err
		}
		return &ast.RelSetEqFormula{
			Span:  opTok.Span,
			Left:  leftExpr,
			Right: rhs,
			Neg:   opTok.Kind == lexer.TokNeq,
		}, nil
	}
	if p.at(lexer.TokIn) {
		inTok := p.advance()
		lv, ok := leftExpr.(*ast.RelVarExpr)
		if !ok {
			return nil, p.errAt(inTok, "left side of 'in' must be a quantified variable")
		}
		rhs, err := p.parseRelExpr()
		if err != nil {
			return nil, err
		}
		return &ast.RelInFormula{Span: inTok.Span, Elem: lv.Name, Set: rhs, Neg: false}, nil
	}
	if p.at(lexer.TokNot) && p.peek(1).Kind == lexer.TokIn {
		notTok := p.advance()
		p.advance() // 'in'
		lv, ok := leftExpr.(*ast.RelVarExpr)
		if !ok {
			return nil, p.errAt(notTok, "left side of 'not in' must be a quantified variable")
		}
		rhs, err := p.parseRelExpr()
		if err != nil {
			return nil, err
		}
		return &ast.RelInFormula{Span: notTok.Span, Elem: lv.Name, Set: rhs, Neg: true}, nil
	}
	if p.atWord("subset") {
		st := p.advance()
		rhs, err := p.parseRelExpr()
		if err != nil {
			return nil, err
		}
		return &ast.RelSubsetFormula{Span: st.Span, Left: leftExpr, Right: rhs}, nil
	}
	return nil, p.errAt(p.cur(), "expected 'in', 'not in', 'subset', '==', or '!=' in relational formula, got %s", p.cur())
}

func (p *Parser) parseRelExpr() (ast.RelExpr, error) {
	return p.parseRelSetUnion()
}

func (p *Parser) parseRelSetUnion() (ast.RelExpr, error) {
	left, err := p.parseRelSetInter()
	if err != nil {
		return nil, err
	}
	for p.at(lexer.TokBar) || p.at(lexer.TokMinus) {
		tok := p.advance()
		right, err := p.parseRelSetInter()
		if err != nil {
			return nil, err
		}
		left = &ast.RelSetOpExpr{Span: tok.Span, Op: tok.Text, Left: left, Right: right}
	}
	return left, nil
}

func (p *Parser) parseRelSetInter() (ast.RelExpr, error) {
	left, err := p.parseRelNav()
	if err != nil {
		return nil, err
	}
	for p.at(lexer.TokAmp) {
		tok := p.advance()
		right, err := p.parseRelNav()
		if err != nil {
			return nil, err
		}
		left = &ast.RelSetOpExpr{Span: tok.Span, Op: "&", Left: left, Right: right}
	}
	return left, nil
}

func (p *Parser) parseRelNav() (ast.RelExpr, error) {
	var base ast.RelExpr
	if p.at(lexer.TokLParen) {
		p.advance()
		inner, err := p.parseRelExpr()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokRParen); err != nil {
			return nil, err
		}
		base = inner
	} else {
		idTok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		base = &ast.RelVarExpr{Span: idTok.Span, Name: idTok.Text}
	}
	for p.at(lexer.TokDot) {
		dotTok := p.advance()
		op := "."
		switch {
		case p.match(lexer.TokTilde):
			op = ".~"
		case p.match(lexer.TokCaret):
			op = ".^"
		case p.match(lexer.TokStar):
			op = ".*"
		}
		fTok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		base = &ast.RelNavExpr{Span: dotTok.Span, Base: base, Op: op, Field: fTok.Text}
	}
	return base, nil
}
