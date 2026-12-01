package parser

import (
	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/lexer"
)

func (p *Parser) parseProtocolDecl() (*ast.ProtocolDecl, error) {
	start := p.advance() // "protocol"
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

	proto := &ast.ProtocolDecl{
		Span: start.Span,
		Name: nameTok.Text,
	}

	p.skipNewlines()
	for !p.at(lexer.TokDedent) && !p.at(lexer.TokEOF) {
		switch {
		case p.atWord("role"):
			role, err := p.parseProtocolRole()
			if err != nil {
				return nil, err
			}
			proto.Roles = append(proto.Roles, role)
		case p.atWord("message"):
			msg, err := p.parseProtocolMessage()
			if err != nil {
				return nil, err
			}
			proto.Messages = append(proto.Messages, msg)
		case p.atWord("network"):
			netCfg, err := p.parseProtocolNetwork()
			if err != nil {
				return nil, err
			}
			proto.Network = netCfg
		case p.atWord("max_inflight"):
			p.advance()
			if _, err := p.expect(lexer.TokColon); err != nil {
				return nil, err
			}
			nTok, err := p.expect(lexer.TokInt)
			if err != nil {
				return nil, err
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
			proto.HasMaxInflight = true
			proto.MaxInflight = int(nTok.Int)
		case p.atWord("max_crashes"):
			p.advance()
			if _, err := p.expect(lexer.TokColon); err != nil {
				return nil, err
			}
			nTok, err := p.expect(lexer.TokInt)
			if err != nil {
				return nil, err
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
			proto.HasMaxCrashes = true
			proto.MaxCrashes = int(nTok.Int)
		case p.atWord("bound"):
			p.advance()
			if _, err := p.expect(lexer.TokColon); err != nil {
				return nil, err
			}
			nTok, err := p.expect(lexer.TokInt)
			if err != nil {
				return nil, err
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
			proto.HasBound = true
			proto.Bound = int(nTok.Int)
		case p.atWord("max_states"):
			p.advance()
			if _, err := p.expect(lexer.TokColon); err != nil {
				return nil, err
			}
			nTok, err := p.expect(lexer.TokInt)
			if err != nil {
				return nil, err
			}
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
			proto.HasMaxStates = true
			proto.MaxStates = int(nTok.Int)
		case p.atWord("action"):
			act, err := p.parseProtocolAction()
			if err != nil {
				return nil, err
			}
			proto.Actions = append(proto.Actions, act)
		case p.atWord("invariant"):
			inv, err := p.parseProtocolInvariant()
			if err != nil {
				return nil, err
			}
			proto.Invariants = append(proto.Invariants, inv)
		case p.atWord("reachable"):
			rc, err := p.parseProtocolReachable()
			if err != nil {
				return nil, err
			}
			proto.Reachables = append(proto.Reachables, rc)
		default:
			return nil, p.errAt(p.cur(), "unexpected token %s in protocol %s", p.cur(), proto.Name)
		}
		p.skipNewlines()
	}
	if _, err := p.expect(lexer.TokDedent); err != nil {
		return nil, err
	}
	return proto, nil
}

func (p *Parser) parseProtocolRole() (ast.ProtocolRole, error) {
	start := p.advance() // "role"
	nameTok, err := p.expectIdent()
	if err != nil {
		return ast.ProtocolRole{}, err
	}
	if _, err := p.expect(lexer.TokLParen); err != nil {
		return ast.ProtocolRole{}, err
	}
	countTok, err := p.expect(lexer.TokInt)
	if err != nil {
		return ast.ProtocolRole{}, err
	}
	if _, err := p.expect(lexer.TokRParen); err != nil {
		return ast.ProtocolRole{}, err
	}
	if _, err := p.expect(lexer.TokColon); err != nil {
		return ast.ProtocolRole{}, err
	}
	if err := p.expectEndOfLine(); err != nil {
		return ast.ProtocolRole{}, err
	}
	if _, err := p.expect(lexer.TokIndent); err != nil {
		return ast.ProtocolRole{}, err
	}

	role := ast.ProtocolRole{
		Span:  start.Span,
		Name:  nameTok.Text,
		Count: int(countTok.Int),
	}
	p.skipNewlines()
	for !p.at(lexer.TokDedent) && !p.at(lexer.TokEOF) {
		if !p.atWord("state") {
			return ast.ProtocolRole{}, p.errAt(p.cur(), "expected 'state' declaration in role %s, got %s", role.Name, p.cur())
		}
		stTok := p.advance()
		vName, err := p.expectIdent()
		if err != nil {
			return ast.ProtocolRole{}, err
		}
		if _, err := p.expect(lexer.TokColon); err != nil {
			return ast.ProtocolRole{}, err
		}
		tr, err := p.parseTypeExpr()
		if err != nil {
			return ast.ProtocolRole{}, err
		}
		if _, err := p.expect(lexer.TokAssign); err != nil {
			return ast.ProtocolRole{}, err
		}
		initExpr, err := p.parseExpr()
		if err != nil {
			return ast.ProtocolRole{}, err
		}
		if err := p.expectEndOfLine(); err != nil {
			return ast.ProtocolRole{}, err
		}
		role.States = append(role.States, ast.ProtocolStateVar{
			Span: stTok.Span,
			Name: vName.Text,
			Type: tr,
			Init: initExpr,
		})
		p.skipNewlines()
	}
	if _, err := p.expect(lexer.TokDedent); err != nil {
		return ast.ProtocolRole{}, err
	}
	return role, nil
}

func (p *Parser) parseProtocolMessage() (ast.ProtocolMessage, error) {
	start := p.advance() // "message"
	nameTok, err := p.expectIdent()
	if err != nil {
		return ast.ProtocolMessage{}, err
	}
	msg := ast.ProtocolMessage{
		Span: start.Span,
		Name: nameTok.Text,
	}
	if p.match(lexer.TokLParen) {
		if !p.at(lexer.TokRParen) {
			for {
				fName, err := p.expectIdent()
				if err != nil {
					return ast.ProtocolMessage{}, err
				}
				if _, err := p.expect(lexer.TokColon); err != nil {
					return ast.ProtocolMessage{}, err
				}
				tr, err := p.parseTypeExpr()
				if err != nil {
					return ast.ProtocolMessage{}, err
				}
				msg.Fields = append(msg.Fields, ast.ProtocolField{
					Span: fName.Span,
					Name: fName.Text,
					Type: tr,
				})
				if !p.match(lexer.TokComma) {
					break
				}
			}
		}
		if _, err := p.expect(lexer.TokRParen); err != nil {
			return ast.ProtocolMessage{}, err
		}
	}
	if err := p.expectEndOfLine(); err != nil {
		return ast.ProtocolMessage{}, err
	}
	return msg, nil
}

func (p *Parser) parseProtocolNetwork() (ast.ProtocolNetwork, error) {
	p.advance() // "network"
	if _, err := p.expect(lexer.TokColon); err != nil {
		return ast.ProtocolNetwork{}, err
	}
	cfg := ast.ProtocolNetwork{Specified: true}
	for {
		tok, err := p.expectIdent()
		if err != nil {
			return ast.ProtocolNetwork{}, err
		}
		switch tok.Text {
		case "async":
			cfg.Async = true
		case "fifo":
			cfg.FIFO = true
		case "drop":
			cfg.Drop = true
		case "duplicate":
			cfg.Duplicate = true
		case "reorder":
			cfg.Reorder = true
			cfg.Async = true
		case "crash":
			cfg.Crash = true
		case "partition":
			cfg.Partition = true
		default:
			return ast.ProtocolNetwork{}, p.errAt(tok, "unknown network fault option %q (expected async, fifo, drop, duplicate, reorder, crash, or partition)", tok.Text)
		}
		if !p.match(lexer.TokComma) {
			break
		}
	}
	if !cfg.FIFO {
		cfg.Async = true
	}
	if err := p.expectEndOfLine(); err != nil {
		return ast.ProtocolNetwork{}, err
	}
	return cfg, nil
}

func (p *Parser) parseProtocolAction() (ast.ProtocolAction, error) {
	start := p.advance() // "action"
	roleTok, err := p.expectIdent()
	if err != nil {
		return ast.ProtocolAction{}, err
	}
	if _, err := p.expect(lexer.TokDot); err != nil {
		return ast.ProtocolAction{}, err
	}
	actTok, err := p.expectIdent()
	if err != nil {
		return ast.ProtocolAction{}, err
	}
	selfVar := "self"
	if p.match(lexer.TokLParen) {
		if !p.at(lexer.TokRParen) {
			svTok, err := p.expectIdent()
			if err != nil {
				return ast.ProtocolAction{}, err
			}
			selfVar = svTok.Text
		}
		if _, err := p.expect(lexer.TokRParen); err != nil {
			return ast.ProtocolAction{}, err
		}
	}

	act := ast.ProtocolAction{
		Span:    start.Span,
		Role:    roleTok.Text,
		Name:    actTok.Text,
		SelfVar: selfVar,
	}

	if p.matchWord("on") {
		if !p.matchWord("recv") {
			return ast.ProtocolAction{}, p.errAt(p.cur(), "expected 'recv' after 'on' in action %s.%s", act.Role, act.Name)
		}
		msgTok, err := p.expectIdent()
		if err != nil {
			return ast.ProtocolAction{}, err
		}
		act.RecvMsg = msgTok.Text
		if p.match(lexer.TokLParen) {
			if !p.at(lexer.TokRParen) {
				for {
					pTok, err := p.expectIdent()
					if err != nil {
						return ast.ProtocolAction{}, err
					}
					act.RecvParams = append(act.RecvParams, pTok.Text)
					if !p.match(lexer.TokComma) {
						break
					}
				}
			}
			if _, err := p.expect(lexer.TokRParen); err != nil {
				return ast.ProtocolAction{}, err
			}
		}
	}

	if _, err := p.expect(lexer.TokColon); err != nil {
		return ast.ProtocolAction{}, err
	}
	if err := p.expectEndOfLine(); err != nil {
		return ast.ProtocolAction{}, err
	}
	if _, err := p.expect(lexer.TokIndent); err != nil {
		return ast.ProtocolAction{}, err
	}

	p.skipNewlines()
	if p.matchWord("when") {
		guard, err := p.parseExpr()
		if err != nil {
			return ast.ProtocolAction{}, err
		}
		act.Guard = guard
		if err := p.expectEndOfLine(); err != nil {
			return ast.ProtocolAction{}, err
		}
		p.skipNewlines()
	}

	stmts, err := p.parseProtocolStmts(selfVar)
	if err != nil {
		return ast.ProtocolAction{}, err
	}
	act.Body = stmts
	if _, err := p.expect(lexer.TokDedent); err != nil {
		return ast.ProtocolAction{}, err
	}
	return act, nil
}

func (p *Parser) parseProtocolStmts(selfVar string) ([]ast.ProtocolStmt, error) {
	var stmts []ast.ProtocolStmt
	p.skipNewlines()
	for !p.at(lexer.TokDedent) && !p.at(lexer.TokEOF) {
		st, err := p.parseProtocolStmt(selfVar)
		if err != nil {
			return nil, err
		}
		stmts = append(stmts, st)
		p.skipNewlines()
	}
	return stmts, nil
}

func (p *Parser) parseProtocolStmt(selfVar string) (ast.ProtocolStmt, error) {
	switch {
	case p.at(lexer.TokIf):
		return p.parseProtocolIf(selfVar)
	case p.atWord("send"):
		return p.parseProtocolSend(false, false)
	case p.atWord("broadcast"):
		return p.parseProtocolSend(true, false)
	case p.atWord("broadcast_others"):
		return p.parseProtocolSend(true, true)
	default:
		// self.field = expr
		tok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		if tok.Text != selfVar {
			return nil, p.errAt(tok, "protocol action statement must assign to %s.<field>, send, broadcast, or if (got %q)", selfVar, tok.Text)
		}
		if _, err := p.expect(lexer.TokDot); err != nil {
			return nil, err
		}
		fTok, err := p.expectIdent()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokAssign); err != nil {
			return nil, err
		}
		val, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if err := p.expectEndOfLine(); err != nil {
			return nil, err
		}
		return &ast.ProtocolAssignStmt{
			Span:  tok.Span,
			Field: fTok.Text,
			Value: val,
		}, nil
	}
}

func (p *Parser) parseProtocolIf(selfVar string) (*ast.ProtocolIfStmt, error) {
	start := p.advance() // "if" or "elif"
	cond, err := p.parseExpr()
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
	thenBody, err := p.parseProtocolStmts(selfVar)
	if err != nil {
		return nil, err
	}
	if _, err := p.expect(lexer.TokDedent); err != nil {
		return nil, err
	}
	stmt := &ast.ProtocolIfStmt{
		Span: start.Span,
		Cond: cond,
		Then: thenBody,
	}
	p.skipNewlines()
	if p.at(lexer.TokElif) {
		elifStmt, err := p.parseProtocolIf(selfVar)
		if err != nil {
			return nil, err
		}
		stmt.Else = []ast.ProtocolStmt{elifStmt}
	} else if p.match(lexer.TokElse) {
		if _, err := p.expect(lexer.TokColon); err != nil {
			return nil, err
		}
		if err := p.expectEndOfLine(); err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokIndent); err != nil {
			return nil, err
		}
		elseBody, err := p.parseProtocolStmts(selfVar)
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokDedent); err != nil {
			return nil, err
		}
		stmt.Else = elseBody
	}
	return stmt, nil
}

func (p *Parser) parseProtocolSend(broadcast, excludeSelf bool) (*ast.ProtocolSendStmt, error) {
	start := p.advance() // send / broadcast / broadcast_others
	roleTok, err := p.expectIdent()
	if err != nil {
		return nil, err
	}
	var targetIdx ast.Expr
	if !broadcast {
		if _, err := p.expect(lexer.TokLBracket); err != nil {
			return nil, err
		}
		targetIdx, err = p.parseExpr()
		if err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokRBracket); err != nil {
			return nil, err
		}
	}
	if _, err := p.expect(lexer.TokColon); err != nil {
		return nil, err
	}
	msgTok, err := p.expectIdent()
	if err != nil {
		return nil, err
	}
	var args []ast.ProtocolMsgArg
	if p.match(lexer.TokLParen) {
		if !p.at(lexer.TokRParen) {
			for {
				argSpan := p.cur().Span
				argName := ""
				if p.at(lexer.TokIdent) && p.peek(1).Kind == lexer.TokAssign {
					argName = p.advance().Text
					p.advance() // '='
				}
				val, err := p.parseExpr()
				if err != nil {
					return nil, err
				}
				args = append(args, ast.ProtocolMsgArg{
					Span:  argSpan,
					Name:  argName,
					Value: val,
				})
				if !p.match(lexer.TokComma) {
					break
				}
			}
		}
		if _, err := p.expect(lexer.TokRParen); err != nil {
			return nil, err
		}
	}
	if err := p.expectEndOfLine(); err != nil {
		return nil, err
	}
	return &ast.ProtocolSendStmt{
		Span:        start.Span,
		Broadcast:   broadcast,
		ExcludeSelf: excludeSelf,
		TargetRole:  roleTok.Text,
		TargetIndex: targetIdx,
		MsgName:     msgTok.Text,
		Args:        args,
	}, nil
}

func (p *Parser) parseProtocolInvariant() (ast.ProtocolInvariant, error) {
	start := p.advance() // "invariant"
	nameTok, err := p.expectIdent()
	if err != nil {
		return ast.ProtocolInvariant{}, err
	}
	if _, err := p.expect(lexer.TokColon); err != nil {
		return ast.ProtocolInvariant{}, err
	}
	f, err := p.parseProtocolBlockOrInlineFormula()
	if err != nil {
		return ast.ProtocolInvariant{}, err
	}
	return ast.ProtocolInvariant{
		Span:    start.Span,
		Name:    nameTok.Text,
		Formula: f,
	}, nil
}

func (p *Parser) parseProtocolReachable() (ast.ProtocolReachable, error) {
	start := p.advance() // "reachable"
	nameTok, err := p.expectIdent()
	if err != nil {
		return ast.ProtocolReachable{}, err
	}
	if _, err := p.expect(lexer.TokColon); err != nil {
		return ast.ProtocolReachable{}, err
	}
	f, err := p.parseProtocolBlockOrInlineFormula()
	if err != nil {
		return ast.ProtocolReachable{}, err
	}
	return ast.ProtocolReachable{
		Span:    start.Span,
		Name:    nameTok.Text,
		Formula: f,
	}, nil
}

func (p *Parser) parseProtocolBlockOrInlineFormula() (ast.ProtocolFormula, error) {
	if p.at(lexer.TokNewline) {
		if err := p.expectEndOfLine(); err != nil {
			return nil, err
		}
		if _, err := p.expect(lexer.TokIndent); err != nil {
			return nil, err
		}
		p.skipNewlines()
		f, err := p.parseProtocolFormula()
		if err != nil {
			return nil, err
		}
		if !p.at(lexer.TokDedent) {
			if err := p.expectEndOfLine(); err != nil {
				return nil, err
			}
		}
		p.skipNewlines()
		if _, err := p.expect(lexer.TokDedent); err != nil {
			return nil, err
		}
		return f, nil
	}
	f, err := p.parseProtocolFormula()
	if err != nil {
		return nil, err
	}
	if !p.at(lexer.TokDedent) && !p.at(lexer.TokEOF) {
		if err := p.expectEndOfLine(); err != nil {
			return nil, err
		}
	}
	return f, nil
}

func (p *Parser) parseProtocolFormula() (ast.ProtocolFormula, error) {
	return p.parseProtocolIff()
}

func (p *Parser) parseProtocolIff() (ast.ProtocolFormula, error) {
	left, err := p.parseProtocolImplies()
	if err != nil {
		return nil, err
	}
	for {
		if p.atWord("iff") {
			tok := p.advance()
			right, err := p.parseProtocolImplies()
			if err != nil {
				return nil, err
			}
			left = &ast.ProtocolBinFormula{Span: tok.Span, Op: "<=>", Left: left, Right: right}
		} else if p.at(lexer.TokLe) && p.peek(1).Kind == lexer.TokGt {
			tok := p.advance()
			p.advance()
			right, err := p.parseProtocolImplies()
			if err != nil {
				return nil, err
			}
			left = &ast.ProtocolBinFormula{Span: tok.Span, Op: "<=>", Left: left, Right: right}
		} else {
			break
		}
	}
	return left, nil
}

func (p *Parser) parseProtocolImplies() (ast.ProtocolFormula, error) {
	left, err := p.parseProtocolOr()
	if err != nil {
		return nil, err
	}
	if p.at(lexer.TokFatArrow) || p.at(lexer.TokImplies) {
		tok := p.advance()
		right, err := p.parseProtocolImplies()
		if err != nil {
			return nil, err
		}
		return &ast.ProtocolBinFormula{Span: tok.Span, Op: "=>", Left: left, Right: right}, nil
	}
	return left, nil
}

func (p *Parser) parseProtocolOr() (ast.ProtocolFormula, error) {
	left, err := p.parseProtocolAnd()
	if err != nil {
		return nil, err
	}
	for p.at(lexer.TokOr) {
		tok := p.advance()
		right, err := p.parseProtocolAnd()
		if err != nil {
			return nil, err
		}
		left = &ast.ProtocolBinFormula{Span: tok.Span, Op: "or", Left: left, Right: right}
	}
	return left, nil
}

func (p *Parser) parseProtocolAnd() (ast.ProtocolFormula, error) {
	left, err := p.parseProtocolNot()
	if err != nil {
		return nil, err
	}
	for p.at(lexer.TokAnd) {
		tok := p.advance()
		right, err := p.parseProtocolNot()
		if err != nil {
			return nil, err
		}
		left = &ast.ProtocolBinFormula{Span: tok.Span, Op: "and", Left: left, Right: right}
	}
	return left, nil
}

func (p *Parser) parseProtocolNot() (ast.ProtocolFormula, error) {
	if p.at(lexer.TokNot) {
		tok := p.advance()
		inner, err := p.parseProtocolNot()
		if err != nil {
			return nil, err
		}
		return &ast.ProtocolNotFormula{Span: tok.Span, Inner: inner}, nil
	}
	return p.parseProtocolAtom()
}

func isProtocolExprContinuation(k lexer.TokenKind) bool {
	switch k {
	case lexer.TokPlus, lexer.TokMinus, lexer.TokStar, lexer.TokSlash, lexer.TokPercent,
		lexer.TokAmp, lexer.TokPipe, lexer.TokCaret, lexer.TokShl, lexer.TokShr,
		lexer.TokEq, lexer.TokNeq, lexer.TokLt, lexer.TokLe, lexer.TokGt, lexer.TokGe,
		lexer.TokDot, lexer.TokLBracket:
		return true
	}
	return false
}

func (p *Parser) parseProtocolAtom() (ast.ProtocolFormula, error) {
	if p.atWord("forall") || p.atWord("exists") {
		qtok := p.advance()
		var bindings []ast.ProtocolBinding
		for {
			vTok, err := p.expectIdent()
			if err != nil {
				return nil, err
			}
			if _, err := p.expect(lexer.TokIn); err != nil {
				return nil, err
			}
			rTok, err := p.expectIdent()
			if err != nil {
				return nil, err
			}
			bindings = append(bindings, ast.ProtocolBinding{Var: vTok.Text, Role: rTok.Text})
			if !p.match(lexer.TokComma) {
				break
			}
		}
		if _, err := p.expect(lexer.TokColon); err != nil {
			return nil, err
		}
		var body ast.ProtocolFormula
		var err error
		if p.at(lexer.TokNewline) {
			body, err = p.parseProtocolBlockOrInlineFormula()
		} else {
			body, err = p.parseProtocolFormula()
		}
		if err != nil {
			return nil, err
		}
		return &ast.ProtocolQuantFormula{
			Span:     qtok.Span,
			Kind:     qtok.Text,
			Bindings: bindings,
			Body:     body,
		}, nil
	}

	if p.at(lexer.TokLParen) {
		saved := p.pos
		p.advance() // '('
		inner, err := p.parseProtocolFormula()
		if err == nil && p.match(lexer.TokRParen) && !isProtocolExprContinuation(p.cur().Kind) {
			return inner, nil
		}
		p.pos = saved
	}

	startSpan := p.cur().Span
	e, err := p.parseProtocolCompare()
	if err != nil {
		return nil, err
	}
	return &ast.ProtocolExprFormula{Span: startSpan, Expr: e}, nil
}

// parseProtocolCompare matches parseCompare but stops before `<=>` (TokLe + TokGt)
// so parseProtocolIff can parse bi-implication on arbitrary scalar/boolean expressions.
func (p *Parser) parseProtocolCompare() (ast.Expr, error) {
	left, err := p.parseRange()
	if err != nil {
		return nil, err
	}
	for {
		t := p.cur()
		if t.Kind == lexer.TokLe && p.peek(1).Kind == lexer.TokGt {
			return left, nil
		}
		switch t.Kind {
		case lexer.TokEq, lexer.TokNeq, lexer.TokLt, lexer.TokLe, lexer.TokGt, lexer.TokGe, lexer.TokIn:
			p.advance()
			right, err := p.parseRange()
			if err != nil {
				return nil, err
			}
			left = &ast.BinaryExpr{Span: t.Span, Op: t.Text, Left: left, Right: right}
		default:
			return left, nil
		}
	}
}
