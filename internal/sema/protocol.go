package sema

import (
	"fmt"

	"github.com/xiongnemo/anima/internal/ast"
)

const (
	MaxProtocolRoleCount    = 6
	MaxProtocolTotalNodes   = 8
	DefaultProtocolInflight = 4
	MaxProtocolInflight     = 16
	DefaultProtocolBound    = 12
	MaxProtocolBound        = 64
	DefaultProtocolStates   = 100000
	MinProtocolStates       = 100
	MaxProtocolStates       = 500000
	MaxProtocolQuantDepth   = 4
)

type protoScalarKind int

const (
	protoScalarInt protoScalarKind = iota + 1
	protoScalarBool
)

func (c *checker) checkProtocols() error {
	for _, d := range c.info.Program.Decls {
		p, ok := d.(*ast.ProtocolDecl)
		if !ok {
			continue
		}
		if err := c.checkProtocol(p); err != nil {
			return err
		}
	}
	return nil
}

func (c *checker) checkProtocol(p *ast.ProtocolDecl) error {
	if len(p.Roles) == 0 {
		return fmt.Errorf("%s: protocol %s must declare at least one role", p.Span, p.Name)
	}
	if p.Network.FIFO && p.Network.Reorder {
		return fmt.Errorf("%s: protocol %s network cannot combine fifo and reorder", p.Span, p.Name)
	}

	roles := map[string]*ast.ProtocolRole{}
	roleFields := map[string]map[string]protoScalarKind{}
	totalNodes := 0
	for i := range p.Roles {
		r := &p.Roles[i]
		if _, dup := roles[r.Name]; dup {
			return fmt.Errorf("%s: duplicate role %q in protocol %s", r.Span, r.Name, p.Name)
		}
		if r.Count < 1 || r.Count > MaxProtocolRoleCount {
			return fmt.Errorf("%s: role %s count %d must be in 1..%d", r.Span, r.Name, r.Count, MaxProtocolRoleCount)
		}
		totalNodes += r.Count
		roles[r.Name] = r
		fields := map[string]protoScalarKind{}
		for _, sv := range r.States {
			if sv.Name == "id" || sv.Name == "crashed" || sv.Name == "partitioned" {
				return fmt.Errorf("%s: state variable %q in role %s is reserved", sv.Span, sv.Name, r.Name)
			}
			if _, dup := fields[sv.Name]; dup {
				return fmt.Errorf("%s: duplicate state variable %q in role %s", sv.Span, sv.Name, r.Name)
			}
			sk, err := c.checkProtocolScalarType(sv.Span, sv.Type, "state variable "+sv.Name)
			if err != nil {
				return err
			}
			fields[sv.Name] = sk
		}
		roleFields[r.Name] = fields
	}
	if totalNodes > MaxProtocolTotalNodes {
		return fmt.Errorf("%s: protocol %s has %d total nodes (max %d)", p.Span, p.Name, totalNodes, MaxProtocolTotalNodes)
	}

	if p.HasMaxInflight && (p.MaxInflight < 0 || p.MaxInflight > MaxProtocolInflight) {
		return fmt.Errorf("%s: protocol %s max_inflight %d must be in 0..%d", p.Span, p.Name, p.MaxInflight, MaxProtocolInflight)
	}
	if p.HasMaxCrashes && (p.MaxCrashes < 0 || p.MaxCrashes > totalNodes) {
		return fmt.Errorf("%s: protocol %s max_crashes %d must be in 0..%d", p.Span, p.Name, p.MaxCrashes, totalNodes)
	}
	if p.HasBound && (p.Bound < 1 || p.Bound > MaxProtocolBound) {
		return fmt.Errorf("%s: protocol %s bound %d must be in 1..%d", p.Span, p.Name, p.Bound, MaxProtocolBound)
	}
	if p.HasMaxStates && (p.MaxStates < MinProtocolStates || p.MaxStates > MaxProtocolStates) {
		return fmt.Errorf("%s: protocol %s max_states %d must be in %d..%d", p.Span, p.Name, p.MaxStates, MinProtocolStates, MaxProtocolStates)
	}

	// Check state initializers (may reference `self.id`).
	for i := range p.Roles {
		r := &p.Roles[i]
		initNodeEnv := map[string]string{"self": r.Name}
		for _, sv := range r.States {
			got, err := c.checkProtocolExpr(sv.Init, initNodeEnv, map[string]protoScalarKind{}, roleFields, true)
			if err != nil {
				return fmt.Errorf("%s: role %s state %s initializer: %w", sv.Span, r.Name, sv.Name, err)
			}
			want := roleFields[r.Name][sv.Name]
			if got != want {
				return fmt.Errorf("%s: role %s state %s initializer type mismatch", sv.Span, r.Name, sv.Name)
			}
		}
	}

	// Check messages.
	msgs := map[string]*ast.ProtocolMessage{}
	msgFields := map[string][]protoScalarKind{}
	msgFieldNames := map[string]map[string]int{}
	for i := range p.Messages {
		m := &p.Messages[i]
		if _, dup := msgs[m.Name]; dup {
			return fmt.Errorf("%s: duplicate message %q in protocol %s", m.Span, m.Name, p.Name)
		}
		msgs[m.Name] = m
		var kinds []protoScalarKind
		nameIdx := map[string]int{}
		for idx, f := range m.Fields {
			if _, dup := nameIdx[f.Name]; dup {
				return fmt.Errorf("%s: duplicate field %q in message %s", f.Span, f.Name, m.Name)
			}
			sk, err := c.checkProtocolScalarType(f.Span, f.Type, "message field "+f.Name)
			if err != nil {
				return err
			}
			nameIdx[f.Name] = idx
			kinds = append(kinds, sk)
		}
		msgFields[m.Name] = kinds
		msgFieldNames[m.Name] = nameIdx
	}

	// Check actions.
	if len(p.Actions) == 0 {
		return fmt.Errorf("%s: protocol %s must declare at least one action", p.Span, p.Name)
	}
	seenAct := map[string]bool{}
	for _, act := range p.Actions {
		if _, ok := roles[act.Role]; !ok {
			return fmt.Errorf("%s: action %s.%s references unknown role %q", act.Span, act.Role, act.Name, act.Role)
		}
		key := act.Role + "." + act.Name
		if seenAct[key] {
			return fmt.Errorf("%s: duplicate action %q in protocol %s", act.Span, key, p.Name)
		}
		seenAct[key] = true

		nodeEnv := map[string]string{act.SelfVar: act.Role}
		varEnv := map[string]protoScalarKind{}
		if act.RecvMsg != "" {
			msg, ok := msgs[act.RecvMsg]
			if !ok {
				return fmt.Errorf("%s: action %s receives unknown message %q", act.Span, key, act.RecvMsg)
			}
			if len(act.RecvParams) != len(msg.Fields) {
				return fmt.Errorf("%s: action %s recv %s expects %d parameter(s), got %d", act.Span, key, act.RecvMsg, len(msg.Fields), len(act.RecvParams))
			}
			for i, pname := range act.RecvParams {
				if pname == act.SelfVar {
					return fmt.Errorf("%s: action %s recv parameter %q shadows self variable", act.Span, key, pname)
				}
				if _, dup := varEnv[pname]; dup {
					return fmt.Errorf("%s: duplicate recv parameter %q in action %s", act.Span, pname, key)
				}
				varEnv[pname] = msgFields[act.RecvMsg][i]
			}
		}

		if act.Guard != nil {
			gk, err := c.checkProtocolExpr(act.Guard, nodeEnv, varEnv, roleFields, false)
			if err != nil {
				return fmt.Errorf("%s: action %s guard: %w", act.Span, key, err)
			}
			if gk != protoScalarBool {
				return fmt.Errorf("%s: action %s guard must be bool", act.Span, key)
			}
		}
		if err := c.checkProtocolStmts(act.Body, act.Role, nodeEnv, varEnv, roles, roleFields, msgs, msgFields, msgFieldNames); err != nil {
			return err
		}
	}

	// Check invariants and reachables.
	seenInv := map[string]bool{}
	for _, inv := range p.Invariants {
		if seenInv[inv.Name] {
			return fmt.Errorf("%s: duplicate invariant %q in protocol %s", inv.Span, inv.Name, p.Name)
		}
		seenInv[inv.Name] = true
		if err := c.checkProtocolFormula(inv.Formula, map[string]string{}, roles, roleFields, 0); err != nil {
			return fmt.Errorf("%s: invariant %s: %w", inv.Span, inv.Name, err)
		}
	}
	seenReach := map[string]bool{}
	for _, rc := range p.Reachables {
		if seenReach[rc.Name] {
			return fmt.Errorf("%s: duplicate reachable %q in protocol %s", rc.Span, rc.Name, p.Name)
		}
		seenReach[rc.Name] = true
		if err := c.checkProtocolFormula(rc.Formula, map[string]string{}, roles, roleFields, 0); err != nil {
			return fmt.Errorf("%s: reachable %s: %w", rc.Span, rc.Name, err)
		}
	}
	return nil
}

func (c *checker) checkProtocolScalarType(span ast.Span, tr ast.TypeExpr, what string) (protoScalarKind, error) {
	ty, err := c.resolveTypeExpr(tr)
	if err != nil {
		return 0, fmt.Errorf("%s: %s: %w", span, what, err)
	}
	switch t := ty.(type) {
	case BoolType, *BoolType:
		return protoScalarBool, nil
	case *IntType:
		if !t.IsBounded {
			return 0, fmt.Errorf("%s: %s must have explicit finite bounds int[lo..hi]", span, what)
		}
		if t.Lo > t.Hi {
			return 0, fmt.Errorf("%s: %s has empty bounds int[%d..%d]", span, what, t.Lo, t.Hi)
		}
		return protoScalarInt, nil
	default:
		return 0, fmt.Errorf("%s: %s must have type bool or bounded int[lo..hi] (got %s)", span, what, ty.String())
	}
}

func (c *checker) checkProtocolStmts(
	stmts []ast.ProtocolStmt,
	selfRole string,
	nodeEnv map[string]string,
	varEnv map[string]protoScalarKind,
	roles map[string]*ast.ProtocolRole,
	roleFields map[string]map[string]protoScalarKind,
	msgs map[string]*ast.ProtocolMessage,
	msgFields map[string][]protoScalarKind,
	msgFieldNames map[string]map[string]int,
) error {
	for _, st := range stmts {
		switch s := st.(type) {
		case *ast.ProtocolAssignStmt:
			want, ok := roleFields[selfRole][s.Field]
			if !ok {
				return fmt.Errorf("%s: unknown state variable %q on role %s", s.Span, s.Field, selfRole)
			}
			got, err := c.checkProtocolExpr(s.Value, nodeEnv, varEnv, roleFields, false)
			if err != nil {
				return fmt.Errorf("%s: assignment to %s: %w", s.Span, s.Field, err)
			}
			if got != want {
				return fmt.Errorf("%s: assignment to %s.%s type mismatch", s.Span, selfRole, s.Field)
			}
		case *ast.ProtocolIfStmt:
			ck, err := c.checkProtocolExpr(s.Cond, nodeEnv, varEnv, roleFields, false)
			if err != nil {
				return fmt.Errorf("%s: if condition: %w", s.Span, err)
			}
			if ck != protoScalarBool {
				return fmt.Errorf("%s: if condition must be bool", s.Span)
			}
			if err := c.checkProtocolStmts(s.Then, selfRole, nodeEnv, varEnv, roles, roleFields, msgs, msgFields, msgFieldNames); err != nil {
				return err
			}
			if err := c.checkProtocolStmts(s.Else, selfRole, nodeEnv, varEnv, roles, roleFields, msgs, msgFields, msgFieldNames); err != nil {
				return err
			}
		case *ast.ProtocolSendStmt:
			if _, ok := roles[s.TargetRole]; !ok {
				return fmt.Errorf("%s: send targets unknown role %q", s.Span, s.TargetRole)
			}
			if !s.Broadcast {
				tk, err := c.checkProtocolExpr(s.TargetIndex, nodeEnv, varEnv, roleFields, false)
				if err != nil {
					return fmt.Errorf("%s: send target index: %w", s.Span, err)
				}
				if tk != protoScalarInt {
					return fmt.Errorf("%s: send target index must be int", s.Span)
				}
			}
			msg, ok := msgs[s.MsgName]
			if !ok {
				return fmt.Errorf("%s: send references unknown message %q", s.Span, s.MsgName)
			}
			if len(s.Args) != len(msg.Fields) {
				return fmt.Errorf("%s: message %s expects %d field(s), got %d", s.Span, s.MsgName, len(msg.Fields), len(s.Args))
			}
			seen := make([]bool, len(msg.Fields))
			for i, a := range s.Args {
				idx := i
				if a.Name != "" {
					var found bool
					idx, found = msgFieldNames[s.MsgName][a.Name]
					if !found {
						return fmt.Errorf("%s: message %s has no field %q", a.Span, s.MsgName, a.Name)
					}
				}
				if seen[idx] {
					return fmt.Errorf("%s: duplicate argument for field %q of message %s", a.Span, msg.Fields[idx].Name, s.MsgName)
				}
				seen[idx] = true
				ak, err := c.checkProtocolExpr(a.Value, nodeEnv, varEnv, roleFields, false)
				if err != nil {
					return fmt.Errorf("%s: message %s arg: %w", a.Span, s.MsgName, err)
				}
				if ak != msgFields[s.MsgName][idx] {
					return fmt.Errorf("%s: message %s field %q type mismatch", a.Span, s.MsgName, msg.Fields[idx].Name)
				}
			}
		}
	}
	return nil
}

func (c *checker) checkProtocolFormula(
	f ast.ProtocolFormula,
	nodeEnv map[string]string,
	roles map[string]*ast.ProtocolRole,
	roleFields map[string]map[string]protoScalarKind,
	quantDepth int,
) error {
	switch x := f.(type) {
	case *ast.ProtocolQuantFormula:
		newDepth := quantDepth + len(x.Bindings)
		if newDepth > MaxProtocolQuantDepth {
			return fmt.Errorf("%s: quantifier nesting depth %d exceeds max %d", x.Span, newDepth, MaxProtocolQuantDepth)
		}
		next := make(map[string]string, len(nodeEnv)+len(x.Bindings))
		for k, v := range nodeEnv {
			next[k] = v
		}
		for _, b := range x.Bindings {
			if _, ok := roles[b.Role]; !ok {
				return fmt.Errorf("%s: quantifier %s references unknown role %q", x.Span, x.Kind, b.Role)
			}
			next[b.Var] = b.Role
		}
		return c.checkProtocolFormula(x.Body, next, roles, roleFields, newDepth)
	case *ast.ProtocolBinFormula:
		if err := c.checkProtocolFormula(x.Left, nodeEnv, roles, roleFields, quantDepth); err != nil {
			return err
		}
		return c.checkProtocolFormula(x.Right, nodeEnv, roles, roleFields, quantDepth)
	case *ast.ProtocolNotFormula:
		return c.checkProtocolFormula(x.Inner, nodeEnv, roles, roleFields, quantDepth)
	case *ast.ProtocolExprFormula:
		k, err := c.checkProtocolExpr(x.Expr, nodeEnv, map[string]protoScalarKind{}, roleFields, false)
		if err != nil {
			return err
		}
		if k != protoScalarBool {
			return fmt.Errorf("%s: formula predicate must evaluate to bool", x.Span)
		}
		return nil
	default:
		return fmt.Errorf("unsupported protocol formula node %T", f)
	}
}

func (c *checker) checkProtocolExpr(
	e ast.Expr,
	nodeEnv map[string]string,
	varEnv map[string]protoScalarKind,
	roleFields map[string]map[string]protoScalarKind,
	initOnlyID bool,
) (protoScalarKind, error) {
	switch x := e.(type) {
	case *ast.IntLit:
		return protoScalarInt, nil
	case *ast.BoolLit:
		return protoScalarBool, nil
	case *ast.Ident:
		if k, ok := varEnv[x.Name]; ok {
			return k, nil
		}
		return 0, fmt.Errorf("unknown identifier %q in protocol expression", x.Name)
	case *ast.FieldExpr:
		id, ok := x.Object.(*ast.Ident)
		if !ok {
			return 0, fmt.Errorf("field access in protocol must be on a node variable")
		}
		roleName, ok := nodeEnv[id.Name]
		if !ok {
			return 0, fmt.Errorf("unknown node variable %q", id.Name)
		}
		if x.Field == "id" {
			return protoScalarInt, nil
		}
		if initOnlyID {
			return 0, fmt.Errorf("state initializer may only reference self.id (not self.%s)", x.Field)
		}
		if x.Field == "crashed" || x.Field == "partitioned" {
			return protoScalarBool, nil
		}
		if k, ok := roleFields[roleName][x.Field]; ok {
			return k, nil
		}
		return 0, fmt.Errorf("role %s has no state variable %q", roleName, x.Field)
	case *ast.UnaryExpr:
		inner, err := c.checkProtocolExpr(x.Expr, nodeEnv, varEnv, roleFields, initOnlyID)
		if err != nil {
			return 0, err
		}
		switch x.Op {
		case "-":
			if inner != protoScalarInt {
				return 0, fmt.Errorf("unary '-' requires int")
			}
			return protoScalarInt, nil
		case "not":
			if inner != protoScalarBool {
				return 0, fmt.Errorf("'not' requires bool")
			}
			return protoScalarBool, nil
		default:
			return 0, fmt.Errorf("unsupported unary operator %q in protocol", x.Op)
		}
	case *ast.BinaryExpr:
		lk, err := c.checkProtocolExpr(x.Left, nodeEnv, varEnv, roleFields, initOnlyID)
		if err != nil {
			return 0, err
		}
		rk, err := c.checkProtocolExpr(x.Right, nodeEnv, varEnv, roleFields, initOnlyID)
		if err != nil {
			return 0, err
		}
		switch x.Op {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			if lk != protoScalarInt || rk != protoScalarInt {
				return 0, fmt.Errorf("operator %q requires int operands", x.Op)
			}
			return protoScalarInt, nil
		case "<", "<=", ">", ">=":
			if lk != protoScalarInt || rk != protoScalarInt {
				return 0, fmt.Errorf("operator %q requires int operands", x.Op)
			}
			return protoScalarBool, nil
		case "==", "!=":
			if lk != rk {
				return 0, fmt.Errorf("operator %q requires operands of matching type", x.Op)
			}
			return protoScalarBool, nil
		case "and", "or", "implies":
			if lk != protoScalarBool || rk != protoScalarBool {
				return 0, fmt.Errorf("operator %q requires bool operands", x.Op)
			}
			return protoScalarBool, nil
		default:
			return 0, fmt.Errorf("unsupported binary operator %q in protocol", x.Op)
		}
	default:
		return 0, fmt.Errorf("unsupported expression %T in protocol", e)
	}
}
