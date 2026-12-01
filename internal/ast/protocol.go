package ast

// ProtocolDecl is a top-level distributed protocol specification checked by the
// bounded distributed model checker (`internal/verify/dist`).
type ProtocolDecl struct {
	Span           Span
	Name           string
	Roles          []ProtocolRole
	Messages       []ProtocolMessage
	Network        ProtocolNetwork
	HasMaxInflight bool
	MaxInflight    int
	HasMaxCrashes  bool
	MaxCrashes     int
	HasBound       bool
	Bound          int
	HasMaxStates   bool
	MaxStates      int
	Actions        []ProtocolAction
	Invariants     []ProtocolInvariant
	Reachables     []ProtocolReachable
}

func (*ProtocolDecl) declNode()       {}
func (d *ProtocolDecl) GetSpan() Span { return d.Span }

type ProtocolRole struct {
	Span   Span
	Name   string
	Count  int
	States []ProtocolStateVar
}

type ProtocolStateVar struct {
	Span Span
	Name string
	Type TypeExpr
	Init Expr
}

type ProtocolMessage struct {
	Span   Span
	Name   string
	Fields []ProtocolField
}

type ProtocolField struct {
	Span Span
	Name string
	Type TypeExpr
}

type ProtocolNetwork struct {
	Specified bool
	Async     bool
	FIFO      bool
	Drop      bool
	Duplicate bool
	Reorder   bool
	Crash     bool
	Partition bool
}

type ProtocolAction struct {
	Span       Span
	Role       string
	Name       string
	SelfVar    string
	RecvMsg    string
	RecvParams []string
	Guard      Expr
	Body       []ProtocolStmt
}

type ProtocolStmt interface {
	protocolStmtNode()
	GetSpan() Span
}

type ProtocolAssignStmt struct {
	Span  Span
	Field string
	Value Expr
}

func (*ProtocolAssignStmt) protocolStmtNode() {}
func (s *ProtocolAssignStmt) GetSpan() Span   { return s.Span }

type ProtocolIfStmt struct {
	Span Span
	Cond Expr
	Then []ProtocolStmt
	Else []ProtocolStmt
}

func (*ProtocolIfStmt) protocolStmtNode() {}
func (s *ProtocolIfStmt) GetSpan() Span   { return s.Span }

type ProtocolSendStmt struct {
	Span        Span
	Broadcast   bool
	ExcludeSelf bool
	TargetRole  string
	TargetIndex Expr // nil when Broadcast == true
	MsgName     string
	Args        []ProtocolMsgArg
}

func (*ProtocolSendStmt) protocolStmtNode() {}
func (s *ProtocolSendStmt) GetSpan() Span   { return s.Span }

type ProtocolMsgArg struct {
	Span  Span
	Name  string // optional named argument
	Value Expr
}

type ProtocolInvariant struct {
	Span    Span
	Name    string
	Formula ProtocolFormula
}

type ProtocolReachable struct {
	Span    Span
	Name    string
	Formula ProtocolFormula
}

type ProtocolFormula interface {
	protocolFormulaNode()
	GetSpan() Span
}

type ProtocolBinding struct {
	Var  string
	Role string
}

type ProtocolQuantFormula struct {
	Span     Span
	Kind     string // "forall" or "exists"
	Bindings []ProtocolBinding
	Body     ProtocolFormula
}

func (*ProtocolQuantFormula) protocolFormulaNode() {}
func (f *ProtocolQuantFormula) GetSpan() Span      { return f.Span }

type ProtocolBinFormula struct {
	Span  Span
	Op    string // "and", "or", "=>", "<=>"
	Left  ProtocolFormula
	Right ProtocolFormula
}

func (*ProtocolBinFormula) protocolFormulaNode() {}
func (f *ProtocolBinFormula) GetSpan() Span      { return f.Span }

type ProtocolNotFormula struct {
	Span  Span
	Inner ProtocolFormula
}

func (*ProtocolNotFormula) protocolFormulaNode() {}
func (f *ProtocolNotFormula) GetSpan() Span      { return f.Span }

type ProtocolExprFormula struct {
	Span Span
	Expr Expr
}

func (*ProtocolExprFormula) protocolFormulaNode() {}
func (f *ProtocolExprFormula) GetSpan() Span      { return f.Span }
