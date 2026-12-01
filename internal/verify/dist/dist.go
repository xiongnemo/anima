package dist

import (
	"encoding/binary"
	"fmt"
	"math"
	"sort"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/sema"
)

// CheckStatus is the outcome of a single bounded distributed protocol check.
type CheckStatus string

const (
	StatusProved  CheckStatus = "PROVED"
	StatusFailed  CheckStatus = "FAILED"
	StatusUnknown CheckStatus = "UNKNOWN"
)

// TraceStep records one event in a counterexample or reachability witness.
type TraceStep struct {
	Step    int    `json:"step"`
	Kind    string `json:"kind"` // "action", "recv", "drop", "duplicate", "crash", "partition", "heal"
	Actor   string `json:"actor"`
	Target  string `json:"target,omitempty"`
	Action  string `json:"action"`
	Message string `json:"message,omitempty"`
}

// Trace is a finite execution trace leading to a violation or witness state.
type Trace struct {
	Protocol string      `json:"protocol"`
	Check    string      `json:"check"`
	Summary  string      `json:"summary"`
	Steps    []TraceStep `json:"steps"`
}

// CheckResult records one invariant, reachable, or runtime-bound check in a protocol.
type CheckResult struct {
	Name    string      `json:"name"`
	Kind    string      `json:"kind"` // "invariant", "reachable", "bounds", "vacuity"
	Span    ast.Span    `json:"span"`
	Status  CheckStatus `json:"status"`
	Explain string      `json:"explain"`
	Trace   *Trace      `json:"trace,omitempty"`
}

// ProtocolReport summarizes bounded model checking for one `protocol` declaration.
type ProtocolReport struct {
	Name           string        `json:"name"`
	Bound          int           `json:"bound"`
	MaxInflight    int           `json:"max_inflight"`
	StatesExplored int           `json:"states_explored"`
	MaxDepth       int           `json:"max_depth"`
	Exhaustive     bool          `json:"exhaustive"`
	BudgetExceeded bool          `json:"budget_exceeded"`
	Checks         []CheckResult `json:"checks"`
}

// Report is the aggregate distributed protocol verification report.
type Report struct {
	Protocols []ProtocolReport `json:"protocols"`
	Proved    int              `json:"proved"`
	Failed    int              `json:"failed"`
	Unknown   int              `json:"unknown"`
}

func (r *Report) OK() bool {
	return r == nil || (r.Failed == 0 && r.Unknown == 0)
}

func (r *Report) Errors() []string {
	if r == nil {
		return nil
	}
	var errs []string
	for _, pr := range r.Protocols {
		for _, c := range pr.Checks {
			if c.Status != StatusProved {
				msg := fmt.Sprintf("[%s] %s (%s): %s", pr.Name, c.Name, c.Span, c.Explain)
				errs = append(errs, msg)
			}
		}
	}
	return errs
}

// FormatTraceMermaid renders a protocol counterexample/witness as a Mermaid sequence diagram.
func FormatTraceMermaid(tr *Trace) string {
	if tr == nil {
		return ""
	}
	var sb strings.Builder
	sb.WriteString("sequenceDiagram\n")
	sb.WriteString(fmt.Sprintf("    Note over %s: %s\n", firstParticipant(tr), sanitizeMermaid(tr.Summary)))
	for _, st := range tr.Steps {
		switch st.Kind {
		case "action":
			if st.Target != "" && st.Message != "" {
				sb.WriteString(fmt.Sprintf("    %s->>%s: %s [%s]\n", st.Actor, st.Target, sanitizeMermaid(st.Action), sanitizeMermaid(st.Message)))
			} else {
				sb.WriteString(fmt.Sprintf("    Note over %s: %s\n", st.Actor, sanitizeMermaid(st.Action)))
			}
		case "recv":
			if st.Target != "" {
				sb.WriteString(fmt.Sprintf("    %s->>%s: recv %s (%s)\n", st.Target, st.Actor, sanitizeMermaid(st.Message), sanitizeMermaid(st.Action)))
			} else {
				sb.WriteString(fmt.Sprintf("    Note over %s: recv %s (%s)\n", st.Actor, sanitizeMermaid(st.Message), sanitizeMermaid(st.Action)))
			}
		case "duplicate":
			if st.Target != "" {
				sb.WriteString(fmt.Sprintf("    %s-->>%s: dup recv %s (%s)\n", st.Target, st.Actor, sanitizeMermaid(st.Message), sanitizeMermaid(st.Action)))
			} else {
				sb.WriteString(fmt.Sprintf("    Note over %s: dup recv %s\n", st.Actor, sanitizeMermaid(st.Message)))
			}
		case "drop":
			sb.WriteString(fmt.Sprintf("    Note over %s: DROP %s\n", st.Target, sanitizeMermaid(st.Message)))
		case "crash":
			sb.WriteString(fmt.Sprintf("    Note over %s: CRASH\n", st.Actor))
		case "partition":
			sb.WriteString(fmt.Sprintf("    Note over %s: PARTITION\n", st.Actor))
		case "heal":
			sb.WriteString(fmt.Sprintf("    Note over %s: HEAL\n", st.Actor))
		}
	}
	return sb.String()
}

func firstParticipant(tr *Trace) string {
	for _, st := range tr.Steps {
		if st.Actor != "" {
			return st.Actor
		}
	}
	return "Protocol"
}

func sanitizeMermaid(s string) string {
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, ";", ",")
	return s
}

// Verify runs bounded distributed model checking on all `protocol` declarations.
func Verify(info *sema.ProgramInfo) *Report {
	rep := &Report{}
	if info == nil || info.Program == nil {
		return rep
	}
	for _, d := range info.Program.Decls {
		p, ok := d.(*ast.ProtocolDecl)
		if !ok {
			continue
		}
		pr := verifyProtocol(info, p)
		for _, c := range pr.Checks {
			switch c.Status {
			case StatusProved:
				rep.Proved++
			case StatusFailed:
				rep.Failed++
			default:
				rep.Unknown++
			}
		}
		rep.Protocols = append(rep.Protocols, pr)
	}
	return rep
}

// --- Internal compiled model ---

type fieldSpec struct {
	name   string
	isBool bool
	lo     int64
	hi     int64
}

type roleSpec struct {
	name        string
	count       int
	nodeOffset  int // start index in global node array
	fieldOffset int // start index in per-node field slice? No: we track each node's slice offset directly
	fields      []fieldSpec
	fieldIndex  map[string]int
}

type msgSpec struct {
	name       string
	fields     []fieldSpec
	fieldIndex map[string]int
}

type compiledProto struct {
	decl        *ast.ProtocolDecl
	roles       []roleSpec
	roleIndex   map[string]int
	nodeRole    []int // globalNodeIdx -> roleIdx
	nodeLocalID []int // globalNodeIdx -> localID (0..role.count-1)
	nodeValOff  []int // globalNodeIdx -> offset in flat values array
	totalNodes  int
	totalVals   int
	msgs        []msgSpec
	msgIndex    map[string]int
	maxInflight int
	maxCrashes  int
	bound       int
	maxStates   int
	fifo        bool
	drop        bool
	duplicate   bool
	crash       bool
	partition   bool
}

type packet struct {
	srcNode int
	dstNode int
	msgID   int
	args    []int64
}

type state struct {
	vals        []int64
	crashed     []bool
	partitioned []bool
	inflight    []packet
}

type bfsNode struct {
	st     state
	depth  int
	parent int
	event  TraceStep
}

func compileProtocol(info *sema.ProgramInfo, p *ast.ProtocolDecl) *compiledProto {
	cp := &compiledProto{
		decl:        p,
		roleIndex:   map[string]int{},
		msgIndex:    map[string]int{},
		maxInflight: sema.DefaultProtocolInflight,
		bound:       sema.DefaultProtocolBound,
		maxStates:   sema.DefaultProtocolStates,
		fifo:        p.Network.FIFO,
		drop:        p.Network.Drop,
		duplicate:   p.Network.Duplicate,
		crash:       p.Network.Crash,
		partition:   p.Network.Partition,
	}
	if p.HasMaxInflight {
		cp.maxInflight = p.MaxInflight
	}
	if p.HasBound {
		cp.bound = p.Bound
	}
	if p.HasMaxStates {
		cp.maxStates = p.MaxStates
	}

	for rIdx, r := range p.Roles {
		rs := roleSpec{
			name:       r.Name,
			count:      r.Count,
			nodeOffset: cp.totalNodes,
			fieldIndex: map[string]int{},
		}
		for fIdx, sv := range r.States {
			fs := parseFieldSpec(info, sv.Name, sv.Type)
			rs.fields = append(rs.fields, fs)
			rs.fieldIndex[sv.Name] = fIdx
		}
		cp.roleIndex[r.Name] = rIdx
		cp.roles = append(cp.roles, rs)
		for localID := 0; localID < r.Count; localID++ {
			cp.nodeRole = append(cp.nodeRole, rIdx)
			cp.nodeLocalID = append(cp.nodeLocalID, localID)
			cp.nodeValOff = append(cp.nodeValOff, cp.totalVals)
			cp.totalVals += len(rs.fields)
			cp.totalNodes++
		}
	}

	cp.maxCrashes = cp.totalNodes - 1
	if cp.maxCrashes < 0 {
		cp.maxCrashes = 0
	}
	if p.HasMaxCrashes {
		cp.maxCrashes = p.MaxCrashes
	}

	for mIdx, m := range p.Messages {
		ms := msgSpec{
			name:       m.Name,
			fieldIndex: map[string]int{},
		}
		for fIdx, f := range m.Fields {
			ms.fields = append(ms.fields, parseFieldSpec(info, f.Name, f.Type))
			ms.fieldIndex[f.Name] = fIdx
		}
		cp.msgIndex[m.Name] = mIdx
		cp.msgs = append(cp.msgs, ms)
	}
	return cp
}

func parseFieldSpec(info *sema.ProgramInfo, name string, tr ast.TypeExpr) fieldSpec {
	switch t := tr.(type) {
	case *ast.IntRangeType:
		return fieldSpec{name: name, isBool: false, lo: t.Lo, hi: t.Hi}
	case *ast.SimpleType:
		if t.Name == "bool" {
			return fieldSpec{name: name, isBool: true, lo: 0, hi: 1}
		}
		if info != nil {
			if alias, ok := info.Types[t.Name]; ok {
				if it, ok := alias.(*sema.IntType); ok && it.IsBounded {
					return fieldSpec{name: name, isBool: false, lo: it.Lo, hi: it.Hi}
				}
				if _, ok := alias.(sema.BoolType); ok {
					return fieldSpec{name: name, isBool: true, lo: 0, hi: 1}
				}
			}
		}
	}
	return fieldSpec{name: name, isBool: true, lo: 0, hi: 1}
}

func (cp *compiledProto) nodeName(gNode int) string {
	r := cp.roles[cp.nodeRole[gNode]]
	return fmt.Sprintf("%s_%d", r.name, cp.nodeLocalID[gNode])
}

func (cp *compiledProto) formatPacket(pkt packet) string {
	ms := cp.msgs[pkt.msgID]
	if len(ms.fields) == 0 {
		return ms.name + "()"
	}
	parts := make([]string, len(ms.fields))
	for i, f := range ms.fields {
		if f.isBool {
			if pkt.args[i] != 0 {
				parts[i] = f.name + "=True"
			} else {
				parts[i] = f.name + "=False"
			}
		} else {
			parts[i] = fmt.Sprintf("%s=%d", f.name, pkt.args[i])
		}
	}
	return fmt.Sprintf("%s(%s)", ms.name, strings.Join(parts, ", "))
}

func (cp *compiledProto) cloneState(s state) state {
	vals := make([]int64, len(s.vals))
	copy(vals, s.vals)
	crashed := make([]bool, len(s.crashed))
	copy(crashed, s.crashed)
	part := make([]bool, len(s.partitioned))
	copy(part, s.partitioned)
	infl := make([]packet, len(s.inflight))
	for i, p := range s.inflight {
		args := make([]int64, len(p.args))
		copy(args, p.args)
		infl[i] = packet{srcNode: p.srcNode, dstNode: p.dstNode, msgID: p.msgID, args: args}
	}
	return state{vals: vals, crashed: crashed, partitioned: part, inflight: infl}
}

func (cp *compiledProto) canonicalize(s *state) {
	if cp.fifo || len(s.inflight) <= 1 {
		return
	}
	sort.Slice(s.inflight, func(i, j int) bool {
		a, b := s.inflight[i], s.inflight[j]
		if a.dstNode != b.dstNode {
			return a.dstNode < b.dstNode
		}
		if a.msgID != b.msgID {
			return a.msgID < b.msgID
		}
		for k := 0; k < len(a.args) && k < len(b.args); k++ {
			if a.args[k] != b.args[k] {
				return a.args[k] < b.args[k]
			}
		}
		if cp.partition && a.srcNode != b.srcNode {
			return a.srcNode < b.srcNode
		}
		return false
	})
}

func (cp *compiledProto) stateKey(s *state) string {
	// Compact deterministic binary key.
	nBytes := len(s.vals)*8 + len(s.crashed) + len(s.partitioned) + 4
	for _, p := range s.inflight {
		nBytes += 12 + len(p.args)*8
	}
	buf := make([]byte, 0, nBytes)
	var tmp [8]byte
	for _, v := range s.vals {
		binary.LittleEndian.PutUint64(tmp[:], uint64(v))
		buf = append(buf, tmp[:]...)
	}
	for _, c := range s.crashed {
		if c {
			buf = append(buf, 1)
		} else {
			buf = append(buf, 0)
		}
	}
	for _, pt := range s.partitioned {
		if pt {
			buf = append(buf, 1)
		} else {
			buf = append(buf, 0)
		}
	}
	binary.LittleEndian.PutUint32(tmp[:4], uint32(len(s.inflight)))
	buf = append(buf, tmp[:4]...)
	for _, p := range s.inflight {
		src := 0
		if cp.fifo || cp.partition {
			src = p.srcNode
		}
		binary.LittleEndian.PutUint32(tmp[:4], uint32(src))
		buf = append(buf, tmp[:4]...)
		binary.LittleEndian.PutUint32(tmp[:4], uint32(p.dstNode))
		buf = append(buf, tmp[:4]...)
		binary.LittleEndian.PutUint32(tmp[:4], uint32(p.msgID))
		buf = append(buf, tmp[:4]...)
		for _, a := range p.args {
			binary.LittleEndian.PutUint64(tmp[:], uint64(a))
			buf = append(buf, tmp[:]...)
		}
	}
	return string(buf)
}

func (cp *compiledProto) packetDedupKey(p packet) string {
	var tmp [8]byte
	buf := make([]byte, 0, 12+len(p.args)*8)
	if cp.fifo || cp.partition {
		binary.LittleEndian.PutUint32(tmp[:4], uint32(p.srcNode))
		buf = append(buf, tmp[:4]...)
	}
	binary.LittleEndian.PutUint32(tmp[:4], uint32(p.dstNode))
	buf = append(buf, tmp[:4]...)
	binary.LittleEndian.PutUint32(tmp[:4], uint32(p.msgID))
	buf = append(buf, tmp[:4]...)
	for _, a := range p.args {
		binary.LittleEndian.PutUint64(tmp[:], uint64(a))
		buf = append(buf, tmp[:]...)
	}
	return string(buf)
}

func verifyProtocol(info *sema.ProgramInfo, p *ast.ProtocolDecl) ProtocolReport {
	cp := compileProtocol(info, p)
	pr := ProtocolReport{
		Name:        p.Name,
		Bound:       cp.bound,
		MaxInflight: cp.maxInflight,
	}

	// Build initial state.
	initState := state{
		vals:        make([]int64, cp.totalVals),
		crashed:     make([]bool, cp.totalNodes),
		partitioned: make([]bool, cp.totalNodes),
	}
	for rIdx, r := range p.Roles {
		rs := cp.roles[rIdx]
		for localID := 0; localID < r.Count; localID++ {
			gNode := rs.nodeOffset + localID
			valOff := cp.nodeValOff[gNode]
			nodeEnv := map[string]int{"self": gNode}
			for fIdx, sv := range r.States {
				v, err := cp.evalExpr(&initState, sv.Init, nodeEnv, nil)
				if err != nil {
					pr.Checks = append(pr.Checks, CheckResult{
						Name:    fmt.Sprintf("init:%s.%s", r.Name, sv.Name),
						Kind:    "bounds",
						Span:    sv.Span,
						Status:  StatusFailed,
						Explain: err.Error(),
					})
					return pr
				}
				fs := rs.fields[fIdx]
				if v < fs.lo || v > fs.hi {
					pr.Checks = append(pr.Checks, CheckResult{
						Name:    fmt.Sprintf("init:%s.%s", r.Name, sv.Name),
						Kind:    "bounds",
						Span:    sv.Span,
						Status:  StatusFailed,
						Explain: fmt.Sprintf("initial value %d for %s_%d.%s out of bounds [%d..%d]", v, r.Name, localID, sv.Name, fs.lo, fs.hi),
					})
					return pr
				}
				initState.vals[valOff+fIdx] = v
			}
		}
	}

	invFailed := make([]*CheckResult, len(p.Invariants))
	reachFound := make([]*CheckResult, len(p.Reachables))
	var boundError *CheckResult

	queue := []bfsNode{{st: initState, depth: 0, parent: -1}}
	visited := map[string]bool{cp.stateKey(&initState): true}
	depthLimited := false
	budgetExceeded := false
	inflightCapped := false
	actionFired := false
	maxDepth := 0

	reconstruct := func(idx int, checkName, summary string) *Trace {
		var rev []TraceStep
		for cur := idx; cur > 0; cur = queue[cur].parent {
			rev = append(rev, queue[cur].event)
		}
		steps := make([]TraceStep, len(rev))
		for i := range rev {
			st := rev[len(rev)-1-i]
			st.Step = i + 1
			steps[i] = st
		}
		return &Trace{
			Protocol: p.Name,
			Check:    checkName,
			Summary:  summary,
			Steps:    steps,
		}
	}

	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		if cur.depth > maxDepth {
			maxDepth = cur.depth
		}

		// Evaluate invariants on current state.
		for i, inv := range p.Invariants {
			if invFailed[i] != nil {
				continue
			}
			ok, err := cp.evalFormula(&cur.st, inv.Formula, map[string]int{})
			if err != nil {
				tr := reconstruct(head, inv.Name, err.Error())
				invFailed[i] = &CheckResult{
					Name:    inv.Name,
					Kind:    "invariant",
					Span:    inv.Span,
					Status:  StatusFailed,
					Explain: err.Error(),
					Trace:   tr,
				}
			} else if !ok {
				summary := fmt.Sprintf("invariant %s violated at depth %d", inv.Name, cur.depth)
				tr := reconstruct(head, inv.Name, summary)
				invFailed[i] = &CheckResult{
					Name:    inv.Name,
					Kind:    "invariant",
					Span:    inv.Span,
					Status:  StatusFailed,
					Explain: fmt.Sprintf("%s (counterexample length %d)", summary, len(tr.Steps)),
					Trace:   tr,
				}
			}
		}

		// Evaluate reachables on current state.
		for i, rc := range p.Reachables {
			if reachFound[i] != nil {
				continue
			}
			ok, err := cp.evalFormula(&cur.st, rc.Formula, map[string]int{})
			if err != nil {
				tr := reconstruct(head, rc.Name, err.Error())
				reachFound[i] = &CheckResult{
					Name:    rc.Name,
					Kind:    "reachable",
					Span:    rc.Span,
					Status:  StatusFailed,
					Explain: err.Error(),
					Trace:   tr,
				}
			} else if ok {
				summary := fmt.Sprintf("reachable %s witnessed at depth %d", rc.Name, cur.depth)
				tr := reconstruct(head, rc.Name, summary)
				reachFound[i] = &CheckResult{
					Name:    rc.Name,
					Kind:    "reachable",
					Span:    rc.Span,
					Status:  StatusProved,
					Explain: fmt.Sprintf("%s (witness length %d)", summary, len(tr.Steps)),
					Trace:   tr,
				}
			}
		}

		// Expand successors if within depth bound.
		if cur.depth >= cp.bound {
			depthLimited = true
			continue
		}

		succs, capped, bErr := cp.successors(&cur.st)
		if capped {
			inflightCapped = true
		}
		if bErr != nil && boundError == nil {
			tr := reconstruct(head, "bounds", bErr.Error())
			boundError = &CheckResult{
				Name:    "state_bounds",
				Kind:    "bounds",
				Span:    p.Span,
				Status:  StatusFailed,
				Explain: bErr.Error(),
				Trace:   tr,
			}
			break
		}

		for _, sc := range succs {
			if sc.event.Kind == "action" || sc.event.Kind == "recv" || sc.event.Kind == "duplicate" {
				actionFired = true
			}
			cp.canonicalize(&sc.st)
			key := cp.stateKey(&sc.st)
			if visited[key] {
				continue
			}
			if len(visited) >= cp.maxStates {
				budgetExceeded = true
				break
			}
			visited[key] = true
			queue = append(queue, bfsNode{
				st:     sc.st,
				depth:  cur.depth + 1,
				parent: head,
				event:  sc.event,
			})
		}
		if budgetExceeded {
			break
		}
	}

	pr.StatesExplored = len(visited)
	pr.MaxDepth = maxDepth
	pr.Exhaustive = !depthLimited && !budgetExceeded && !inflightCapped && boundError == nil
	pr.BudgetExceeded = budgetExceeded

	if boundError != nil {
		pr.Checks = append(pr.Checks, *boundError)
	}

	// Vacuity check: if no reachable checks exist and no protocol action ever fired, reject.
	if len(p.Reachables) == 0 && !actionFired && boundError == nil {
		pr.Checks = append(pr.Checks, CheckResult{
			Name:    "non_vacuous",
			Kind:    "vacuity",
			Span:    p.Span,
			Status:  StatusFailed,
			Explain: fmt.Sprintf("protocol %s is vacuous: no action fired from initial state", p.Name),
		})
	}

	for i, inv := range p.Invariants {
		if invFailed[i] != nil {
			pr.Checks = append(pr.Checks, *invFailed[i])
		} else if boundError != nil {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    inv.Name,
				Kind:    "invariant",
				Span:    inv.Span,
				Status:  StatusUnknown,
				Explain: fmt.Sprintf("search aborted early at depth %d due to bounds error", maxDepth),
			})
		} else if budgetExceeded {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    inv.Name,
				Kind:    "invariant",
				Span:    inv.Span,
				Status:  StatusUnknown,
				Explain: fmt.Sprintf("state budget (%d) exhausted at depth %d before completing bound %d", cp.maxStates, maxDepth, cp.bound),
			})
		} else if pr.Exhaustive {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    inv.Name,
				Kind:    "invariant",
				Span:    inv.Span,
				Status:  StatusProved,
				Explain: fmt.Sprintf("exhaustive (%d states, max depth %d)", pr.StatesExplored, maxDepth),
			})
		} else {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    inv.Name,
				Kind:    "invariant",
				Span:    inv.Span,
				Status:  StatusProved,
				Explain: fmt.Sprintf("proved up to bound %d (%d states)", cp.bound, pr.StatesExplored),
			})
		}
	}

	for i, rc := range p.Reachables {
		if reachFound[i] != nil {
			pr.Checks = append(pr.Checks, *reachFound[i])
		} else if boundError != nil {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    rc.Name,
				Kind:    "reachable",
				Span:    rc.Span,
				Status:  StatusUnknown,
				Explain: fmt.Sprintf("search aborted early at depth %d before witnessing %s", maxDepth, rc.Name),
			})
		} else if budgetExceeded {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    rc.Name,
				Kind:    "reachable",
				Span:    rc.Span,
				Status:  StatusUnknown,
				Explain: fmt.Sprintf("state budget (%d) exhausted before witnessing %s", cp.maxStates, rc.Name),
			})
		} else {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    rc.Name,
				Kind:    "reachable",
				Span:    rc.Span,
				Status:  StatusFailed,
				Explain: fmt.Sprintf("unreachable within bound %d (%d states explored)", cp.bound, pr.StatesExplored),
			})
		}
	}

	if budgetExceeded {
		hasUnknown := false
		for _, c := range pr.Checks {
			if c.Status == StatusUnknown {
				hasUnknown = true
				break
			}
		}
		if !hasUnknown {
			pr.Checks = append(pr.Checks, CheckResult{
				Name:    "state_budget",
				Kind:    "bounds",
				Span:    p.Span,
				Status:  StatusUnknown,
				Explain: fmt.Sprintf("state budget (%d) exhausted at depth %d before completing bound %d", cp.maxStates, maxDepth, cp.bound),
			})
		}
	}

	return pr
}

type succItem struct {
	st    state
	event TraceStep
}

func (cp *compiledProto) successors(s *state) ([]succItem, bool, error) {
	var out []succItem
	capped := false

	// 1. Internal actions (RecvMsg == "").
	for _, act := range cp.decl.Actions {
		if act.RecvMsg != "" {
			continue
		}
		rIdx := cp.roleIndex[act.Role]
		rs := cp.roles[rIdx]
		for localID := 0; localID < rs.count; localID++ {
			gNode := rs.nodeOffset + localID
			if s.crashed[gNode] {
				continue
			}
			nodeEnv := map[string]int{act.SelfVar: gNode}
			if act.Guard != nil {
				gv, err := cp.evalExpr(s, act.Guard, nodeEnv, nil)
				if err != nil {
					return nil, capped, err
				}
				if gv == 0 {
					continue
				}
			}
			next := cp.cloneState(*s)
			sent, scapped, err := cp.execStmts(&next, act.Body, gNode, nodeEnv, nil)
			if err != nil {
				return nil, capped, err
			}
			if scapped {
				capped = true
				continue
			}
			ev := TraceStep{
				Kind:   "action",
				Actor:  cp.nodeName(gNode),
				Action: act.Name,
			}
			if len(sent) == 1 {
				ev.Target = cp.nodeName(sent[0].dstNode)
				ev.Message = cp.formatPacket(sent[0])
			} else if len(sent) > 1 {
				ev.Target = cp.roles[cp.nodeRole[sent[0].dstNode]].name
				ev.Message = fmt.Sprintf("%s (x%d)", cp.formatPacket(sent[0]), len(sent))
			}
			out = append(out, succItem{st: next, event: ev})
		}
	}

	// 2. Message delivery actions (RecvMsg != "").
	deliverable := cp.deliverableIndices(s)
	seenDeliver := map[string]bool{}
	for _, pktIdx := range deliverable {
		pkt := s.inflight[pktIdx]
		if s.crashed[pkt.dstNode] {
			continue
		}
		if cp.partition && s.partitioned[pkt.srcNode] != s.partitioned[pkt.dstNode] {
			continue
		}
		if !cp.fifo {
			dk := cp.packetDedupKey(pkt)
			if seenDeliver[dk] {
				continue
			}
			seenDeliver[dk] = true
		}

		dstRole := cp.roles[cp.nodeRole[pkt.dstNode]].name
		msgName := cp.msgs[pkt.msgID].name

		for _, act := range cp.decl.Actions {
			if act.RecvMsg != msgName || act.Role != dstRole {
				continue
			}
			nodeEnv := map[string]int{act.SelfVar: pkt.dstNode}
			varEnv := make(map[string]int64, len(act.RecvParams))
			for i, pname := range act.RecvParams {
				varEnv[pname] = pkt.args[i]
			}
			if act.Guard != nil {
				gv, err := cp.evalExpr(s, act.Guard, nodeEnv, varEnv)
				if err != nil {
					return nil, capped, err
				}
				if gv == 0 {
					continue
				}
			}

			// Normal delivery: remove pkt from inflight.
			next := cp.cloneState(*s)
			next.inflight = append(next.inflight[:pktIdx], next.inflight[pktIdx+1:]...)
			_, scapped, err := cp.execStmts(&next, act.Body, pkt.dstNode, nodeEnv, varEnv)
			if err != nil {
				return nil, capped, err
			}
			if scapped {
				capped = true
			} else {
				out = append(out, succItem{
					st: next,
					event: TraceStep{
						Kind:    "recv",
						Actor:   cp.nodeName(pkt.dstNode),
						Target:  cp.nodeName(pkt.srcNode),
						Action:  act.Name,
						Message: cp.formatPacket(pkt),
					},
				})
			}

			// Duplicate delivery: keep pkt in inflight as well.
			if cp.duplicate {
				dupNext := cp.cloneState(*s)
				_, dcapped, err := cp.execStmts(&dupNext, act.Body, pkt.dstNode, nodeEnv, varEnv)
				if err != nil {
					return nil, capped, err
				}
				if dcapped {
					capped = true
				} else {
					out = append(out, succItem{
						st: dupNext,
						event: TraceStep{
							Kind:    "duplicate",
							Actor:   cp.nodeName(pkt.dstNode),
							Target:  cp.nodeName(pkt.srcNode),
							Action:  act.Name,
							Message: cp.formatPacket(pkt),
						},
					})
				}
			}
		}
	}

	// 3. Network drop fault.
	if cp.drop && len(s.inflight) > 0 {
		seenDrop := map[string]bool{}
		for i, pkt := range s.inflight {
			if !cp.fifo {
				dk := cp.packetDedupKey(pkt)
				if seenDrop[dk] {
					continue
				}
				seenDrop[dk] = true
			}
			next := cp.cloneState(*s)
			next.inflight = append(next.inflight[:i], next.inflight[i+1:]...)
			out = append(out, succItem{
				st: next,
				event: TraceStep{
					Kind:    "drop",
					Actor:   "Network",
					Target:  cp.nodeName(pkt.dstNode),
					Action:  "drop",
					Message: cp.formatPacket(pkt),
				},
			})
		}
	}

	// 4. Node crash fault.
	if cp.crash {
		crashedCount := 0
		for _, c := range s.crashed {
			if c {
				crashedCount++
			}
		}
		if crashedCount < cp.maxCrashes {
			for gNode := 0; gNode < cp.totalNodes; gNode++ {
				if s.crashed[gNode] {
					continue
				}
				next := cp.cloneState(*s)
				next.crashed[gNode] = true
				out = append(out, succItem{
					st: next,
					event: TraceStep{
						Kind:   "crash",
						Actor:  cp.nodeName(gNode),
						Action: "crash",
					},
				})
			}
		}
	}

	// 5. Network partition / heal fault.
	if cp.partition {
		for gNode := 0; gNode < cp.totalNodes; gNode++ {
			if s.crashed[gNode] {
				continue
			}
			next := cp.cloneState(*s)
			next.partitioned[gNode] = !next.partitioned[gNode]
			kind := "partition"
			if !next.partitioned[gNode] {
				kind = "heal"
			}
			out = append(out, succItem{
				st: next,
				event: TraceStep{
					Kind:   kind,
					Actor:  cp.nodeName(gNode),
					Action: kind,
				},
			})
		}
	}

	return out, capped, nil
}

func (cp *compiledProto) deliverableIndices(s *state) []int {
	if !cp.fifo {
		res := make([]int, len(s.inflight))
		for i := range s.inflight {
			res[i] = i
		}
		return res
	}
	type pair struct{ src, dst int }
	seen := map[pair]bool{}
	var res []int
	for i, p := range s.inflight {
		pr := pair{p.srcNode, p.dstNode}
		if seen[pr] {
			continue
		}
		seen[pr] = true
		res = append(res, i)
	}
	return res
}

func (cp *compiledProto) execStmts(s *state, stmts []ast.ProtocolStmt, selfNode int, nodeEnv map[string]int, varEnv map[string]int64) ([]packet, bool, error) {
	var sent []packet
	capped := false
	rs := cp.roles[cp.nodeRole[selfNode]]
	valOff := cp.nodeValOff[selfNode]
	for _, st := range stmts {
		switch x := st.(type) {
		case *ast.ProtocolAssignStmt:
			v, err := cp.evalExpr(s, x.Value, nodeEnv, varEnv)
			if err != nil {
				return nil, capped, err
			}
			fIdx := rs.fieldIndex[x.Field]
			fs := rs.fields[fIdx]
			if v < fs.lo || v > fs.hi {
				return nil, capped, fmt.Errorf("%s: value %d for %s.%s out of bounds [%d..%d]", x.Span, v, cp.nodeName(selfNode), x.Field, fs.lo, fs.hi)
			}
			s.vals[valOff+fIdx] = v
		case *ast.ProtocolIfStmt:
			cv, err := cp.evalExpr(s, x.Cond, nodeEnv, varEnv)
			if err != nil {
				return nil, capped, err
			}
			var branch []ast.ProtocolStmt
			if cv != 0 {
				branch = x.Then
			} else {
				branch = x.Else
			}
			sub, subCap, err := cp.execStmts(s, branch, selfNode, nodeEnv, varEnv)
			if subCap {
				capped = true
			}
			if err != nil {
				return nil, capped, err
			}
			sent = append(sent, sub...)
		case *ast.ProtocolSendStmt:
			mIdx := cp.msgIndex[x.MsgName]
			ms := cp.msgs[mIdx]
			args := make([]int64, len(ms.fields))
			for i, a := range x.Args {
				idx := i
				if a.Name != "" {
					idx = ms.fieldIndex[a.Name]
				}
				v, err := cp.evalExpr(s, a.Value, nodeEnv, varEnv)
				if err != nil {
					return nil, capped, err
				}
				fs := ms.fields[idx]
				if v < fs.lo || v > fs.hi {
					return nil, capped, fmt.Errorf("%s: message %s.%s value %d out of bounds [%d..%d]", a.Span, ms.name, fs.name, v, fs.lo, fs.hi)
				}
				args[idx] = v
			}

			tRoleIdx := cp.roleIndex[x.TargetRole]
			tRole := cp.roles[tRoleIdx]
			var targets []int
			if x.Broadcast {
				for lid := 0; lid < tRole.count; lid++ {
					dst := tRole.nodeOffset + lid
					if x.ExcludeSelf && dst == selfNode {
						continue
					}
					targets = append(targets, dst)
				}
			} else {
				tv, err := cp.evalExpr(s, x.TargetIndex, nodeEnv, varEnv)
				if err != nil {
					return nil, capped, err
				}
				if tv < 0 || tv >= int64(tRole.count) {
					return nil, capped, fmt.Errorf("%s: send target %s[%d] out of range [0..%d]", x.Span, tRole.name, tv, tRole.count-1)
				}
				targets = append(targets, tRole.nodeOffset+int(tv))
			}

			for _, dst := range targets {
				if cp.partition && s.partitioned[selfNode] != s.partitioned[dst] {
					continue
				}
				if len(s.inflight) >= cp.maxInflight {
					return nil, true, nil
				}
				cpArgs := make([]int64, len(args))
				copy(cpArgs, args)
				pkt := packet{srcNode: selfNode, dstNode: dst, msgID: mIdx, args: cpArgs}
				s.inflight = append(s.inflight, pkt)
				sent = append(sent, pkt)
			}
		}
	}
	return sent, capped, nil
}

func (cp *compiledProto) evalFormula(s *state, f ast.ProtocolFormula, nodeEnv map[string]int) (bool, error) {
	switch x := f.(type) {
	case *ast.ProtocolQuantFormula:
		return cp.evalQuant(s, x.Kind, x.Bindings, 0, x.Body, nodeEnv)
	case *ast.ProtocolBinFormula:
		lv, err := cp.evalFormula(s, x.Left, nodeEnv)
		if err != nil {
			return false, err
		}
		switch x.Op {
		case "and":
			if !lv {
				return false, nil
			}
			return cp.evalFormula(s, x.Right, nodeEnv)
		case "or":
			if lv {
				return true, nil
			}
			return cp.evalFormula(s, x.Right, nodeEnv)
		case "=>":
			if !lv {
				return true, nil
			}
			return cp.evalFormula(s, x.Right, nodeEnv)
		case "<=>":
			rv, err := cp.evalFormula(s, x.Right, nodeEnv)
			if err != nil {
				return false, err
			}
			return lv == rv, nil
		default:
			return false, fmt.Errorf("unknown binary formula operator %q", x.Op)
		}
	case *ast.ProtocolNotFormula:
		v, err := cp.evalFormula(s, x.Inner, nodeEnv)
		if err != nil {
			return false, err
		}
		return !v, nil
	case *ast.ProtocolExprFormula:
		v, err := cp.evalExpr(s, x.Expr, nodeEnv, nil)
		if err != nil {
			return false, err
		}
		return v != 0, nil
	default:
		return false, fmt.Errorf("unsupported formula node %T", f)
	}
}

func (cp *compiledProto) evalQuant(s *state, kind string, bindings []ast.ProtocolBinding, idx int, body ast.ProtocolFormula, nodeEnv map[string]int) (bool, error) {
	if idx == len(bindings) {
		return cp.evalFormula(s, body, nodeEnv)
	}
	b := bindings[idx]
	rs := cp.roles[cp.roleIndex[b.Role]]
	prev, hadPrev := nodeEnv[b.Var]
	defer func() {
		if hadPrev {
			nodeEnv[b.Var] = prev
		} else {
			delete(nodeEnv, b.Var)
		}
	}()
	for localID := 0; localID < rs.count; localID++ {
		nodeEnv[b.Var] = rs.nodeOffset + localID
		ok, err := cp.evalQuant(s, kind, bindings, idx+1, body, nodeEnv)
		if err != nil {
			return false, err
		}
		if kind == "forall" && !ok {
			return false, nil
		}
		if kind == "exists" && ok {
			return true, nil
		}
	}
	return kind == "forall", nil
}

func (cp *compiledProto) evalExpr(s *state, e ast.Expr, nodeEnv map[string]int, varEnv map[string]int64) (int64, error) {
	switch x := e.(type) {
	case *ast.IntLit:
		return x.Value, nil
	case *ast.BoolLit:
		if x.Value {
			return 1, nil
		}
		return 0, nil
	case *ast.Ident:
		if v, ok := varEnv[x.Name]; ok {
			return v, nil
		}
		return 0, fmt.Errorf("unbound variable %q", x.Name)
	case *ast.FieldExpr:
		id := x.Object.(*ast.Ident)
		gNode := nodeEnv[id.Name]
		switch x.Field {
		case "id":
			return int64(cp.nodeLocalID[gNode]), nil
		case "crashed":
			if s.crashed[gNode] {
				return 1, nil
			}
			return 0, nil
		case "partitioned":
			if s.partitioned[gNode] {
				return 1, nil
			}
			return 0, nil
		default:
			rs := cp.roles[cp.nodeRole[gNode]]
			fIdx := rs.fieldIndex[x.Field]
			return s.vals[cp.nodeValOff[gNode]+fIdx], nil
		}
	case *ast.UnaryExpr:
		v, err := cp.evalExpr(s, x.Expr, nodeEnv, varEnv)
		if err != nil {
			return 0, err
		}
		switch x.Op {
		case "-":
			if v == math.MinInt64 {
				return 0, fmt.Errorf("integer overflow in unary '-'")
			}
			return -v, nil
		case "not":
			if v == 0 {
				return 1, nil
			}
			return 0, nil
		}
		return 0, fmt.Errorf("unsupported unary op %q", x.Op)
	case *ast.BinaryExpr:
		if x.Op == "and" {
			lv, err := cp.evalExpr(s, x.Left, nodeEnv, varEnv)
			if err != nil || lv == 0 {
				return 0, err
			}
			rv, err := cp.evalExpr(s, x.Right, nodeEnv, varEnv)
			if err != nil || rv == 0 {
				return 0, err
			}
			return 1, nil
		}
		if x.Op == "or" {
			lv, err := cp.evalExpr(s, x.Left, nodeEnv, varEnv)
			if err != nil {
				return 0, err
			}
			if lv != 0 {
				return 1, nil
			}
			rv, err := cp.evalExpr(s, x.Right, nodeEnv, varEnv)
			if err != nil || rv == 0 {
				return 0, err
			}
			return 1, nil
		}
		if x.Op == "implies" {
			lv, err := cp.evalExpr(s, x.Left, nodeEnv, varEnv)
			if err != nil {
				return 0, err
			}
			if lv == 0 {
				return 1, nil
			}
			rv, err := cp.evalExpr(s, x.Right, nodeEnv, varEnv)
			if err != nil || rv == 0 {
				return 0, err
			}
			return 1, nil
		}
		lv, err := cp.evalExpr(s, x.Left, nodeEnv, varEnv)
		if err != nil {
			return 0, err
		}
		rv, err := cp.evalExpr(s, x.Right, nodeEnv, varEnv)
		if err != nil {
			return 0, err
		}
		switch x.Op {
		case "+":
			if (rv > 0 && lv > math.MaxInt64-rv) || (rv < 0 && lv < math.MinInt64-rv) {
				return 0, fmt.Errorf("integer overflow in %d + %d", lv, rv)
			}
			return lv + rv, nil
		case "-":
			if (rv < 0 && lv > math.MaxInt64+rv) || (rv > 0 && lv < math.MinInt64+rv) {
				return 0, fmt.Errorf("integer overflow in %d - %d", lv, rv)
			}
			return lv - rv, nil
		case "*":
			if lv != 0 && rv != 0 {
				if (lv == -1 && rv == math.MinInt64) || (rv == -1 && lv == math.MinInt64) {
					return 0, fmt.Errorf("integer overflow in %d * %d", lv, rv)
				}
				res := lv * rv
				if res/lv != rv {
					return 0, fmt.Errorf("integer overflow in %d * %d", lv, rv)
				}
				return res, nil
			}
			return 0, nil
		case "/":
			if rv == 0 {
				return 0, fmt.Errorf("division by zero in protocol expression")
			}
			if lv == math.MinInt64 && rv == -1 {
				return 0, fmt.Errorf("integer overflow in %d / -1", lv)
			}
			return lv / rv, nil
		case "%":
			if rv == 0 {
				return 0, fmt.Errorf("modulo by zero in protocol expression")
			}
			if lv == math.MinInt64 && rv == -1 {
				return 0, fmt.Errorf("integer overflow in %d %% -1", lv)
			}
			return lv % rv, nil
		case "&":
			return lv & rv, nil
		case "|":
			return lv | rv, nil
		case "^":
			return lv ^ rv, nil
		case "<<":
			if rv < 0 || rv >= 63 {
				return 0, fmt.Errorf("shift amount %d out of range [0..62]", rv)
			}
			res := lv << uint(rv)
			if res>>uint(rv) != lv {
				return 0, fmt.Errorf("integer overflow in %d << %d", lv, rv)
			}
			return res, nil
		case ">>":
			if rv < 0 || rv >= 63 {
				return 0, fmt.Errorf("shift amount %d out of range [0..62]", rv)
			}
			return lv >> uint(rv), nil
		case "==":
			return boolToInt(lv == rv), nil
		case "!=":
			return boolToInt(lv != rv), nil
		case "<":
			return boolToInt(lv < rv), nil
		case "<=":
			return boolToInt(lv <= rv), nil
		case ">":
			return boolToInt(lv > rv), nil
		case ">=":
			return boolToInt(lv >= rv), nil
		}
		return 0, fmt.Errorf("unsupported binary op %q", x.Op)
	default:
		return 0, fmt.Errorf("unsupported expression %T", e)
	}
}

func boolToInt(b bool) int64 {
	if b {
		return 1
	}
	return 0
}
