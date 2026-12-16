package petri

import (
	"fmt"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/sema"
)

type RGEdge struct {
	TransID int
	Target  int
}

type MarkingStep struct {
	From, To            int
	Transition, Marking string
}

type WorkflowResult struct {
	Span              ast.Span
	Name              string
	Places            int
	Transitions       int
	ReachableMarkings int
	Bounded           bool
	OneSafe           bool
	StructurallyWF    bool
	OptionToComplete  bool
	ProperCompletion  bool
	NoDeadTransitions bool
	Dead              []string // the transitions that never fire
	ShortCircuitL4    bool
	Sound             bool
	Net               *PetriNet
	Errors            []string
	Traces            map[int][]MarkingStep // indexed by error
}

type Report struct {
	FuturesChecked bool
	Workflows      []WorkflowResult
	CallErrors     []string
}

func (r *Report) OK() bool {
	if len(r.CallErrors) > 0 {
		return false
	}
	for _, w := range r.Workflows {
		if len(w.Errors) != 0 || (!w.Sound && wantsSound(w.Net)) {
			return false
		}
		if !w.Bounded || !w.OptionToComplete || !w.ProperCompletion || !w.NoDeadTransitions {
			return false
		}
		if wants1Safe(w.Net) && !w.OneSafe {
			return false
		}
	}
	return true
}

func (r *Report) Errors() []string {
	var out []string
	out = append(out, r.CallErrors...)
	for _, w := range r.Workflows {
		for _, e := range w.Errors {
			out = append(out, fmt.Sprintf("workflow %s: %s", w.Name, e))
		}
	}
	return out
}

func wantsSound(net *PetriNet) bool {
	if net == nil || len(net.VerifyFlags) == 0 {
		return true
	}
	for _, f := range net.VerifyFlags {
		if f == "sound" {
			return true
		}
	}
	return true
}

func wants1Safe(net *PetriNet) bool {
	if net == nil {
		return false
	}
	for _, f := range net.VerifyFlags {
		if f == "1_safe" {
			return true
		}
	}
	return false
}

// Verify compiles all workflows into WF-Nets, runs Karp-Miller Coverability,
// van der Aalst Soundness (Option to complete, Proper completion, Dead transitions),
// and cross-validates using the Short-Circuit Theorem (N-bar bounded & L4-live).
// Also verifies async Future/ThreadPool conservation in procedural functions.
func Verify(info *sema.ProgramInfo) *Report {
	rep := &Report{}

	for _, d := range info.Program.Decls {
		switch node := d.(type) {
		case *ast.WorkflowDecl:
			wr := verifyWorkflow(node)
			wr.Span = node.Span
			rep.Workflows = append(rep.Workflows, wr)
		case *ast.FuncDecl:
			errs, checked := checkAsyncResourceFutures(info, node)
			rep.FuturesChecked = rep.FuturesChecked || checked
			rep.CallErrors = append(rep.CallErrors, errs...)
		}
	}
	return rep
}

func verifyWorkflow(wf *ast.WorkflowDecl) WorkflowResult {
	net, err := CompileWorkflow(wf)
	if err != nil {
		return WorkflowResult{Name: wf.Name, Errors: []string{err.Error()}}
	}

	wr := WorkflowResult{
		Name:        wf.Name,
		Places:      len(net.Places),
		Transitions: len(net.Transitions),
		Net:         net,
	}

	// 1. Structural WF-Net check: every non-pool node lies on a directed path start -> done
	wr.StructurallyWF = checkStructuralWF(net)

	// 2. Karp-Miller Coverability Tree for Boundedness & 1-Safety
	cov := ComputeCoverability(net)
	wr.Bounded = cov.Bounded
	wr.OneSafe = cov.OneSafe
	if !cov.Bounded {
		wr.Errors = append(wr.Errors, fmt.Sprintf("UNBOUNDED (omega detected at places: %s)", strings.Join(cov.UnboundedPlaces, ", ")))
		return wr
	}
	if wants1Safe(net) && !cov.OneSafe {
		wr.Errors = append(wr.Errors, "NOT 1-SAFE: a control place can accumulate > 1 token concurrently")
	}

	// 3. Build Reachability Graph RG(N, M0)
	markings, edges, markIdx, ok := buildReachabilityGraph(net, 50_000)
	wr.ReachableMarkings = len(markings)
	if !ok {
		wr.Errors = append(wr.Errors, "reachability graph exceeded 50,000 markings")
		return wr
	}

	targetKey := markKey(net.TargetMark)
	targetIdx, targetReachable := markIdx[targetKey]
	recordPath := func(mid int) {
		if wr.Traces == nil {
			wr.Traces = make(map[int][]MarkingStep)
		}
		wr.Traces[len(wr.Errors)] = markingPath(net, markings, edges, mid)
	}

	// 4. Law 1: Proper Completion — whenever done >= 1, M MUST equal TargetMark (zero orphan tokens & all pools returned!)
	properOK := true
	for mid, m := range markings {
		if m[net.DonePlace] >= 1 && !equalMarkings(m, net.TargetMark) {
			properOK = false
			recordPath(mid)
			wr.Errors = append(wr.Errors, fmt.Sprintf("IMPROPER COMPLETION at marking #%d [%s]: token reached 'done' while residual/pool tokens remain or done > 1",
				mid, formatMarking(net, m)))
			break
		}
	}
	wr.ProperCompletion = properOK

	// 5. Law 2: Option to Complete — every reachable marking M can reach TargetMark!
	optOK := targetReachable
	if !targetReachable {
		for mid := range markings {
			if len(edges[mid]) == 0 {
				recordPath(mid)
				break
			}
		}
		wr.Errors = append(wr.Errors, "OPTION TO COMPLETE VIOLATED: clean final marking 'done' (with full pools restored) is unreachable")
	} else {
		canReachTarget := reverseReachable(len(markings), edges, targetIdx)
		for mid, m := range markings {
			if !canReachTarget[mid] {
				optOK = false
				recordPath(mid)
				wr.Errors = append(wr.Errors, fmt.Sprintf("OPTION TO COMPLETE VIOLATED (deadlock/livelock) at marking #%d [%s]: cannot reach clean completion",
					mid, formatMarking(net, m)))
				break
			}
		}
	}
	wr.OptionToComplete = optOK

	// 6. Law 3: No Dead Transitions (L1-Liveness)
	fired := make([]bool, len(net.Transitions))
	for _, es := range edges {
		for _, e := range es {
			fired[e.TransID] = true
		}
	}
	noDead := true
	for tid, tr := range net.Transitions {
		if !fired[tid] {
			noDead = false
			wr.Dead = append(wr.Dead, tr.Name)
			wr.Errors = append(wr.Errors, fmt.Sprintf("DEAD TRANSITION %q never fires in any reachable execution", tr.Name))
		}
	}
	wr.NoDeadTransitions = noDead

	// 7. Short-Circuit Theorem (N-bar = N union {t*: done -> start}):
	// N is Sound iff N-bar is Bounded AND L4-Live!
	var exhausted bool
	wr.ShortCircuitL4, exhausted = verifyShortCircuitL4(net)
	if exhausted {
		wr.Errors = append(wr.Errors, "reachability graph exceeded 50,000 markings in short-circuit check")
	} else if !wr.ShortCircuitL4 && len(wr.Errors) == 0 {
		wr.Errors = append(wr.Errors, "SHORT-CIRCUIT THEOREM VIOLATED: N-bar is not bounded & L4-live")
	}

	wr.Sound = wr.Bounded && wr.ProperCompletion && wr.OptionToComplete && wr.NoDeadTransitions && wr.ShortCircuitL4
	return wr
}

func checkStructuralWF(net *PetriNet) bool {
	// Forward adjacency (place <-> transition) ignoring PoolPlaces
	numP := len(net.Places)
	numT := len(net.Transitions)
	adj := map[int][]int{} // node 0..numP-1 = places, numP..numP+numT-1 = transitions
	rev := map[int][]int{}
	isPool := map[int]bool{}
	for _, pid := range net.PoolPlaces {
		isPool[pid] = true
	}
	for tid, tr := range net.Transitions {
		tnode := numP + tid
		for p, w := range tr.Pre {
			if w > 0 && !isPool[p] {
				adj[p] = append(adj[p], tnode)
				rev[tnode] = append(rev[tnode], p)
			}
		}
		for p, w := range tr.Post {
			if w > 0 && !isPool[p] {
				adj[tnode] = append(adj[tnode], p)
				rev[p] = append(rev[p], tnode)
			}
		}
	}
	reachStart := bfsNodes(net.StartPlace, adj)
	reachDone := bfsNodes(net.DonePlace, rev)
	for pid := 0; pid < numP; pid++ {
		if isPool[pid] {
			continue
		}
		if !reachStart[pid] || !reachDone[pid] {
			return false
		}
	}
	for tid := 0; tid < numT; tid++ {
		tnode := numP + tid
		if !reachStart[tnode] || !reachDone[tnode] {
			return false
		}
	}
	return true
}

func bfsNodes(start int, adj map[int][]int) map[int]bool {
	vis := map[int]bool{start: true}
	q := []int{start}
	for len(q) > 0 {
		u := q[0]
		q = q[1:]
		for _, v := range adj[u] {
			if !vis[v] {
				vis[v] = true
				q = append(q, v)
			}
		}
	}
	return vis
}

func buildReachabilityGraph(net *PetriNet, maxStates int) ([][]int, map[int][]RGEdge, map[string]int, bool) {
	markings := [][]int{append([]int{}, net.InitMarking...)}
	edges := map[int][]RGEdge{}
	markIdx := map[string]int{markKey(net.InitMarking): 0}
	q := []int{0}

	for len(q) > 0 {
		curID := q[0]
		q = q[1:]
		m := markings[curID]
		for _, tr := range net.Transitions {
			if !isEnabled(m, tr) {
				continue
			}
			nm := fireMarking(m, tr)
			k := markKey(nm)
			dstID, exists := markIdx[k]
			if !exists {
				if len(markings) >= maxStates {
					return markings, edges, markIdx, false
				}
				dstID = len(markings)
				markings = append(markings, nm)
				markIdx[k] = dstID
				q = append(q, dstID)
			}
			edges[curID] = append(edges[curID], RGEdge{TransID: tr.ID, Target: dstID})
		}
	}
	return markings, edges, markIdx, true
}

// Markings are numbered in BFS order. The first incoming edge from
// a lower-numbered marking reconstructs a shortest path on failure.
func markingPath(net *PetriNet, markings [][]int, edges map[int][]RGEdge, dst int) []MarkingStep {
	type predecessor struct{ from, transition int }
	parent := make(map[int]predecessor, dst)
	for from := 0; from < dst; from++ {
		for _, e := range edges[from] {
			if _, seen := parent[e.Target]; e.Target > from && e.Target <= dst && !seen {
				parent[e.Target] = predecessor{from, e.TransID}
			}
		}
	}
	var trace []MarkingStep
	for dst > 0 {
		p := parent[dst]
		trace = append(trace, MarkingStep{From: p.from, To: dst, Transition: net.Transitions[p.transition].Name, Marking: formatMarking(net, markings[dst])})
		dst = p.from
	}
	slices.Reverse(trace)
	return trace
}

func verifyShortCircuitL4(orig *PetriNet) (live, exhausted bool) {
	// Clone PetriNet and add t*: done -> start
	sc := &PetriNet{
		Name:        orig.Name + "_shortcircuit",
		Places:      append([]Place{}, orig.Places...),
		Transitions: append([]Transition{}, orig.Transitions...),
		StartPlace:  orig.StartPlace,
		DonePlace:   orig.DonePlace,
		PoolPlaces:  append([]int{}, orig.PoolPlaces...),
		InitMarking: append([]int{}, orig.InitMarking...),
		TargetMark:  append([]int{}, orig.TargetMark...),
	}
	sc.addTrans("t_short_circuit", TransShortCircuit,
		map[int]int{sc.DonePlace: 1},
		map[int]int{sc.StartPlace: 1},
	)

	cov := ComputeCoverability(sc)
	if !cov.Bounded {
		return false, false
	}

	markings, edges, _, ok := buildReachabilityGraph(sc, 50_000)
	if !ok {
		return false, true
	}

	// Run Tarjan SCC on RG(N-bar).
	// N-bar is L4-live iff every Terminal SCC contains transitions firing ALL transitions of N-bar!
	n := len(markings)
	index := make([]int, n)
	low := make([]int, n)
	onStack := make([]bool, n)
	for i := range index {
		index[i] = -1
	}
	curIdx := 0
	var stack []int
	var sccs [][]int
	var strongConnect func(int)
	strongConnect = func(v int) {
		index[v] = curIdx
		low[v] = curIdx
		curIdx++
		stack = append(stack, v)
		onStack[v] = true
		for _, e := range edges[v] {
			if index[e.Target] == -1 {
				strongConnect(e.Target)
				if low[e.Target] < low[v] {
					low[v] = low[e.Target]
				}
			} else if onStack[e.Target] && index[e.Target] < low[v] {
				low[v] = index[e.Target]
			}
		}
		if low[v] == index[v] {
			var comp []int
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				comp = append(comp, w)
				if w == v {
					break
				}
			}
			sccs = append(sccs, comp)
		}
	}
	strongConnect(0)

	compID := make([]int, n)
	for cid, comp := range sccs {
		for _, v := range comp {
			compID[v] = cid
		}
	}

	for cid, comp := range sccs {
		hasOut := false
		firedInSCC := make([]bool, len(sc.Transitions))
		for _, u := range comp {
			for _, e := range edges[u] {
				if compID[e.Target] != cid {
					hasOut = true
				} else {
					firedInSCC[e.TransID] = true
				}
			}
		}
		if !hasOut {
			// Terminal SCC must fire ALL transitions of sc (L4-liveness)
			for _, f := range firedInSCC {
				if !f {
					return false, false
				}
			}
		}
	}
	return true, false
}

func reverseReachable(n int, edges map[int][]RGEdge, target int) []bool {
	rev := make([][]int, n)
	for u, es := range edges {
		for _, e := range es {
			rev[e.Target] = append(rev[e.Target], u)
		}
	}
	reach := make([]bool, n)
	reach[target] = true
	q := []int{target}
	for len(q) > 0 {
		v := q[0]
		q = q[1:]
		for _, u := range rev[v] {
			if !reach[u] {
				reach[u] = true
				q = append(q, u)
			}
		}
	}
	return reach
}

func markKey(m []int) string {
	var sb strings.Builder
	for i, v := range m {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(strconv.Itoa(v))
	}
	return sb.String()
}

func formatMarking(net *PetriNet, m []int) string {
	var parts []string
	for i, tok := range m {
		if tok > 0 {
			parts = append(parts, fmt.Sprintf("%s=%d", net.Places[i].Name, tok))
		}
	}
	return strings.Join(parts, ", ")
}

// checkAsyncResourceFutures checks the futures a function makes.
//
// A task given to a pool is waited for by the shutdown of that pool, which
// the ownership checker proves on every path. So its future need not be
// awaited: one given a name is awaited or gathered somewhere in the function
// (outside any closure), and one that is not wanted is written
// `_ = pool.submit(...)`.
//
// Nothing else waits for a request started by get_async: its future is
// awaited or gathered on every path, before the function returns and before
// its name is given another value.
func checkAsyncResourceFutures(info *sema.ProgramInfo, fn *ast.FuncDecl) ([]string, bool) {
	c := &futureCheck{info: info, fn: fn.Name, awaited: map[string]bool{}, seen: map[string]bool{}}
	st := newPending()
	if !c.block(fn.Body, st) {
		c.leak(st.open, "when the function ends")
	}
	for _, f := range c.tasks {
		if !c.awaited[f.name] {
			c.report(fmt.Sprintf("%s: Petri Future token leak in %s: %q created by async call was never awaited or gathered (write `_ = pool.submit(...)` to leave a task to the shutdown of its pool)", f.span, fn.Name, f.name))
		}
	}
	return c.errs, c.checked
}

// pendingFutures is what is known, where a statement is reached, of the
// requests started before it. open are those some path has not awaited yet.
// holders[r] are the names that hold r on every path on which r is still
// open: awaiting one of them ends the wait for r. A name holds one future on
// any one path, so an await never ends the wait for a request on a path
// where the name holds another.
type pendingFutures struct {
	// Distinct assignments can share one macro call's source coordinates.
	open    map[*ast.LetAssignStmt]string
	holders map[*ast.LetAssignStmt]map[string]bool
}

func newPending() *pendingFutures {
	return &pendingFutures{open: map[*ast.LetAssignStmt]string{}, holders: map[*ast.LetAssignStmt]map[string]bool{}}
}

func (p *pendingFutures) clone() *pendingFutures {
	cp := newPending()
	for sp, name := range p.open {
		cp.open[sp] = name
		cp.holders[sp] = map[string]bool{}
		for h := range p.holders[sp] {
			cp.holders[sp][h] = true
		}
	}
	return cp
}

// join is what is known where the paths meet: a request is open when a path
// left it open, and held by the names that hold it on each of those paths.
func join(paths []*pendingFutures) *pendingFutures {
	out := newPending()
	for _, q := range paths {
		for sp, name := range q.open {
			if _, seen := out.open[sp]; !seen {
				out.open[sp] = name
				out.holders[sp] = map[string]bool{}
				for h := range q.holders[sp] {
					out.holders[sp][h] = true
				}
				continue
			}
			for h := range out.holders[sp] {
				if !q.holders[sp][h] {
					delete(out.holders[sp], h)
				}
			}
		}
	}
	return out
}

func (p *pendingFutures) same(q *pendingFutures) bool {
	if len(p.open) != len(q.open) {
		return false
	}
	for sp := range p.open {
		if _, ok := q.open[sp]; !ok || len(p.holders[sp]) != len(q.holders[sp]) {
			return false
		}
		for h := range p.holders[sp] {
			if !q.holders[sp][h] {
				return false
			}
		}
	}
	return true
}

// await ends the wait for the requests name holds.
func (p *pendingFutures) await(name string) {
	for sp := range p.open {
		if p.holders[sp][name] {
			delete(p.open, sp)
			delete(p.holders, sp)
		}
	}
}

// assign gives name another value: what from holds when from is a name, a
// new request when made is set, anything else otherwise. It returns the
// requests that are still open and that no name holds any more.
func (p *pendingFutures) assign(name, from string, made *ast.LetAssignStmt) map[*ast.LetAssignStmt]string {
	lost := map[*ast.LetAssignStmt]string{}
	if name != "_" {
		for sp := range p.open {
			keeps := from != "" && from != name && p.holders[sp][from]
			if from == name {
				keeps = p.holders[sp][name]
			}
			if keeps {
				p.holders[sp][name] = true
				continue
			}
			if p.holders[sp][name] {
				delete(p.holders[sp], name)
				if len(p.holders[sp]) == 0 {
					lost[sp] = p.open[sp]
					delete(p.open, sp)
					delete(p.holders, sp)
				}
			}
		}
	}
	if made != nil {
		p.open[made] = name
		p.holders[made] = map[string]bool{name: true}
	}
	return lost
}

type namedFuture struct {
	name string
	span ast.Span
}

type futureCheck struct {
	checked bool
	info    *sema.ProgramInfo
	fn      string
	tasks   []namedFuture   // futures of pool tasks that were given a name
	awaited map[string]bool // names awaited or gathered outside a closure
	named   ast.Expr        // the call whose future the statement gives a name
	errs    []string
	seen    map[string]bool
}

func (c *futureCheck) report(msg string) {
	if !c.seen[msg] {
		c.seen[msg] = true
		c.errs = append(c.errs, msg)
	}
}

// leak reports the requests in open, which were not awaited.
func (c *futureCheck) leak(open map[*ast.LetAssignStmt]string, when string) {
	messages := make([]string, 0, len(open))
	for stmt, name := range open {
		messages = append(messages, fmt.Sprintf("%s: Petri Future token leak in %s: %q created by async call is not awaited or gathered %s", stmt.Span, c.fn, name, when))
	}
	sort.Strings(messages)
	for _, message := range messages {
		c.report(message)
	}
}

// exprs walks the expressions of a statement. An await or a gather that the
// statement always runs ends the wait for the requests its name holds: one
// in a closure, on the right of `and`, `or` or `implies`, or in an arm of a
// match expression may not run. A `?` may return early: the order in which
// the parts of a statement run is not the order they are written in (keyword
// arguments run in parameter order), so only an await inside what the `?` is
// applied to is known to have run by then. A name in a pattern is written,
// so it holds nothing known. A request is started where its future is given
// a name (c.named): anywhere else nothing could wait for it.
func (c *futureCheck) exprs(st *pendingFutures, nodes ...any) {
	maybe := map[any]bool{} // sub-expressions that may not run
	skipped := 0
	type ran struct {
		name   string
		inside []*ast.TryExpr // the `?` it is an operand of, outermost first
	}
	var awaits []ran
	var tries, inside []*ast.TryExpr
	unnamed := func(n any) {
		if x, ok := n.(*ast.CallExpr); ok && ast.Expr(x) != c.named && futureKind(c.info, x) == "request" {
			c.report(fmt.Sprintf("%s: Petri Future token leak in %s: the request started here is not given a name (f = ...get_async(...)), so nothing can wait for it", x.Span, c.fn))
		}
	}
	done := func(e ast.Expr) {
		id, ok := e.(*ast.Ident)
		if !ok {
			return
		}
		c.awaited[id.Name] = true
		if skipped == 0 {
			awaits = append(awaits, ran{id.Name, append([]*ast.TryExpr(nil), inside...)})
		}
	}
	for _, n := range nodes {
		visit(reflect.ValueOf(n), func(n any) bool {
			if maybe[n] {
				skipped++
			}
			switch x := n.(type) {
			case *ast.LambdaExpr:
				// A closure runs later, if at all.
				if maybe[n] {
					skipped--
				}
				visit(reflect.ValueOf(x.Body), func(n any) bool { unnamed(n); return true }, func(any) {})
				return false
			case *ast.BinaryExpr:
				if x.Op == "and" || x.Op == "or" || x.Op == "implies" {
					maybe[x.Right] = true
				}
			case *ast.MatchExpr:
				for _, arm := range x.Arms {
					if arm.Guard != nil {
						maybe[arm.Guard] = true
					}
					maybe[arm.Value] = true
				}
			case *ast.VarPat:
				c.leak(st.assign(x.Name, "", nil), "before the name is given another value")
			case *ast.TryExpr:
				tries = append(tries, x)
				inside = append(inside, x)
			case *ast.CallExpr:
				unnamed(n)
				fe, ok := x.Callee.(*ast.FieldExpr)
				if !ok {
					break
				}
				switch fe.Field {
				case "await":
					done(fe.Object)
				case "gather":
					for _, a := range x.Args {
						if ll, ok := a.Value.(*ast.ListLit); ok {
							for _, el := range ll.Elems {
								done(el)
							}
						}
					}
				}
			}
			return true
		}, func(n any) {
			if maybe[n] {
				skipped--
			}
			if _, ok := n.(*ast.TryExpr); ok {
				inside = inside[:len(inside)-1]
			}
		})
	}
	for _, try := range tries {
		before := st.clone()
		for _, a := range awaits {
			for _, t := range a.inside {
				if t == try {
					before.await(a.name)
				}
			}
		}
		c.leak(before.open, "where `?` may return early")
	}
	for _, a := range awaits {
		st.await(a.name)
	}
}

// block walks stmts on one path and reports whether every path through them
// returns.
func (c *futureCheck) block(stmts []ast.Stmt, st *pendingFutures) bool {
	for _, stmt := range stmts {
		switch s := stmt.(type) {
		case *ast.LetAssignStmt:
			c.named = s.Value
			c.exprs(st, s.Value)
			c.named = nil
			from := ""
			if id, ok := s.Value.(*ast.Ident); ok {
				// A second name for a future holds the same request.
				from = id.Name
			}
			var made *ast.LetAssignStmt
			kind := futureKind(c.info, s.Value)
			c.checked = c.checked || kind != ""
			switch {
			case kind == "task":
				if s.Name != "_" {
					c.tasks = append(c.tasks, namedFuture{s.Name, s.Span})
				}
			case kind == "request" && s.Name == "_":
				c.report(fmt.Sprintf("%s: Petri Future token leak in %s: the future made here is discarded and nothing waits for it", s.Span, c.fn))
			case kind == "request":
				made = s
			}
			c.leak(st.assign(s.Name, from, made), "before the name is given another value")

		case *ast.IfStmt:
			// A condition is only reached when those before it were false.
			var live []*pendingFutures
			for _, br := range s.Branches {
				c.exprs(st, br.Cond)
				b := st.clone()
				if !c.block(br.Body, b) {
					live = append(live, b)
				}
			}
			b := st.clone()
			if !c.block(s.Else, b) {
				live = append(live, b)
			}
			if len(live) == 0 {
				return true
			}
			*st = *join(live)

		case *ast.MatchStmt:
			c.exprs(st, s.Subject)
			var live []*pendingFutures
			for _, arm := range s.Arms {
				// The arm writes the names of its pattern, then runs its
				// guard; a later arm may be reached whether the guard ran
				// or not.
				b := st.clone()
				c.exprs(b, arm.Pattern)
				if arm.Guard != nil {
					c.exprs(b, arm.Guard)
				}
				if !c.block(arm.Body, b) {
					live = append(live, b)
				}
			}
			if len(s.Arms) == 0 {
				continue
			}
			if len(live) == 0 {
				return true
			}
			*st = *join(live)

		case *ast.WhileStmt:
			c.exprs(st, s.Cond)
			c.loop("", s.Body, st)

		case *ast.ForStmt:
			c.exprs(st, s.Iterable)
			c.loop(s.Var, s.Body, st)

		case *ast.ReturnStmt:
			c.exprs(st, s.Value)
			c.leak(st.open, "before this return")
			return true

		default:
			c.exprs(st, stmt)
		}
	}
	return false
}

// loop walks a loop body, which may run any number of times: a request it
// starts is awaited in the same pass, and an await in it does not count for
// a request started before the loop. What the body does to the names is
// followed until another pass changes nothing.
func (c *futureCheck) loop(loopVar string, body []ast.Stmt, st *pendingFutures) {
	for {
		b := st.clone()
		if loopVar != "" {
			c.leak(b.assign(loopVar, "", nil), "before the name is given another value")
		}
		c.block(body, b)
		made := map[*ast.LetAssignStmt]string{}
		for sp, name := range b.open {
			if _, before := st.open[sp]; !before {
				made[sp] = name
				delete(b.open, sp)
				delete(b.holders, sp)
			}
		}
		c.leak(made, "in the pass of the loop that makes it")
		after := join([]*pendingFutures{st, b})
		if after.same(st) {
			return
		}
		*st = *after
	}
}

// visit walks every AST node reachable from v, whatever statement or
// expression it is nested in: pre before the nodes inside it (which are
// skipped when it returns false), post after them.
func visit(v reflect.Value, pre func(any) bool, post func(any)) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			visit(v.Elem(), pre, post)
		}
	case reflect.Ptr:
		if !v.IsNil() && pre(v.Interface()) {
			visit(v.Elem(), pre, post)
			post(v.Interface())
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			visit(v.Field(i), pre, post)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			visit(v.Index(i), pre, post)
		}
	}
}

// futureKind tells what the future of the call e waits for: "task" for
// pool.submit(...), whose pool waits for it too, "request" for get_async(...),
// which nothing else waits for, and "" when e makes no future.
func futureKind(info *sema.ProgramInfo, e ast.Expr) string {
	ce, ok := e.(*ast.CallExpr)
	if !ok {
		return ""
	}
	fe, ok := ce.Callee.(*ast.FieldExpr)
	if !ok {
		return ""
	}
	if ht, ok := info.ExprTypes[fe.Object].(*sema.HandleType); ok {
		switch {
		case ht.Name == "conc.ThreadPool" && fe.Field == "submit":
			return "task"
		case ht.Name == "req.Session" && fe.Field == "get_async":
			return "request"
		}
		return ""
	}
	// A receiver sema could not type: go by the name of the method.
	switch fe.Field {
	case "submit":
		return "task"
	case "get_async":
		return "request"
	}
	return ""
}
