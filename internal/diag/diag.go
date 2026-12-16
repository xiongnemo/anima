// Package diag produces the stable, machine-readable diagnostics protocol
// (`anima.diagnostics/v2`) used by `anima check --json` and external
// AI verification/repair loops.
package diag

import (
	"fmt"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/dist"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/rel"
	"github.com/xiongnemo/anima/internal/verify/spark"
)

const Schema = "anima.diagnostics/v2"

// Kernel names are stable identifiers.
const (
	KernelParser    = "parser"
	KernelSema      = "sema"
	KernelSpark     = "spark"
	KernelLTS       = "lts"
	KernelTypestate = "typestate"
	KernelPetri     = "petri"
	KernelRel       = "rel"
	KernelDist      = "dist"
)

type Location struct {
	File string `json:"file"`
	Line int    `json:"line"`
	Col  int    `json:"col"`
}

type TraceStep struct {
	Index  int    `json:"index"`
	Actor  string `json:"actor,omitempty"`
	Target string `json:"target,omitempty"`
	FromID *int   `json:"from_id,omitempty"`
	ToID   *int   `json:"to_id,omitempty"`
	Action string `json:"action"`
	Kind   string `json:"kind,omitempty"`
	Detail string `json:"detail,omitempty"`
}

// Counterexample is a kernel-independent witness of a failed check.
// Exactly one of Assignment, Trace, or Instance is populated, selected by Kind.
type Counterexample struct {
	Kind       string           `json:"kind"` // "assignment" | "trace" | "instance"
	Assignment map[string]int64 `json:"assignment,omitempty"`
	// JS numbers cannot represent all int64 witnesses.
	Exact      map[string]string `json:"assignment_exact,omitempty"`
	Trace      []TraceStep       `json:"trace,omitempty"`
	CycleStart *int              `json:"cycle_start,omitempty"`
	Instance   string            `json:"instance,omitempty"`
	Graph      *rel.Instance     `json:"graph,omitempty"`
}

type Suggestion struct {
	Line   int    `json:"line"`
	Insert string `json:"insert"`
}

type Diagnostic struct {
	ID             string          `json:"id"`
	Kernel         string          `json:"kernel"`
	Severity       string          `json:"severity"` // "error"
	Status         string          `json:"status"`   // "failed" | "unknown" | "error"
	Code           string          `json:"code"`
	Scope          string          `json:"scope,omitempty"`
	Message        string          `json:"message"`
	Location       *Location       `json:"location,omitempty"`
	Formula        string          `json:"formula,omitempty"`
	Counterexample *Counterexample `json:"counterexample,omitempty"`
	Suggestion     *Suggestion     `json:"suggestion,omitempty"`
}

const (
	Proved        = "proved"
	Bounded       = "bounded_pass"
	NotApplicable = "not_applicable"
	Failed        = "failed"
	Unknown       = "unknown"
)

type KernelSummary struct {
	Status  string `json:"status"`
	Checked int    `json:"bounded_pass,omitempty"`
	Proved  int    `json:"proved"`
	Failed  int    `json:"failed"`
	Unknown int    `json:"unknown"`
}

type Report struct {
	Schema      string                   `json:"schema"`
	File        string                   `json:"file"`
	OK          bool                     `json:"ok"`
	Stage       string                   `json:"stage"` // "parse" | "sema" | "verify"
	Summary     map[string]KernelSummary `json:"summary"`
	Diagnostics []Diagnostic             `json:"diagnostics"`
}

var errLocRe = regexp.MustCompile(`^(?:parse error: |semantic error: )?(?:in imported module [^:]+:\s*)?(.+?\.anm):(\d+):(\d+):\s*(.+)$`)

func locFromSpan(sp ast.Span) *Location {
	if sp.Line == 0 && sp.File == "" {
		return nil
	}
	return &Location{File: sp.File, Line: sp.Line, Col: sp.Col}
}

func FrontendDiagnostic(kernel, code string, err error) Diagnostic {
	d := Diagnostic{Kernel: kernel, Severity: "error", Status: "error", Code: code, Message: err.Error()}
	if m := errLocRe.FindStringSubmatch(err.Error()); m != nil {
		line, _ := strconv.Atoi(m[2])
		col, _ := strconv.Atoi(m[3])
		d.Location = &Location{File: m[1], Line: line, Col: col}
		d.Message = m[4]
	}
	return d
}

// Check runs the full frontend and all verification kernels on src.
func Check(filePath, src string, features ...string) *Report {
	rep := &Report{Schema: Schema, File: filePath, Summary: map[string]KernelSummary{}, Diagnostics: []Diagnostic{}}
	prog, err := loader.LoadConfigured(filePath, src, "", features)
	if err != nil {
		rep.Stage = "parse"
		rep.Diagnostics = append(rep.Diagnostics, FrontendDiagnostic(KernelParser, "parse_error", err))
		Finalize(rep)
		return rep
	}
	info, err := sema.Check(prog)
	if err != nil {
		rep.Stage = "sema"
		rep.Diagnostics = append(rep.Diagnostics, FrontendDiagnostic(KernelSema, "semantic_error", err))
		Finalize(rep)
		return rep
	}
	return Verification(filePath, src, prog, spark.Verify(info), lts.Verify(info), petri.Verify(info), rel.Verify(info), dist.Verify(info))
}

func Verification(file, src string, prog *ast.Program, sp *spark.Report, lr *lts.Report, pr *petri.Report, rr *rel.Report, dr *dist.Report) *Report {
	rep := &Report{Schema: Schema, File: file, Stage: "verify", Summary: map[string]KernelSummary{}, Diagnostics: []Diagnostic{}}
	FromReports(rep, sp, lr, pr, rr, dr)
	for i := range rep.Diagnostics {
		d := &rep.Diagnostics[i]
		if d.Code == "spark_div_nonzero" && d.Status == Failed && d.Location != nil {
			d.Suggestion = nonzeroGuard(file, src, prog, d.Location)
		}
	}
	Finalize(rep)
	return rep
}

// Suggest an explicit domain change only for a direct parameter divisor
// in a single-return function. Never silently weaken an existing contract.
func nonzeroGuard(file, src string, prog *ast.Program, loc *Location) *Suggestion {
	// The browser has no working directory for filepath.Abs.
	if file != loc.File {
		path, err := filepath.Abs(file)
		origin, err2 := filepath.Abs(loc.File)
		if err != nil || err2 != nil || path != origin {
			return nil
		}
	}
	for _, decl := range prog.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Span.File != loc.File || len(fn.Body) != 1 || len(fn.Requires)+len(fn.Ensures) > 0 || fn.Decreases != nil {
			continue
		}
		ret, ok := fn.Body[0].(*ast.ReturnStmt)
		if !ok || ret.Span.Line != fn.Span.Line+1 {
			continue
		}
		op, ok := ret.Value.(*ast.BinaryExpr)
		if !ok || op.Span.Line != loc.Line || op.Span.Col != loc.Col || (op.Op != "/" && op.Op != "%") {
			continue
		}
		id, ok := op.Right.(*ast.Ident)
		if !ok {
			continue
		}
		lines := strings.Split(src, "\n")
		if ret.Span.Line > len(lines) {
			return nil
		}
		line := lines[ret.Span.Line-1]
		indent := line[:len(line)-len(strings.TrimLeft(line, " \t"))]
		for _, param := range fn.Params {
			if param.Name == id.Name {
				return &Suggestion{Line: ret.Span.Line, Insert: indent + "requires: " + id.Name + " != 0\n"}
			}
		}
	}
	return nil
}

// FromReports appends diagnostics and summaries from kernel reports.
func FromReports(rep *Report, sp *spark.Report, lr *lts.Report, pr *petri.Report, rr *rel.Report, dr *dist.Report) {
	if sp != nil {
		rep.Summary[KernelSpark] = KernelSummary{Proved: sp.Proved, Failed: sp.Failed, Unknown: sp.Unknown}
		for _, vc := range sp.VCs {
			if vc.Status == spark.VCProved {
				continue
			}
			d := Diagnostic{
				Kernel:   KernelSpark,
				Severity: "error",
				Status:   "failed",
				Code:     sparkCode(vc.Name),
				Scope:    vc.Name,
				Message:  vc.Explain,
				Location: locFromSpan(vc.Span),
				Formula:  vc.Formula,
			}
			if vc.Span.Expansion != "" {
				d.Message += " (expanded from " + vc.Span.Expansion + ")"
			}
			if vc.Status == spark.VCUnknown {
				d.Status = "unknown"
			}
			if len(vc.Counterexample) > 0 {
				asg := make(map[string]int64, len(vc.Counterexample))
				for k, v := range vc.Counterexample {
					asg[k] = v
				}
				exact := map[string]string{}
				for k, v := range asg {
					exact[k] = strconv.FormatInt(v, 10)
				}
				d.Counterexample = &Counterexample{Kind: "assignment", Assignment: asg, Exact: exact}
			}
			rep.Diagnostics = append(rep.Diagnostics, d)
		}
	}
	if lr != nil {
		var ls KernelSummary
		for _, e := range lr.BuildErrors {
			d := FrontendDiagnostic(KernelLTS, "lts_build_error", fmt.Errorf("%s", e))
			if strings.HasPrefix(e, "LTS state space exceeded") {
				ls.Unknown++
				d.Status = Unknown
			} else {
				ls.Failed++
				d.Status = Failed
			}
			rep.Diagnostics = append(rep.Diagnostics, d)
		}
		for _, te := range lr.TypestateErrors {
			rep.Diagnostics = append(rep.Diagnostics, Diagnostic{
				Kernel: KernelTypestate, Severity: "error", Status: "failed", Code: "typestate_violation",
				Message: te.Message, Location: locFromSpan(te.Span),
			})
		}
		if len(lr.TypestateErrors) > 0 {
			ls.Failed += len(lr.TypestateErrors)
		}
		for _, s := range lr.Systems {
			ls.Proved += len(s.ChecksRun) - len(s.Failures)
			if ls.Proved < 0 {
				ls.Proved = 0
			}
			for _, f := range s.Failures {
				ls.Failed++
				cex := &Counterexample{Kind: "trace"}
				for i, st := range f.Steps {
					cex.Trace = append(cex.Trace, TraceStep{Index: i, Action: st.Action, Actor: st.Actor, Target: st.Receiver, Detail: st.StateStr, FromID: &st.FromID, ToID: &st.ToID})
				}
				if f.CycleStartIdx >= 0 {
					c := f.CycleStartIdx
					cex.CycleStart = &c
				}
				rep.Diagnostics = append(rep.Diagnostics, Diagnostic{
					Kernel: KernelLTS, Severity: "error", Status: "failed", Code: ltsCode(f.Violation),
					Scope: s.SystemName, Message: f.Title + ": " + f.Violation, Counterexample: cex, Location: locFromSpan(f.Span),
				})
			}
		}
		rep.Summary[KernelLTS] = ls
	}
	if pr != nil {
		var ps KernelSummary
		for _, e := range pr.CallErrors {
			ps.Failed++
			d := FrontendDiagnostic(KernelPetri, "petri_call_error", fmt.Errorf("%s", e))
			d.Status = Failed
			rep.Diagnostics = append(rep.Diagnostics, d)
		}
		for _, w := range pr.Workflows {
			if len(w.Errors) == 0 {
				ps.Proved++
				continue
			}
			for idx, e := range w.Errors {
				status := Failed
				if strings.HasPrefix(e, "reachability graph exceeded") {
					ps.Unknown++
					status = Unknown
				} else {
					ps.Failed++
				}
				var cex *Counterexample
				if path, ok := w.Traces[idx]; ok {
					cex = &Counterexample{Kind: "trace"}
					for i, step := range path {
						cex.Trace = append(cex.Trace, TraceStep{Index: i, Kind: "fire", Action: step.Transition, FromID: &step.From, ToID: &step.To, Detail: step.Marking})
					}
				}
				rep.Diagnostics = append(rep.Diagnostics, Diagnostic{
					Kernel: KernelPetri, Severity: "error", Status: status, Code: "workflow_unsound",
					Scope: w.Name, Message: e, Location: locFromSpan(w.Span), Counterexample: cex,
				})
			}
		}
		rep.Summary[KernelPetri] = ps
	}
	if rr != nil {
		rep.Summary[KernelRel] = KernelSummary{Checked: rr.Proved, Failed: rr.Failed}
		for _, m := range rr.Models {
			for _, c := range m.Checks {
				if c.Status == rel.StatusProved {
					continue
				}
				d := Diagnostic{
					Kernel: KernelRel, Severity: "error", Status: "failed", Code: "rel_" + c.Kind + "_failed",
					Scope: c.Name, Message: c.Explain, Location: locFromSpan(c.Span),
				}
				if c.Witness != "" {
					d.Counterexample = &Counterexample{Kind: "instance", Instance: c.Witness, Graph: c.Graph}
				}
				rep.Diagnostics = append(rep.Diagnostics, d)
			}
		}
	}
	if dr != nil {
		rep.Summary[KernelDist] = KernelSummary{Checked: dr.Proved, Failed: dr.Failed, Unknown: dr.Unknown}
		for _, p := range dr.Protocols {
			for _, c := range p.Checks {
				if c.Status == dist.StatusProved {
					continue
				}
				d := Diagnostic{
					Kernel: KernelDist, Severity: "error", Status: "failed", Code: "protocol_" + c.Kind + "_failed",
					Scope: p.Name + "." + c.Name, Message: c.Explain, Location: locFromSpan(c.Span),
				}
				if c.Status != dist.StatusFailed {
					d.Status = "unknown"
				}
				if c.Trace != nil {
					cex := &Counterexample{Kind: "trace"}
					for i, st := range c.Trace.Steps {
						cex.Trace = append(cex.Trace, TraceStep{Index: i, Actor: st.Actor, Target: st.Target, Action: st.Action, Kind: st.Kind, Detail: st.Message})
					}
					d.Counterexample = cex
				}
				rep.Diagnostics = append(rep.Diagnostics, d)
			}
		}
	}
	for k, sum := range rep.Summary {
		switch {
		case sum.Failed > 0:
			sum.Status = Failed
		case sum.Unknown > 0:
			sum.Status = Unknown
		case sum.Checked > 0:
			sum.Status = Bounded
		case sum.Proved > 0 || (k == KernelLTS && lr != nil && lr.TypestateChecked) || (k == KernelPetri && pr != nil && pr.FuturesChecked):
			sum.Status = Proved
		default:
			sum.Status = NotApplicable
		}
		rep.Summary[k] = sum
	}
}

func Finalize(rep *Report) {
	sort.SliceStable(rep.Diagnostics, func(i, j int) bool {
		a, b := rep.Diagnostics[i], rep.Diagnostics[j]
		if a.Kernel != b.Kernel {
			return kernelOrder(a.Kernel) < kernelOrder(b.Kernel)
		}
		la, lb := 0, 0
		if a.Location != nil {
			la = a.Location.Line
		}
		if b.Location != nil {
			lb = b.Location.Line
		}
		return la < lb
	})
	for i := range rep.Diagnostics {
		rep.Diagnostics[i].ID = fmt.Sprintf("%s-%03d", rep.Diagnostics[i].Kernel, i+1)
		if rep.Diagnostics[i].Location != nil && rep.Diagnostics[i].Location.File != "" {
			rep.Diagnostics[i].Location.File = filepath.ToSlash(rep.Diagnostics[i].Location.File)
		}
	}
	rep.OK = len(rep.Diagnostics) == 0 && rep.Stage == "verify"
	for _, key := range []string{KernelSpark, KernelLTS, KernelPetri, KernelRel, KernelDist} {
		switch rep.Summary[key].Status {
		case Proved, Bounded, NotApplicable:
		default:
			rep.OK = false
		}
	}
}

func kernelOrder(k string) int {
	switch k {
	case KernelParser:
		return 0
	case KernelSema:
		return 1
	case KernelSpark:
		return 2
	case KernelLTS:
		return 3
	case KernelTypestate:
		return 4
	case KernelPetri:
		return 5
	case KernelRel:
		return 6
	case KernelDist:
		return 7
	}
	return 8
}

func sparkCode(vcName string) string {
	if idx := strings.LastIndexByte(vcName, '.'); idx >= 0 {
		vcName = vcName[idx+1:]
	}
	n := strings.ToLower(vcName)
	switch {
	case n == "div_nonzero":
		return "spark_div_nonzero"
	case n == "int64_overflow" || strings.HasSuffix(n, "_overflow"):
		return "spark_overflow"
	case n == "requires_satisfiable" || n == "invariant_satisfiable":
		return "spark_vacuity"
	case strings.HasPrefix(n, "loop_decreases_") || strings.HasPrefix(n, "rec_decreases_"):
		return "spark_termination"
	case strings.HasPrefix(n, "loop_inv_"):
		return "spark_loop_invariant"
	case strings.HasPrefix(n, "ensures_"):
		return "spark_postcondition"
	case strings.HasPrefix(n, "call_") && strings.Contains(n, "_requires_"):
		return "spark_precondition"
	case strings.HasSuffix(n, "_invariant") ||
		(strings.HasPrefix(n, "construct_") && strings.Contains(n, "_inv_")) ||
		(strings.HasPrefix(n, "entity_") && strings.Contains(n, "_invariant_")):
		return "spark_invariant"
	case strings.HasSuffix(n, "_range") || strings.HasSuffix(n, "_bounds") ||
		strings.HasPrefix(n, "let_") || strings.HasPrefix(n, "assign_") || strings.HasPrefix(n, "index_"):
		return "spark_bounds"
	}
	return "spark_vc_failed"
}

func ltsCode(violation string) string {
	v := strings.ToUpper(strings.TrimSpace(violation))
	switch {
	case strings.HasPrefix(v, "LTL"):
		return "lts_ltl"
	case strings.HasPrefix(v, "DEADLOCK"):
		return "lts_deadlock"
	case strings.HasPrefix(v, "PROGRESS"):
		return "lts_progress"
	case strings.HasPrefix(v, "SAFETY") || strings.HasPrefix(v, "PROPERTY") || strings.Contains(v, "ERROR"):
		return "lts_safety"
	}
	return "lts_check_failed"
}
