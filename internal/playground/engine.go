package playground

import (
	"bytes"
	"fmt"
	"strings"
	"time"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/diag"
	"github.com/xiongnemo/anima/internal/docgen"
	"github.com/xiongnemo/anima/internal/format"
	"github.com/xiongnemo/anima/internal/lint"
	"github.com/xiongnemo/anima/internal/parser"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/studio"
	"github.com/xiongnemo/anima/internal/verify/dist"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/rel"
	"github.com/xiongnemo/anima/internal/verify/spark"
	"github.com/xiongnemo/anima/internal/vm"
)

const (
	defaultFile    = "playground.anm"
	maxOutputBytes = 256 * 1024
)

// Request describes a single playground operation.
type Request struct {
	Action  string `json:"action"` // "run", "check", "format", "lint", "doc"
	Source  string `json:"source"`
	Stdin   string `json:"stdin,omitempty"`
	Explain bool   `json:"explain,omitempty"`
	Seed    int64  `json:"seed,omitempty"`
}

// KernelResult summarizes one formal verification kernel's outcome.
type KernelResult struct {
	Name    string `json:"name"`
	Status  string `json:"status"` // "pass", "fail"
	Summary string `json:"summary"`
}

// Response is returned as JSON to the browser UI.
type Response struct {
	OK          bool              `json:"ok"`
	Action      string            `json:"action"`
	Stage       string            `json:"stage,omitempty"`
	VerifyText  string            `json:"verify_text,omitempty"`
	Stdout      string            `json:"stdout,omitempty"`
	Stderr      string            `json:"stderr,omitempty"`
	Formatted   string            `json:"formatted,omitempty"`
	DocMarkdown string            `json:"doc_markdown,omitempty"`
	Kernels     []KernelResult    `json:"kernels,omitempty"`
	Diagnostics []diag.Diagnostic `json:"diagnostics,omitempty"`
	DurationMs  int64             `json:"duration_ms"`
}

type limitedWriter struct {
	buf       bytes.Buffer
	limit     int
	truncated bool
}

func (w *limitedWriter) Write(p []byte) (int, error) {
	rem := w.limit - w.buf.Len()
	if rem <= 0 {
		w.truncated = true
		return len(p), nil
	}
	if len(p) > rem {
		w.buf.Write(p[:rem])
		w.truncated = true
		return len(p), nil
	}
	return w.buf.Write(p)
}

func (w *limitedWriter) String() string {
	s := w.buf.String()
	if w.truncated {
		s += "\n... [output truncated at 256 KiB]\n"
	}
	return s
}

// Execute runs a playground action and always returns a structured Response
// (recovering from any unexpected panic so the WASM worker stays alive).
func Execute(req Request) (resp Response) {
	start := time.Now()
	resp.Action = req.Action
	defer func() {
		if r := recover(); r != nil {
			resp.OK = false
			resp.Stage = "internal"
			resp.Stderr = fmt.Sprintf("internal error: %v", r)
		}
		resp.DurationMs = time.Since(start).Milliseconds()
	}()

	switch req.Action {
	case "format":
		return execFormat(req)
	case "lint":
		return execLint(req)
	case "doc":
		return execDoc(req)
	case "check":
		return execVerifyAndRun(req, false)
	case "run", "":
		resp.Action = "run"
		return execVerifyAndRun(req, true)
	default:
		return Response{
			OK:     false,
			Action: req.Action,
			Stage:  "request",
			Stderr: fmt.Sprintf("unknown action %q (expected run, check, format, lint, or doc)", req.Action),
		}
	}
}

func execFormat(req Request) Response {
	formatted, err := format.Format(defaultFile, req.Source)
	if err != nil {
		return Response{
			OK:     false,
			Action: "format",
			Stage:  "parse",
			Stderr: err.Error(),
		}
	}
	return Response{
		OK:        true,
		Action:    "format",
		Stage:     "format",
		Formatted: formatted,
	}
}

func execLint(req Request) Response {
	findings, err := lint.AnalyzeSource(defaultFile, req.Source)
	if err != nil {
		return Response{
			OK:     false,
			Action: "lint",
			Stage:  "parse",
			Stderr: err.Error(),
		}
	}
	var out strings.Builder
	diags := make([]diag.Diagnostic, 0, len(findings))
	for _, f := range findings {
		fmt.Fprintf(&out, "%s:%d:%d: %s [%s] %s\n", defaultFile, f.Span.Line, f.Span.Col, f.Severity, f.Code, f.Message)
		diags = append(diags, diag.Diagnostic{
			Kernel:   "lint",
			Severity: string(f.Severity),
			Code:     f.Code,
			Message:  f.Message,
			Location: &diag.Location{
				File: defaultFile,
				Line: f.Span.Line,
				Col:  f.Span.Col,
			},
		})
	}
	if len(findings) == 0 {
		out.WriteString("0 lint warnings\n")
	}
	return Response{
		OK:          true,
		Action:      "lint",
		Stage:       "lint",
		VerifyText:  out.String(),
		Diagnostics: diags,
	}
}

func execDoc(req Request) Response {
	mod, err := docgen.BuildModuleDoc(defaultFile, req.Source)
	if err != nil {
		return Response{
			OK:     false,
			Action: "doc",
			Stage:  "parse",
			Stderr: err.Error(),
		}
	}
	return Response{
		OK:          true,
		Action:      "doc",
		Stage:       "doc",
		DocMarkdown: docgen.RenderMarkdown(mod),
	}
}

func execVerifyAndRun(req Request, doRun bool) Response {
	action := "check"
	if doRun {
		action = "run"
	}

	prog, err := parser.Parse(defaultFile, req.Source)
	if err != nil {
		return Response{
			OK:     false,
			Action: action,
			Stage:  "parse",
			Stderr: fmt.Sprintf("parse error: %v", err),
		}
	}

	for _, d := range prog.Decls {
		if imp, ok := d.(*ast.ImportDecl); ok && !strings.HasPrefix(imp.Path, "std.") {
			return Response{
				OK:     false,
				Action: action,
				Stage:  "parse",
				Stderr: fmt.Sprintf("local module import %q is not available in the single-file browser playground (all std.* modules are supported)", imp.Path),
			}
		}
	}

	info, err := sema.Check(prog)
	if err != nil {
		return Response{
			OK:     false,
			Action: action,
			Stage:  "sema",
			Stderr: fmt.Sprintf("semantic error: %v", err),
		}
	}

	sp := spark.Verify(info)
	lr := lts.Verify(info)
	pr := petri.Verify(info)
	rr := rel.Verify(info)
	dr := dist.Verify(info)

	hasRel := rr != nil && len(rr.Models) > 0
	hasDist := dr != nil && len(dr.Protocols) > 0
	totalKernels := 3
	if hasRel {
		totalKernels++
	}
	if hasDist {
		totalKernels++
	}

	var vbuf strings.Builder
	var ebuf strings.Builder
	kernels := make([]KernelResult, 0, totalKernels)
	step := 1

	// 1. SPARK + AnimaSMT
	fmt.Fprintf(&vbuf, "[%d/%d] SPARK + AnimaSMT: %d proved, %d failed, %d unknown\n",
		step, totalKernels, sp.Proved, sp.Failed, sp.Unknown)
	step++
	if req.Explain {
		for _, vc := range sp.VCs {
			fmt.Fprintf(&vbuf, "      - [%s] %s (%s): %s | %s\n", vc.Status, vc.Name, vc.Span, vc.Formula, vc.Explain)
		}
	}
	for _, e := range sp.Errors() {
		fmt.Fprintf(&ebuf, "SPARK ERROR: %s\n", e)
	}
	kernels = append(kernels, KernelResult{
		Name:    "SPARK + AnimaSMT",
		Status:  passFail(sp.OK()),
		Summary: fmt.Sprintf("%d proved, %d failed, %d unknown", sp.Proved, sp.Failed, sp.Unknown),
	})

	// 2. FSP / LTS & Typestate
	fmt.Fprintf(&vbuf, "[%d/%d] FSP/LTSA & Typestate: %d system(s), %d typestate error(s)\n",
		step, totalKernels, len(lr.Systems), len(lr.TypestateErrors))
	step++
	for _, sr := range lr.Systems {
		status := "PASS"
		if len(sr.Failures) > 0 {
			status = fmt.Sprintf("FAIL (%d violation(s))", len(sr.Failures))
		}
		fmt.Fprintf(&vbuf, "      - System %-18s states=%-5d edges=%-6d SCCs=%-4d checks=%d -> %s\n",
			sr.SystemName, sr.NumStates, sr.NumEdges, sr.NumSCCs, len(sr.ChecksRun), status)
		for _, cex := range sr.Failures {
			fmt.Fprintf(&ebuf, "LTS VIOLATION (%s): %s\n%s\n", sr.SystemName, cex.Violation, studio.FormatSequenceMermaid(&cex))
		}
	}
	for _, te := range lr.TypestateErrors {
		fmt.Fprintf(&ebuf, "TYPESTATE ERROR (%s in %s): %s\n", te.Span, te.Func, te.Message)
	}
	for _, be := range lr.BuildErrors {
		fmt.Fprintf(&ebuf, "LTS BUILD ERROR: %s\n", be)
	}
	kernels = append(kernels, KernelResult{
		Name:    "FSP / LTS & Typestate",
		Status:  passFail(lr.OK()),
		Summary: fmt.Sprintf("%d system(s), %d typestate error(s)", len(lr.Systems), len(lr.TypestateErrors)),
	})

	// 3. Petri / WF-Net
	fmt.Fprintf(&vbuf, "[%d/%d] Petri / WF-Net Soundness: %d workflow(s)\n",
		step, totalKernels, len(pr.Workflows))
	step++
	for _, wr := range pr.Workflows {
		fmt.Fprintf(&vbuf, "      - Workflow %-16s places=%d trans=%d markings=%d bounded=%v 1_safe=%v sound=%v\n",
			wr.Name, wr.Places, wr.Transitions, wr.ReachableMarkings, wr.Bounded, wr.OneSafe, wr.Sound)
		for _, e := range wr.Errors {
			fmt.Fprintf(&ebuf, "PETRI ERROR (%s): %s\n", wr.Name, e)
		}
	}
	for _, ce := range pr.CallErrors {
		fmt.Fprintf(&ebuf, "PETRI RESOURCE ERROR: %s\n", ce)
	}
	kernels = append(kernels, KernelResult{
		Name:    "Petri / WF-Net",
		Status:  passFail(pr.OK()),
		Summary: fmt.Sprintf("%d workflow(s)", len(pr.Workflows)),
	})

	// 4. Alloy / Kodkod Relational
	if hasRel {
		fmt.Fprintf(&vbuf, "[%d/%d] Alloy / Kodkod Relational: %d model(s), %d proved, %d failed\n",
			step, totalKernels, len(rr.Models), rr.Proved, rr.Failed)
		step++
		for _, mr := range rr.Models {
			for _, chk := range mr.Checks {
				if req.Explain || chk.Status == rel.StatusFailed {
					line := fmt.Sprintf("      - [%s] %s (%s): %s", chk.Status, chk.Name, chk.Span, chk.Explain)
					if chk.Witness != "" {
						line += " | " + chk.Witness
					}
					if chk.Status == rel.StatusFailed {
						fmt.Fprintln(&ebuf, line)
					} else {
						fmt.Fprintln(&vbuf, line)
					}
				}
			}
		}
		kernels = append(kernels, KernelResult{
			Name:    "Alloy / Relational",
			Status:  passFail(rr.OK()),
			Summary: fmt.Sprintf("%d model(s), %d proved, %d failed", len(rr.Models), rr.Proved, rr.Failed),
		})
	}

	// 5. Distributed Protocol BMC
	if hasDist {
		fmt.Fprintf(&vbuf, "[%d/%d] Distributed Protocol BMC: %d protocol(s), %d proved, %d failed, %d unknown\n",
			step, totalKernels, len(dr.Protocols), dr.Proved, dr.Failed, dr.Unknown)
		step++
		for _, pr := range dr.Protocols {
			fmt.Fprintf(&vbuf, "      - Protocol %-16s states=%-6d depth=%d/%d exhaustive=%v\n",
				pr.Name, pr.StatesExplored, pr.MaxDepth, pr.Bound, pr.Exhaustive)
			for _, chk := range pr.Checks {
				if req.Explain || chk.Status != dist.StatusProved {
					line := fmt.Sprintf("        [%s] %s (%s): %s", chk.Status, chk.Name, chk.Span, chk.Explain)
					if chk.Status != dist.StatusProved {
						fmt.Fprintln(&ebuf, line)
						if chk.Trace != nil {
							fmt.Fprintln(&ebuf, dist.FormatTraceMermaid(chk.Trace))
						}
					} else {
						fmt.Fprintln(&vbuf, line)
					}
				}
			}
		}
		kernels = append(kernels, KernelResult{
			Name:    "Distributed BMC",
			Status:  passFail(dr.OK()),
			Summary: fmt.Sprintf("%d protocol(s), %d proved, %d failed, %d unknown", len(dr.Protocols), dr.Proved, dr.Failed, dr.Unknown),
		})
	}

	rep := &diag.Report{
		Schema:      diag.Schema,
		File:        defaultFile,
		Stage:       "verify",
		Summary:     map[string]diag.KernelSummary{},
		Diagnostics: []diag.Diagnostic{},
	}
	diag.FromReports(rep, sp, lr, pr, rr, dr)
	diag.Finalize(rep)

	allOK := sp.OK() && lr.OK() && pr.OK() && rr.OK() && dr.OK()
	if !allOK {
		if doRun {
			fmt.Fprintln(&ebuf, "\n[RESULT] VERIFICATION FAILED — refusing to run unverified program")
		} else {
			fmt.Fprintln(&ebuf, "\n[RESULT] VERIFICATION FAILED")
		}
		return Response{
			OK:          false,
			Action:      action,
			Stage:       "verify",
			VerifyText:  vbuf.String(),
			Stderr:      ebuf.String(),
			Kernels:     kernels,
			Diagnostics: rep.Diagnostics,
		}
	}

	fmt.Fprintf(&vbuf, "\n[RESULT] ALL %d FORMAL VERIFICATION KERNELS PASSED\n", totalKernels)
	if !doRun {
		return Response{
			OK:          true,
			Action:      "check",
			Stage:       "verify",
			VerifyText:  vbuf.String(),
			Kernels:     kernels,
			Diagnostics: rep.Diagnostics,
		}
	}

	// Program passed all formal verification kernels; compile & execute in VM if main() exists.
	if _, hasMain := info.Funcs["main"]; !hasMain {
		return Response{
			OK:          true,
			Action:      "run",
			Stage:       "verify",
			VerifyText:  vbuf.String(),
			Stdout:      "(all verification kernels passed; define `def main() -> int:` to execute code)\n",
			Kernels:     kernels,
			Diagnostics: rep.Diagnostics,
		}
	}

	cp, err := vm.Compile(info, req.Source, true)
	if err != nil {
		return Response{
			OK:          false,
			Action:      "run",
			Stage:       "compile",
			VerifyText:  vbuf.String(),
			Stderr:      fmt.Sprintf("bytecode compile error: %v", err),
			Kernels:     kernels,
			Diagnostics: rep.Diagnostics,
		}
	}

	seed := req.Seed
	if seed == 0 {
		seed = 42
	}
	outBuf := &limitedWriter{limit: maxOutputBytes}
	machine := vm.NewVM(cp, vm.RunOptions{
		Seed:   seed,
		Stdout: outBuf,
		Stdin:  strings.NewReader(req.Stdin),
		Args:   []string{defaultFile},
	})
	val, err := machine.Run()
	if err != nil {
		return Response{
			OK:          false,
			Action:      "run",
			Stage:       "run",
			VerifyText:  vbuf.String(),
			Stdout:      outBuf.String(),
			Stderr:      fmt.Sprintf("runtime error: %v", err),
			Kernels:     kernels,
			Diagnostics: rep.Diagnostics,
		}
	}
	if val.Kind == vm.ValVariant && val.Variant != nil && val.Variant.Name == "Err" {
		return Response{
			OK:          false,
			Action:      "run",
			Stage:       "run",
			VerifyText:  vbuf.String(),
			Stdout:      outBuf.String(),
			Stderr:      fmt.Sprintf("main returned %s", val.String()),
			Kernels:     kernels,
			Diagnostics: rep.Diagnostics,
		}
	}
	if val.Kind == vm.ValInt && val.Int != 0 {
		return Response{
			OK:          false,
			Action:      "run",
			Stage:       "run",
			VerifyText:  vbuf.String(),
			Stdout:      outBuf.String(),
			Stderr:      fmt.Sprintf("main exited with status %d", val.Int),
			Kernels:     kernels,
			Diagnostics: rep.Diagnostics,
		}
	}

	return Response{
		OK:          true,
		Action:      "run",
		Stage:       "run",
		VerifyText:  vbuf.String(),
		Stdout:      outBuf.String(),
		Kernels:     kernels,
		Diagnostics: rep.Diagnostics,
	}
}

func passFail(ok bool) string {
	if ok {
		return "pass"
	}
	return "fail"
}
