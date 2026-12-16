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
	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/sema"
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
type KernelResult = diag.KernelResult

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
	formatted, err := format.FormatSingle(defaultFile, req.Source)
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
	prog, err := loader.ParseSingle(defaultFile, req.Source)
	if err != nil {
		return Response{
			OK:     false,
			Action: "lint",
			Stage:  "parse",
			Stderr: err.Error(),
		}
	}
	findings := lint.Analyze(prog)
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
	prog, err := loader.ParseSingle(defaultFile, req.Source)
	if err != nil {
		return Response{Action: "doc", Stage: "parse", Stderr: err.Error()}
	}
	mod, err := docgen.FromProgram(defaultFile, req.Source, prog)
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

	prog, err := loader.ParseSingle(defaultFile, req.Source)
	if err != nil {
		return Response{
			OK:          false,
			Action:      action,
			Stage:       "parse",
			Diagnostics: []diag.Diagnostic{diag.FrontendDiagnostic(diag.KernelParser, "parse_error", err)},
			Stderr:      fmt.Sprintf("parse error: %v", err),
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

	prog, err = loader.Link(prog, "")
	if err != nil {
		return Response{Action: action, Stage: "parse", Stderr: fmt.Sprintf("import error: %v", err),
			Diagnostics: []diag.Diagnostic{diag.FrontendDiagnostic(diag.KernelParser, "import_error", err)}}
	}
	info, err := sema.Check(prog)
	if err != nil {
		return Response{
			OK:          false,
			Action:      action,
			Stage:       "sema",
			Diagnostics: []diag.Diagnostic{diag.FrontendDiagnostic(diag.KernelSema, "semantic_error", err)},
			Stderr:      fmt.Sprintf("semantic error: %v", err),
		}
	}

	sp := spark.Verify(info)
	lr := lts.Verify(info)
	pr := petri.Verify(info)
	rr := rel.Verify(info)
	dr := dist.Verify(info)

	var vbuf, ebuf strings.Builder
	rep := diag.Verification(defaultFile, req.Source, prog, sp, lr, pr, rr, dr)

	kernels := diag.WriteVerification(&vbuf, &ebuf, req.Explain, rep, sp, lr, pr, rr, dr)
	allOK := rep.OK && sp.OK() && lr.OK() && pr.OK() && rr.OK() && dr.OK()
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
	errBuf := &limitedWriter{limit: maxOutputBytes}
	machine := vm.NewVM(cp, vm.RunOptions{
		Seed:   seed,
		Stdout: outBuf,
		Stderr: errBuf,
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
			Stderr:      errBuf.String() + fmt.Sprintf("runtime error: %v", err),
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
			Stderr:      errBuf.String() + fmt.Sprintf("main returned %s", val.String()),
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
			Stderr:      errBuf.String() + fmt.Sprintf("main exited with status %d", val.Int),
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
		Stderr:      errBuf.String(),
		Kernels:     kernels,
		Diagnostics: rep.Diagnostics,
	}
}
