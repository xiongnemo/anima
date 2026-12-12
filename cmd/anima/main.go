package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/xiongnemo/anima/internal/diag"
	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/lsp"
	"github.com/xiongnemo/anima/internal/native"
	"github.com/xiongnemo/anima/internal/pkg"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/stdlib"
	"github.com/xiongnemo/anima/internal/studio"
	"github.com/xiongnemo/anima/internal/verify/dist"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/rel"
	"github.com/xiongnemo/anima/internal/verify/spark"
	"github.com/xiongnemo/anima/internal/version"
	"github.com/xiongnemo/anima/internal/vm"
)

func main() {
	if len(os.Args) < 2 {
		printUsage()
		os.Exit(1)
	}
	cmd := os.Args[1]
	args := os.Args[2:]

	var code int
	switch cmd {
	case "check":
		code = cmdCheck(args)
	case "run":
		code = cmdRun(args)
	case "build":
		code = cmdBuild(args)
	case "init":
		code = cmdInit(args)
	case "pkg":
		code = cmdPkg(args)
	case "fmt":
		code = cmdFmt(args)
	case "lint":
		code = cmdLint(args)
	case "doc":
		code = cmdDoc(args)
	case "test":
		code = cmdTest(args)
	case "disasm":
		code = cmdDisasm(args)
	case "uml":
		code = cmdUML(args)
	case "export":
		code = cmdExport(args)
	case "studio":
		code = cmdStudio(args)
	case "lsp":
		code = cmdLSP(args)
	case "stdlib":
		code = cmdStdlib()
	case "version", "--version", "-v":
		fmt.Println(version.Describe())
	case "help", "--help", "-h":
		printUsage()
	default:
		// Convenience: `anima foo.anm` runs `run foo.anm`
		if strings.HasSuffix(cmd, ".anm") {
			code = cmdRun(os.Args[1:])
		} else {
			fmt.Fprintf(os.Stderr, "unknown command %q\n", cmd)
			printUsage()
			code = 1
		}
	}
	os.Exit(code)
}

func printUsage() {
	fmt.Print(`Anima — Executable Formally Verified Unified Modeling & Systems Language

Usage:
  anima init    [--name pkg] [--force] [dir]
  anima pkg     <sync|update|list|add> [options]
  anima fmt     [--check] [--stdout] [path...]
  anima lint    [--json] [--deny-warnings] [path...]
  anima doc     [--format md|json] [-o out_path] [path...]
  anima test    [-v] [--filter substr] [--seed N] [path...]
  anima check   [--explain] [--json | --json-model] [--save-cex trace.json] [file.anm]
  anima run     [--seed N] [--animate] [--replay trace.json] [file.anm] [-- args...]
  anima build   [-o out_bin] [--emit-c out.c] [file.anm]
  anima disasm  <file.anm>
  anima uml     [--format mermaid|dot] <file.anm>
  anima export  [--fsp out.fsp] [--pnml out.pnml] <file.anm>
  anima studio  [--addr 127.0.0.1:7788] <file.anm>
  anima lsp
  anima stdlib
`)
}

type pipelineResult struct {
	src      string
	info     *sema.ProgramInfo
	sparkRep *spark.Report
	ltsRep   *lts.Report
	petriRep *petri.Report
	relRep   *rel.Report
	distRep  *dist.Report
}

func runFrontendAndVerify(filePath string) (*pipelineResult, error) {
	raw, err := os.ReadFile(filePath)
	if err != nil {
		return nil, err
	}
	src := string(raw)
	prog, err := loader.LoadSource(filePath, src)
	if err != nil {
		return nil, fmt.Errorf("parse error: %w", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		return nil, fmt.Errorf("semantic error: %w", err)
	}
	sp := spark.Verify(info)
	lr := lts.Verify(info)
	pr := petri.Verify(info)
	rr := rel.Verify(info)
	dr := dist.Verify(info)
	return &pipelineResult{
		src:      src,
		info:     info,
		sparkRep: sp,
		ltsRep:   lr,
		petriRep: pr,
		relRep:   rr,
		distRep:  dr,
	}, nil
}

func (p *pipelineResult) AllOK() bool {
	return p.sparkRep.OK() && p.ltsRep.OK() && p.petriRep.OK() && p.relRep.OK() && p.distRep.OK()
}

func cmdCheck(args []string) int {
	fs := flag.NewFlagSet("check", flag.ExitOnError)
	explain := fs.Bool("explain", false, "print detailed proof steps and formulas")
	jsonOut := fs.Bool("json", false, "output structured anima.diagnostics/v1 JSON report")
	jsonModel := fs.Bool("json-model", false, "output the full Studio model JSON (UML, LTS, Petri, reports)")
	saveCex := fs.String("save-cex", "", "write first LTS counterexample SequenceTrace to JSON")
	_ = fs.Parse(args)
	var file string
	if fs.NArg() >= 1 {
		file = fs.Arg(0)
	} else if entry, _, ok := resolveDefaultProjectEntry(); ok {
		file = entry
	} else {
		fmt.Fprintln(os.Stderr, "usage: anima check [--explain] [--json] [file.anm]")
		return 1
	}
	res, err := runFrontendAndVerify(file)
	if err != nil {
		if *jsonOut {
			src, rerr := os.ReadFile(file)
			if rerr != nil {
				rep := &diag.Report{Schema: diag.Schema, File: file, Stage: "parse", Summary: map[string]diag.KernelSummary{},
					Diagnostics: []diag.Diagnostic{{ID: "parser-001", Kernel: diag.KernelParser, Severity: "error", Status: "error", Code: "io_error", Message: rerr.Error()}}}
				writeJSON(rep)
				return 1
			}
			writeJSON(diag.Check(file, string(src)))
		} else if *jsonModel {
			_ = json.NewEncoder(os.Stdout).Encode(map[string]any{"ok": false, "error": err.Error()})
		} else {
			fmt.Fprintf(os.Stderr, "[FAIL] %v\n", err)
		}
		return 1
	}

	if *saveCex != "" {
		var chosen *lts.SequenceTrace
		for i := range res.ltsRep.Systems {
			for j := range res.ltsRep.Systems[i].Failures {
				f := &res.ltsRep.Systems[i].Failures[j]
				if chosen == nil {
					chosen = f
				}
				if len(f.Steps) > 0 {
					chosen = f
					break
				}
			}
			if chosen != nil && len(chosen.Steps) > 0 {
				break
			}
		}
		if chosen != nil {
			data, _ := json.MarshalIndent(chosen, "", "  ")
			_ = os.WriteFile(*saveCex, data, 0644)
		}
	}

	if *jsonOut {
		rep := &diag.Report{Schema: diag.Schema, File: file, Stage: "verify", Summary: map[string]diag.KernelSummary{}, Diagnostics: []diag.Diagnostic{}}
		diag.FromReports(rep, res.sparkRep, res.ltsRep, res.petriRep, res.relRep, res.distRep)
		diag.Finalize(rep)
		writeJSON(rep)
		if !rep.OK {
			return 1
		}
		return 0
	}
	if *jsonModel {
		_ = json.NewEncoder(os.Stdout).Encode(studio.BuildStudioModel(res.info, res.sparkRep, res.ltsRep, res.petriRep, res.relRep, res.distRep, ""))
		if !res.AllOK() {
			return 1
		}
		return 0
	}

	hasRel := res.relRep != nil && len(res.relRep.Models) > 0
	hasDist := res.distRep != nil && len(res.distRep.Protocols) > 0
	totalKernels := 3
	if hasRel {
		totalKernels++
	}
	if hasDist {
		totalKernels++
	}
	step := 1

	fmt.Printf("=== Anima Formal Verification: %s ===\n", file)
	fmt.Printf("[%d/%d] SPARK + AnimaSMT (Octagon + CDCL/LIA): %d proved, %d failed, %d unknown\n",
		step, totalKernels, res.sparkRep.Proved, res.sparkRep.Failed, res.sparkRep.Unknown)
	step++
	if *explain {
		for _, vc := range res.sparkRep.VCs {
			fmt.Printf("      - [%s] %s (%s): %s | %s\n", vc.Status, vc.Name, vc.Span, vc.Formula, vc.Explain)
		}
	}
	for _, e := range res.sparkRep.Errors() {
		fmt.Fprintf(os.Stderr, "      ERROR: %s\n", e)
	}

	fmt.Printf("[%d/%d] FSP/LTSA & Typestate: %d system(s), %d typestate error(s)\n",
		step, totalKernels, len(res.ltsRep.Systems), len(res.ltsRep.TypestateErrors))
	step++
	for _, sr := range res.ltsRep.Systems {
		status := "PASS"
		if len(sr.Failures) > 0 {
			status = fmt.Sprintf("FAIL (%d violation(s))", len(sr.Failures))
		}
		fmt.Printf("      - System %-18s states=%-5d edges=%-6d SCCs=%-4d checks=%d -> %s\n",
			sr.SystemName, sr.NumStates, sr.NumEdges, sr.NumSCCs, len(sr.ChecksRun), status)
		for _, cex := range sr.Failures {
			fmt.Fprintf(os.Stderr, "      VIOLATION: %s\n", cex.Violation)
			fmt.Fprintln(os.Stderr, studio.FormatSequenceMermaid(&cex))
		}
	}
	for _, te := range res.ltsRep.TypestateErrors {
		fmt.Fprintf(os.Stderr, "      TYPESTATE ERROR (%s in %s): %s\n", te.Span, te.Func, te.Message)
	}
	for _, be := range res.ltsRep.BuildErrors {
		fmt.Fprintf(os.Stderr, "      LTS BUILD ERROR: %s\n", be)
	}

	fmt.Printf("[%d/%d] Petri / WF-Net Soundness: %d workflow(s)\n",
		step, totalKernels, len(res.petriRep.Workflows))
	step++
	for _, wr := range res.petriRep.Workflows {
		fmt.Printf("      - Workflow %-16s places=%d trans=%d markings=%d bounded=%v 1_safe=%v sound=%v short_circuit_L4=%v\n",
			wr.Name, wr.Places, wr.Transitions, wr.ReachableMarkings, wr.Bounded, wr.OneSafe, wr.Sound, wr.ShortCircuitL4)
		for _, e := range wr.Errors {
			fmt.Fprintf(os.Stderr, "      PETRI ERROR (%s): %s\n", wr.Name, e)
		}
	}
	for _, ce := range res.petriRep.CallErrors {
		fmt.Fprintf(os.Stderr, "      PETRI RESOURCE ERROR: %s\n", ce)
	}

	if hasRel {
		fmt.Printf("[%d/%d] Bounded Relational (Alloy/Kodkod CDCL): %d model(s), %d proved, %d failed\n",
			step, totalKernels, len(res.relRep.Models), res.relRep.Proved, res.relRep.Failed)
		step++
		for _, mr := range res.relRep.Models {
			for _, chk := range mr.Checks {
				if *explain || chk.Status == rel.StatusFailed {
					line := fmt.Sprintf("      - [%s] %s (%s): %s", chk.Status, chk.Name, chk.Span, chk.Explain)
					if chk.Witness != "" {
						line += " | " + chk.Witness
					}
					if chk.Status == rel.StatusFailed {
						fmt.Fprintln(os.Stderr, line)
					} else {
						fmt.Println(line)
					}
				}
			}
		}
	}

	if hasDist {
		fmt.Printf("[%d/%d] Distributed Protocol BMC: %d protocol(s), %d proved, %d failed, %d unknown\n",
			step, totalKernels, len(res.distRep.Protocols), res.distRep.Proved, res.distRep.Failed, res.distRep.Unknown)
		step++
		for _, pr := range res.distRep.Protocols {
			fmt.Printf("      - Protocol %-16s states=%-6d depth=%d/%d exhaustive=%v\n",
				pr.Name, pr.StatesExplored, pr.MaxDepth, pr.Bound, pr.Exhaustive)
			for _, chk := range pr.Checks {
				if *explain || chk.Status != dist.StatusProved {
					line := fmt.Sprintf("        [%s] %s (%s): %s", chk.Status, chk.Name, chk.Span, chk.Explain)
					if chk.Status != dist.StatusProved {
						fmt.Fprintln(os.Stderr, line)
						if chk.Trace != nil {
							fmt.Fprintln(os.Stderr, dist.FormatTraceMermaid(chk.Trace))
						}
					} else {
						fmt.Println(line)
						if *explain && chk.Trace != nil {
							fmt.Println(dist.FormatTraceMermaid(chk.Trace))
						}
					}
				}
			}
		}
	}

	if !res.AllOK() {
		fmt.Fprintln(os.Stderr, "\n[RESULT] VERIFICATION FAILED")
		return 1
	}
	fmt.Printf("\n[RESULT] ALL %d FORMAL VERIFICATION KERNELS PASSED\n", totalKernels)
	return 0
}

func cmdRun(args []string) int {
	// Split on a standalone "--" only when it appears before the first positional
	// argument (i.e. `anima run [flags] -- args...`), because flag.FlagSet.Parse
	// consumes that leading "--". Once a source file positional arg is seen, stop
	// scanning so any "--" following program args (e.g. `anima run app.anm foo -- bar`)
	// is preserved verbatim.
	beforeDash := args
	var afterDash []string
	for i := 0; i < len(args); i++ {
		if args[i] == "--" {
			beforeDash = args[:i]
			afterDash = args[i+1:]
			break
		}
		if args[i] == "--seed" || args[i] == "-seed" || args[i] == "--replay" || args[i] == "-replay" {
			i++
			continue
		}
		if strings.HasPrefix(args[i], "-") {
			continue
		}
		break
	}

	fs := flag.NewFlagSet("run", flag.ExitOnError)
	seed := fs.Int64("seed", 42, "deterministic scheduler PRNG seed")
	animate := fs.Bool("animate", false, "interactive LTSA/Petri CLI animator mode")
	replayPath := fs.String("replay", "", "counterexample SequenceTrace JSON file to replay deterministically")
	_ = fs.Parse(beforeDash)
	var file string
	var progArgs []string
	if fs.NArg() >= 1 {
		file = fs.Arg(0)
		// What follows the file is the program's; a `--` that sets it apart is not.
		progArgs = fs.Args()[1:]
		if len(progArgs) > 0 && progArgs[0] == "--" {
			progArgs = progArgs[1:]
		}
	} else if entry, _, ok := resolveDefaultProjectEntry(); ok {
		file = entry
		progArgs = afterDash
	} else {
		fmt.Fprintln(os.Stderr, "usage: anima run [--seed N] [--animate] [--replay trace.json] [file.anm] [-- args...]")
		return 1
	}

	var replayTrace *lts.SequenceTrace
	if *replayPath != "" {
		raw, err := os.ReadFile(*replayPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "failed to read replay trace: %v\n", err)
			return 1
		}
		var tr lts.SequenceTrace
		if err := json.Unmarshal(raw, &tr); err != nil {
			fmt.Fprintf(os.Stderr, "invalid replay trace JSON: %v\n", err)
			return 1
		}
		replayTrace = &tr
	}

	raw, err := os.ReadFile(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	prog, err := loader.LoadSource(file, string(raw))
	if err != nil {
		fmt.Fprintf(os.Stderr, "parse error: %v\n", err)
		return 1
	}
	info, err := sema.Check(prog)
	if err != nil {
		fmt.Fprintf(os.Stderr, "semantic error: %v\n", err)
		return 1
	}

	// Enforce 3-core formal verification before execution unless replaying a counterexample!
	verified := true
	if replayTrace == nil && !*animate {
		sp := spark.Verify(info)
		lr := lts.Verify(info)
		pr := petri.Verify(info)
		rr := rel.Verify(info)
		dr := dist.Verify(info)
		if !sp.OK() || !lr.OK() || !pr.OK() || !rr.OK() || !dr.OK() {
			verified = false
			for _, e := range sp.Errors() {
				fmt.Fprintln(os.Stderr, e)
			}
			for _, e := range lr.Errors() {
				fmt.Fprintln(os.Stderr, e)
			}
			for _, e := range pr.Errors() {
				fmt.Fprintln(os.Stderr, e)
			}
			for _, e := range rr.Errors() {
				fmt.Fprintln(os.Stderr, e)
			}
			for _, e := range dr.Errors() {
				fmt.Fprintln(os.Stderr, e)
			}
			fmt.Fprintln(os.Stderr, "refusing to run unverified program (run `anima check` for full diagnostics)")
			return 1
		}
	}

	cp, err := vm.Compile(info, string(raw), verified)
	if err != nil {
		fmt.Fprintf(os.Stderr, "bytecode compile error: %v\n", err)
		return 1
	}
	machine := vm.NewVM(cp, vm.RunOptions{
		Seed:    *seed,
		Animate: *animate,
		Replay:  replayTrace,
		Args:    append([]string{file}, progArgs...),
	})
	val, err := machine.Run()
	if err != nil {
		fmt.Fprintf(os.Stderr, "runtime error: %v\n", err)
		return 1
	}
	if replayTrace != nil {
		return 0
	}
	if val.Kind == vm.ValInt {
		return int(val.Int)
	}
	if val.Kind == vm.ValVariant && val.Variant != nil && val.Variant.Name == "Err" {
		fmt.Fprintf(os.Stderr, "main returned %s\n", val.String())
		return 1
	}
	return 0
}

func cmdBuild(args []string) int {
	fs := flag.NewFlagSet("build", flag.ExitOnError)
	outBin := fs.String("o", "", "output native ELF binary path")
	emitC := fs.String("emit-c", "", "save generated C11 source path")
	_ = fs.Parse(args)
	var file string
	var projRoot string
	var projManifest *pkg.Manifest
	if fs.NArg() >= 1 {
		file = fs.Arg(0)
	} else if entry, root, m, ok := resolveDefaultProjectManifest(); ok {
		file = entry
		projRoot = root
		projManifest = m
	} else {
		fmt.Fprintln(os.Stderr, "usage: anima build [-o out_bin] [--emit-c out.c] [file.anm]")
		return 1
	}
	res, err := runFrontendAndVerify(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	if !res.AllOK() {
		for _, e := range res.sparkRep.Errors() {
			fmt.Fprintln(os.Stderr, e)
		}
		for _, e := range res.ltsRep.Errors() {
			fmt.Fprintln(os.Stderr, e)
		}
		for _, e := range res.petriRep.Errors() {
			fmt.Fprintln(os.Stderr, e)
		}
		for _, e := range res.relRep.Errors() {
			fmt.Fprintln(os.Stderr, e)
		}
		for _, e := range res.distRep.Errors() {
			fmt.Fprintln(os.Stderr, e)
		}
		fmt.Fprintln(os.Stderr, "native build aborted: formal verification failed")
		return 1
	}

	target := *outBin
	if target == "" {
		if projManifest != nil && projManifest.Package.Name != "" {
			buildDir := filepath.Join(projRoot, "build")
			_ = os.MkdirAll(buildDir, 0755)
			target = filepath.Join(buildDir, projManifest.Package.Name)
		} else {
			base := filepath.Base(file)
			target = strings.TrimSuffix(base, filepath.Ext(base))
		}
		if runtime.GOOS == "windows" {
			target += ".exe"
		}
	}
	if err := native.BuildNative(res.info, target, *emitC); err != nil {
		fmt.Fprintf(os.Stderr, "native build error: %v\n", err)
		return 1
	}
	fmt.Printf("Verified & compiled native executable: %s\n", target)
	return 0
}

func cmdDisasm(args []string) int {
	if len(args) < 1 {
		fmt.Fprintln(os.Stderr, "usage: anima disasm <file.anm>")
		return 1
	}
	file := args[0]
	raw, err := os.ReadFile(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	prog, err := loader.LoadSource(file, string(raw))
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	info, err := sema.Check(prog)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	cp, err := vm.Compile(info, string(raw), true)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	fmt.Print(cp.Module.Disassemble())
	return 0
}

func cmdUML(args []string) int {
	fs := flag.NewFlagSet("uml", flag.ExitOnError)
	format := fs.String("format", "mermaid", "UML format: mermaid or dot")
	_ = fs.Parse(args)
	if fs.NArg() < 1 {
		fmt.Fprintln(os.Stderr, "usage: anima uml [--format mermaid|dot] <file.anm>")
		return 1
	}
	res, err := runFrontendAndVerify(fs.Arg(0))
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	out := studio.FormatUML(res.info, res.sparkRep, res.ltsRep, res.petriRep, *format)
	if !strings.EqualFold(*format, "dot") {
		out += studio.FormatProtocolUML(res.distRep)
	}
	fmt.Print(out)
	return 0
}

func cmdExport(args []string) int {
	fs := flag.NewFlagSet("export", flag.ExitOnError)
	fspPath := fs.String("fsp", "", "output .fsp file path")
	pnmlPath := fs.String("pnml", "", "output .pnml file path")
	_ = fs.Parse(args)
	if fs.NArg() < 1 {
		fmt.Fprintln(os.Stderr, "usage: anima export [--fsp out.fsp] [--pnml out.pnml] <file.anm>")
		return 1
	}
	res, err := runFrontendAndVerify(fs.Arg(0))
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	fspText := lts.ExportFSP(res.info)
	var nets []*petri.PetriNet
	for _, wr := range res.petriRep.Workflows {
		if wr.Net != nil {
			nets = append(nets, wr.Net)
		}
	}
	pnmlText := petri.ExportPNML(nets)

	if *fspPath != "" {
		if err := os.WriteFile(*fspPath, []byte(fspText), 0644); err != nil {
			fmt.Fprintf(os.Stderr, "%v\n", err)
			return 1
		}
		fmt.Printf("Exported FSP: %s\n", *fspPath)
	}
	if *pnmlPath != "" {
		if err := os.WriteFile(*pnmlPath, []byte(pnmlText), 0644); err != nil {
			fmt.Fprintf(os.Stderr, "%v\n", err)
			return 1
		}
		fmt.Printf("Exported PNML: %s\n", *pnmlPath)
	}
	if *fspPath == "" && *pnmlPath == "" {
		fmt.Println("=== FSP ===")
		fmt.Println(fspText)
		fmt.Println("=== ISO PNML ===")
		fmt.Println(pnmlText)
	}
	return 0
}

func cmdStudio(args []string) int {
	fs := flag.NewFlagSet("studio", flag.ExitOnError)
	addr := fs.String("addr", "127.0.0.1:7788", "HTTP listen address")
	_ = fs.Parse(args)
	if fs.NArg() < 1 {
		fmt.Fprintln(os.Stderr, "usage: anima studio [--addr 127.0.0.1:7788] <file.anm>")
		return 1
	}
	file := fs.Arg(0)
	raw, err := os.ReadFile(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	srv := studio.NewServer(file, string(raw))
	fmt.Printf("Anima Studio (Orchis Dark Material) running at http://%s\n", *addr)
	if err := srv.ListenAndServe(*addr); err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	return 0
}

func cmdLSP(_ []string) int {
	srv := lsp.NewServer()
	if err := srv.Serve(os.Stdin, os.Stdout); err != nil {
		fmt.Fprintf(os.Stderr, "anima lsp: %v\n", err)
		return 1
	}
	return 0
}

func writeJSON(v any) {
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
}

func cmdStdlib() int {
	fmt.Println("=== Anima Verified Standard Library (8 Modules) ===")
	for _, m := range stdlib.Modules {
		fmt.Printf("- %-16s %s\n    Formal Guarantee: %s\n", m.Path, m.Description, m.VerificationGuarantee)
	}
	return 0
}
