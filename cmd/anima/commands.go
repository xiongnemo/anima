package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/docgen"
	"github.com/xiongnemo/anima/internal/format"
	"github.com/xiongnemo/anima/internal/lint"
	"github.com/xiongnemo/anima/internal/pkg"
	"github.com/xiongnemo/anima/internal/vm"
)

const starterMainAnm = `##! Entrypoint for this Anima project.

## Bounded score type (0..1000).
type Score = int[0..1000]

## Add two bounded scores and prove the exact sum postcondition.
def add_bounded(a: Score, b: Score) -> int[0..2000]:
    ensures: result == a + b
    return a + b

## Program entrypoint.
def main() -> int:
    total = add_bounded(40, 2)
    print(f"Hello, Anima! total={total}")
    return 0
`

const starterGitignore = `# Compiled Anima native binaries, cached dependencies, and scratch output
/build/
/.anima/
*.exe
*.out
`

func starterTestAnm(pkgName string) string {
	return fmt.Sprintf(`##! Unit tests for %s.

import %s.main as app

def test_add_bounded():
    assert(app.add_bounded(40, 2) == 42)
    assert(app.add_bounded(0, 1000) == 1000)
`, pkgName, pkgName)
}

func resolveDefaultProjectEntry() (entry string, root string, ok bool) {
	entry, root, _, ok = resolveDefaultProjectManifest()
	return entry, root, ok
}

func resolveDefaultProjectManifest() (entry string, root string, m *pkg.Manifest, ok bool) {
	manifestPath, rootDir, found := pkg.FindManifest(".")
	if !found {
		return "", "", nil, false
	}
	man, err := pkg.LoadManifest(manifestPath)
	if err != nil {
		return "", "", nil, false
	}
	return man.EntryPath(rootDir), rootDir, man, true
}

func cmdInit(args []string) int {
	fsFlags := flag.NewFlagSet("init", flag.ContinueOnError)
	force := fsFlags.Bool("force", false, "overwrite existing starter files")
	nameFlag := fsFlags.String("name", "", "package name (defaults to directory name)")
	if err := fsFlags.Parse(args); err != nil {
		return 1
	}

	dir := "."
	if fsFlags.NArg() > 0 {
		dir = fsFlags.Arg(0)
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "init: %v\n", err)
		return 1
	}
	pkgName := *nameFlag
	if pkgName == "" {
		pkgName = pkg.SanitizePackageName(filepath.Base(absDir))
	} else if err := pkg.ValidatePackageName(pkgName); err != nil {
		fmt.Fprintf(os.Stderr, "init: %v\n", err)
		return 1
	}

	for _, sub := range []string{dir, filepath.Join(dir, "src"), filepath.Join(dir, "tests")} {
		if err := os.MkdirAll(sub, 0755); err != nil {
			fmt.Fprintf(os.Stderr, "init: failed to create directory %q: %v\n", sub, err)
			return 1
		}
	}

	manifest := &pkg.Manifest{
		Package: pkg.PackageMeta{
			Name:    pkgName,
			Version: "0.1.0",
			Entry:   "src/main.anm",
		},
	}

	files := []struct {
		name    string
		content string
	}{
		{pkg.ManifestFile, pkg.RenderManifest(manifest)},
		{filepath.Join("src", "main.anm"), starterMainAnm},
		{filepath.Join("tests", "main_test.anm"), starterTestAnm(pkgName)},
		{".gitignore", starterGitignore},
	}

	created := 0
	for _, f := range files {
		p := filepath.Join(dir, f.name)
		if !*force {
			if _, err := os.Stat(p); err == nil {
				fmt.Printf("skip   %s (already exists; pass --force to overwrite)\n", p)
				continue
			}
		}
		if err := os.WriteFile(p, []byte(f.content), 0644); err != nil {
			fmt.Fprintf(os.Stderr, "init: failed to write %s: %v\n", p, err)
			return 1
		}
		fmt.Printf("create %s\n", p)
		created++
	}

	fmt.Printf("\nInitialized Anima project %q in %s (%d file(s) written).\n", pkgName, dir, created)
	fmt.Println("Next steps:")
	if dir != "." {
		fmt.Printf("  cd %s\n", dir)
	}
	fmt.Println("  anima check")
	fmt.Println("  anima run")
	fmt.Println("  anima test")
	return 0
}

func cmdPkg(args []string) int {
	if len(args) < 1 {
		fmt.Fprintln(os.Stderr, "usage: anima pkg <sync|update|list|add> [options]")
		return 1
	}
	sub := args[0]
	subArgs := args[1:]

	switch sub {
	case "sync", "lock", "update":
		flags := flag.NewFlagSet("pkg "+sub, flag.ContinueOnError)
		opts := pkg.SyncOptions{Update: sub == "update"}
		flags.BoolVar(&opts.Locked, "locked", false, "require exact lockfile, never rewrite it")
		flags.BoolVar(&opts.Offline, "offline", false, "check locked dependencies without fetching or changing the cache")
		if err := flags.Parse(subArgs); err != nil || flags.NArg() != 0 {
			return 1
		}
		_, rootDir, found := pkg.FindManifest(".")
		if !found {
			fmt.Fprintln(os.Stderr, "pkg sync: no anima.toml found in current or parent directories")
			return 1
		}
		deps, _, err := pkg.SyncWithOptions(rootDir, opts)
		if err != nil {
			fmt.Fprintf(os.Stderr, "pkg sync: %v\n", err)
			return 1
		}
		if opts.Locked || opts.Offline {
			fmt.Printf("Verified %d locked dependency(s)\n", len(deps))
		} else {
			fmt.Printf("Synced %d dependency(s) and wrote %s\n", len(deps), filepath.Join(rootDir, pkg.LockFile))
		}
		for _, d := range deps {
			revInfo := ""
			if d.Rev != "" && len(d.Rev) >= 12 {
				revInfo = " @" + d.Rev[:12]
			}
			fmt.Printf("  - %-16s v%-8s (%s%s)\n", d.Name, d.Version, d.Source, revInfo)
		}
		return 0

	case "list":
		manifestPath, rootDir, found := pkg.FindManifest(".")
		if !found {
			fmt.Fprintln(os.Stderr, "pkg list: no anima.toml found in current or parent directories")
			return 1
		}
		m, err := pkg.LoadManifest(manifestPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "pkg list: %v\n", err)
			return 1
		}
		deps, err := pkg.ResolveDeps(rootDir, false)
		if err != nil {
			fmt.Fprintf(os.Stderr, "pkg list: %v\n", err)
			return 1
		}
		fmt.Printf("Package: %s v%s (%s)\n", m.Package.Name, m.Package.Version, rootDir)
		if len(deps) == 0 {
			fmt.Println("Dependencies: (none)")
			return 0
		}
		names := make([]string, 0, len(deps))
		for name := range deps {
			names = append(names, name)
		}
		sort.Strings(names)
		fmt.Println("Dependencies:")
		for _, name := range names {
			d := deps[name]
			fmt.Printf("  - %-16s v%-8s %s  [%s]\n", d.Name, d.Version, d.Source, d.Checksum[:min(len(d.Checksum), 19)])
		}
		return 0

	case "add":
		fsFlags := flag.NewFlagSet("pkg add", flag.ContinueOnError)
		pathFlag := fsFlags.String("path", "", "local filesystem path to dependency package")
		gitFlag := fsFlags.String("git", "", "git repository URL")
		tagFlag := fsFlags.String("tag", "", "git tag to check out")
		branchFlag := fsFlags.String("branch", "", "git branch to check out")
		revFlag := fsFlags.String("rev", "", "git commit revision to check out")
		if err := fsFlags.Parse(subArgs); err != nil {
			return 1
		}
		if fsFlags.NArg() < 1 {
			fmt.Fprintln(os.Stderr, "usage: anima pkg add [--path DIR | --git URL [--tag T|--branch B|--rev R]] <name>")
			return 1
		}
		depName := fsFlags.Arg(0)
		if err := pkg.ValidatePackageName(depName); err != nil {
			fmt.Fprintf(os.Stderr, "pkg add: %v\n", err)
			return 1
		}
		if (*pathFlag == "" && *gitFlag == "") || (*pathFlag != "" && *gitFlag != "") {
			fmt.Fprintln(os.Stderr, "pkg add: specify exactly one of --path or --git")
			return 1
		}
		manifestPath, rootDir, found := pkg.FindManifest(".")
		if !found {
			fmt.Fprintln(os.Stderr, "pkg add: no anima.toml found in current or parent directories")
			return 1
		}
		m, err := pkg.LoadManifest(manifestPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "pkg add: %v\n", err)
			return 1
		}
		if m.Dependencies == nil {
			m.Dependencies = map[string]pkg.DepSpec{}
		}
		m.Dependencies[depName] = pkg.DepSpec{
			Path:   *pathFlag,
			Git:    *gitFlag,
			Tag:    *tagFlag,
			Branch: *branchFlag,
			Rev:    *revFlag,
		}
		if err := pkg.WriteManifest(manifestPath, m); err != nil {
			fmt.Fprintf(os.Stderr, "pkg add: failed to write %s: %v\n", manifestPath, err)
			return 1
		}
		deps, _, err := pkg.Sync(rootDir)
		if err != nil {
			fmt.Fprintf(os.Stderr, "pkg add: %v\n", err)
			return 1
		}
		fmt.Printf("Added dependency %q and synced %d package(s).\n", depName, len(deps))
		return 0

	default:
		fmt.Fprintf(os.Stderr, "pkg: unknown subcommand %q (expected sync, update, list, or add)\n", sub)
		return 1
	}
}

func cmdFmt(args []string) int {
	fsFlags := flag.NewFlagSet("fmt", flag.ContinueOnError)
	checkOnly := fsFlags.Bool("check", false, "exit with non-zero status if any file is not formatted")
	toStdout := fsFlags.Bool("stdout", false, "write formatted output to stdout instead of modifying files")
	writeBack := fsFlags.Bool("w", true, "write formatted result back to source files (default)")
	if err := fsFlags.Parse(args); err != nil {
		return 1
	}

	targets := fsFlags.Args()
	if len(targets) == 0 {
		targets = []string{"."}
	}

	// Special case: read from stdin when target is "-"
	if len(targets) == 1 && targets[0] == "-" {
		raw, err := io.ReadAll(os.Stdin)
		if err != nil {
			fmt.Fprintf(os.Stderr, "fmt: read stdin: %v\n", err)
			return 1
		}
		formatted, err := format.Format("<stdin>", string(raw))
		if err != nil {
			fmt.Fprintf(os.Stderr, "fmt: %v\n", err)
			return 1
		}
		if *checkOnly {
			if formatted != string(raw) {
				fmt.Println("<stdin>")
				return 1
			}
			return 0
		}
		fmt.Print(formatted)
		return 0
	}

	files, err := collectAnmFiles(targets, false)
	if err != nil {
		fmt.Fprintf(os.Stderr, "fmt: %v\n", err)
		return 1
	}
	if len(files) == 0 {
		fmt.Fprintln(os.Stderr, "fmt: no .anm files found")
		return 1
	}

	unformatted := 0
	hadErr := false
	for _, f := range files {
		raw, err := os.ReadFile(f)
		if err != nil {
			fmt.Fprintf(os.Stderr, "fmt: %s: %v\n", f, err)
			hadErr = true
			continue
		}
		orig := string(raw)
		formatted, err := format.Format(f, orig)
		if err != nil {
			fmt.Fprintf(os.Stderr, "fmt: %s: %v\n", f, err)
			hadErr = true
			continue
		}
		if *toStdout {
			fmt.Print(formatted)
		}
		if formatted == orig {
			continue
		}
		if *checkOnly {
			if !*toStdout {
				fmt.Println(f)
			} else {
				fmt.Fprintln(os.Stderr, f)
			}
			unformatted++
			continue
		}
		if *toStdout || !*writeBack {
			continue
		}
		if err := writeFileAtomic(f, []byte(formatted)); err != nil {
			fmt.Fprintf(os.Stderr, "fmt: write %s: %v\n", f, err)
			hadErr = true
			continue
		}
		fmt.Println(f)
	}

	if hadErr {
		return 1
	}
	if *checkOnly && unformatted > 0 {
		fmt.Fprintf(os.Stderr, "%d file(s) need formatting\n", unformatted)
		return 1
	}
	return 0
}

func cmdTest(args []string) int {
	fsFlags := flag.NewFlagSet("test", flag.ContinueOnError)
	verbose := fsFlags.Bool("v", false, "print verbose output for every test")
	filter := fsFlags.String("filter", "", "only run test functions containing this substring")
	seed := fsFlags.Int64("seed", 42, "deterministic VM PRNG seed")
	if err := fsFlags.Parse(args); err != nil {
		return 1
	}

	targets := fsFlags.Args()
	if len(targets) == 0 {
		targets = []string{"."}
	}

	files, err := collectAnmFiles(targets, true)
	if err != nil {
		fmt.Fprintf(os.Stderr, "test: %v\n", err)
		return 1
	}
	if len(files) == 0 {
		fmt.Fprintln(os.Stderr, "test: no *_test.anm files found")
		return 1
	}

	totalPassed := 0
	totalFailed := 0
	startAll := time.Now()

	for _, file := range files {
		fileStart := time.Now()
		res, err := runFrontendAndVerify(file)
		if err != nil {
			fmt.Fprintf(os.Stderr, "FAIL  %s (%s)\n      %v\n", file, time.Since(fileStart).Round(time.Millisecond), err)
			totalFailed++
			continue
		}
		if !res.AllOK() {
			fmt.Fprintf(os.Stderr, "FAIL  %s (%s) — formal verification failed\n", file, time.Since(fileStart).Round(time.Millisecond))
			for _, e := range res.sparkRep.Errors() {
				fmt.Fprintf(os.Stderr, "      %s\n", e)
			}
			for _, e := range res.ltsRep.Errors() {
				fmt.Fprintf(os.Stderr, "      %s\n", e)
			}
			for _, e := range res.petriRep.Errors() {
				fmt.Fprintf(os.Stderr, "      %s\n", e)
			}
			for _, e := range res.relRep.Errors() {
				fmt.Fprintf(os.Stderr, "      %s\n", e)
			}
			for _, e := range res.distRep.Errors() {
				fmt.Fprintf(os.Stderr, "      %s\n", e)
			}
			totalFailed++
			continue
		}

		compiled, err := vm.Compile(res.info, res.src, true)
		if err != nil {
			fmt.Fprintf(os.Stderr, "FAIL  %s — bytecode compile error: %v\n", file, err)
			totalFailed++
			continue
		}

		// Discover top-level zero-parameter `def test_*` functions defined in this file
		// (skipping functions flattened from imported modules).
		cleanFile := filepath.Clean(file)
		var testFuncs []string
		hasMain := false
		for _, decl := range res.info.Program.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			if fn.Span.File != "" && filepath.Clean(fn.Span.File) != cleanFile {
				continue
			}
			if fn.Name == "main" {
				hasMain = true
			}
			if strings.HasPrefix(fn.Name, "test_") && len(fn.Params) == 0 {
				if *filter == "" || strings.Contains(fn.Name, *filter) {
					testFuncs = append(testFuncs, fn.Name)
				}
			}
		}

		if len(testFuncs) == 0 {
			if *filter != "" {
				continue
			}
			// Verification-only (or main-based) test file.
			if hasMain {
				var outBuf bytes.Buffer
				machine := vm.NewVM(compiled, vm.RunOptions{Seed: *seed, Stdout: &outBuf})
				val, rerr := machine.Run()
				mainFailed, reason := checkTestResult(val, rerr, true)
				if mainFailed {
					fmt.Fprintf(os.Stderr, "FAIL  %s::main (%s)\n      %s\n", file, time.Since(fileStart).Round(time.Millisecond), reason)
					if outBuf.Len() > 0 {
						fmt.Fprint(os.Stderr, indentLines(outBuf.String(), "      "))
					}
					totalFailed++
					continue
				}
				if *verbose && outBuf.Len() > 0 {
					fmt.Print(indentLines(outBuf.String(), "      "))
				}
			}
			fmt.Printf("PASS  %s (%s)\n", file, time.Since(fileStart).Round(time.Millisecond))
			totalPassed++
			continue
		}

		for _, fnName := range testFuncs {
			tStart := time.Now()
			var outBuf bytes.Buffer
			machine := vm.NewVM(compiled, vm.RunOptions{Seed: *seed, Stdout: &outBuf})
			val, rerr := machine.CallFunction(fnName)
			failed, failedReason := checkTestResult(val, rerr, false)

			elapsed := time.Since(tStart).Round(time.Millisecond)
			if failed {
				fmt.Fprintf(os.Stderr, "FAIL  %s::%s (%s)\n      %s\n", file, fnName, elapsed, failedReason)
				if outBuf.Len() > 0 {
					fmt.Fprint(os.Stderr, indentLines(outBuf.String(), "      "))
				}
				totalFailed++
			} else {
				fmt.Printf("PASS  %s::%s (%s)\n", file, fnName, elapsed)
				if *verbose && outBuf.Len() > 0 {
					fmt.Print(indentLines(outBuf.String(), "      "))
				}
				totalPassed++
			}
		}
	}

	elapsedAll := time.Since(startAll).Round(time.Millisecond)
	if totalFailed > 0 {
		fmt.Fprintf(os.Stderr, "\nFAIL: %d passed, %d failed (%s)\n", totalPassed, totalFailed, elapsedAll)
		return 1
	}
	fmt.Printf("\nPASS: %d passed, 0 failed (%s)\n", totalPassed, elapsedAll)
	return 0
}

// writeFileAtomic replaces path via a same-directory temp file and rename so a
// failed write never truncates or partially rewrites the original source.
func writeFileAtomic(path string, data []byte) error {
	if resolved, err := filepath.EvalSymlinks(path); err == nil {
		path = resolved
	}
	mode := os.FileMode(0644)
	if st, err := os.Stat(path); err == nil {
		mode = st.Mode().Perm()
	}
	tmp, err := os.CreateTemp(filepath.Dir(path), "."+filepath.Base(path)+".fmt-*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	cleanup := func() { _ = os.Remove(tmpName) }
	if _, err := tmp.Write(data); err != nil {
		_ = tmp.Close()
		cleanup()
		return err
	}
	if err := tmp.Sync(); err != nil {
		_ = tmp.Close()
		cleanup()
		return err
	}
	if err := tmp.Close(); err != nil {
		cleanup()
		return err
	}
	if err := os.Chmod(tmpName, mode); err != nil {
		cleanup()
		return err
	}
	if err := os.Rename(tmpName, path); err != nil {
		cleanup()
		return err
	}
	return nil
}

func checkTestResult(val vm.Value, rerr error, isMain bool) (bool, string) {
	if rerr != nil {
		msg := rerr.Error()
		if msg == "" {
			msg = "runtime error (empty message)"
		}
		if isMain {
			return true, "runtime error: " + msg
		}
		return true, msg
	}
	if val.Kind == vm.ValVariant && val.Variant != nil && val.Variant.Name == "Err" {
		if isMain {
			return true, fmt.Sprintf("main() returned %s", val.String())
		}
		return true, fmt.Sprintf("returned %s", val.String())
	}
	if !isMain && val.Kind == vm.ValBool && !val.Bool {
		return true, "returned False"
	}
	if val.Kind == vm.ValInt && val.Int != 0 {
		if isMain {
			return true, fmt.Sprintf("main() returned non-zero status %d", val.Int)
		}
		return true, fmt.Sprintf("returned non-zero int %d", val.Int)
	}
	return false, ""
}

func collectAnmFiles(targets []string, testsOnly bool) ([]string, error) {
	seen := make(map[string]bool)
	var out []string
	add := func(p string) {
		clean := filepath.Clean(p)
		if !seen[clean] {
			seen[clean] = true
			out = append(out, clean)
		}
	}

	for _, t := range targets {
		info, err := os.Stat(t)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() {
			if !strings.HasSuffix(t, ".anm") {
				return nil, fmt.Errorf("%q is not an .anm file", t)
			}
			add(t)
			continue
		}
		err = filepath.WalkDir(t, func(path string, d fs.DirEntry, werr error) error {
			if werr != nil {
				return werr
			}
			if d.IsDir() {
				base := d.Name()
				if path != t && (base == ".git" || base == ".anima" || base == "node_modules" || base == "vendor" || base == "build" || base == "dist") {
					return filepath.SkipDir
				}
				return nil
			}
			if testsOnly {
				if strings.HasSuffix(d.Name(), "_test.anm") {
					add(path)
				}
			} else if strings.HasSuffix(d.Name(), ".anm") {
				add(path)
			}
			return nil
		})
		if err != nil {
			return nil, err
		}
	}
	sort.Strings(out)
	return out, nil
}

func cmdLint(args []string) int {
	fsFlags := flag.NewFlagSet("lint", flag.ContinueOnError)
	asJSON := fsFlags.Bool("json", false, "emit findings as JSON")
	denyWarnings := fsFlags.Bool("deny-warnings", false, "exit with non-zero status if any warning or hint is reported")
	if err := fsFlags.Parse(args); err != nil {
		return 1
	}

	targets := fsFlags.Args()
	if len(targets) == 0 {
		targets = []string{"."}
	}

	files, err := collectAnmFiles(targets, false)
	if err != nil {
		fmt.Fprintf(os.Stderr, "lint: %v\n", err)
		return 1
	}
	if len(files) == 0 {
		fmt.Fprintln(os.Stderr, "lint: no .anm files found")
		return 1
	}

	var all []lint.Finding
	parseErrors := 0
	for _, f := range files {
		raw, err := os.ReadFile(f)
		if err != nil {
			fmt.Fprintf(os.Stderr, "lint: read %s: %v\n", f, err)
			parseErrors++
			continue
		}
		findings, err := lint.AnalyzeSource(f, string(raw))
		if err != nil {
			fmt.Fprintf(os.Stderr, "lint: parse %s: %v\n", f, err)
			parseErrors++
			continue
		}
		all = append(all, findings...)
	}

	if *asJSON {
		if all == nil {
			all = []lint.Finding{}
		}
		enc := json.NewEncoder(os.Stdout)
		enc.SetIndent("", "  ")
		_ = enc.Encode(all)
	} else {
		for _, f := range all {
			fmt.Printf("%s:%d:%d: %s[%s/%s]: %s\n", f.Span.File, f.Span.Line, f.Span.Col, f.Severity, f.Code, f.Rule, f.Message)
			if f.Fix != "" {
				fmt.Printf("  help: %s\n", f.Fix)
			}
		}
		if len(all) == 0 && parseErrors == 0 {
			fmt.Printf("lint: %d file(s) clean\n", len(files))
		} else {
			fmt.Printf("lint: %d finding(s) across %d file(s)\n", len(all), len(files))
		}
	}

	if parseErrors > 0 {
		return 1
	}
	if *denyWarnings && len(all) > 0 {
		return 1
	}
	return 0
}

func cmdDoc(args []string) int {
	fs := flag.NewFlagSet("doc", flag.ExitOnError)
	formatFlag := fs.String("format", "md", "output format: md or json")
	outPath := fs.String("o", "", "output file (single input) or directory (multiple inputs); default stdout")
	_ = fs.Parse(args)

	if *formatFlag != "md" && *formatFlag != "json" {
		fmt.Fprintf(os.Stderr, "doc: unsupported format %q (expected md or json)\n", *formatFlag)
		return 1
	}

	files, err := collectAnmFiles(fs.Args(), false)
	if err != nil {
		fmt.Fprintf(os.Stderr, "doc: %v\n", err)
		return 1
	}
	if len(files) == 0 {
		fmt.Fprintln(os.Stderr, "doc: no .anm files found")
		return 1
	}

	mods := make([]*docgen.ModuleDoc, 0, len(files))
	for _, f := range files {
		raw, err := os.ReadFile(f)
		if err != nil {
			fmt.Fprintf(os.Stderr, "doc: read %s: %v\n", f, err)
			return 1
		}
		mod, err := docgen.BuildModuleDoc(f, string(raw))
		if err != nil {
			fmt.Fprintf(os.Stderr, "doc: parse %s: %v\n", f, err)
			return 1
		}
		mods = append(mods, mod)
	}

	if *formatFlag == "json" {
		var payload any = mods
		if len(mods) == 1 {
			payload = mods[0]
		}
		enc, err := json.MarshalIndent(payload, "", "  ")
		if err != nil {
			fmt.Fprintf(os.Stderr, "doc: encode json: %v\n", err)
			return 1
		}
		enc = append(enc, '\n')
		if *outPath == "" {
			_, _ = os.Stdout.Write(enc)
			return 0
		}
		if err := os.WriteFile(*outPath, enc, 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "doc: write %s: %v\n", *outPath, err)
			return 1
		}
		return 0
	}

	// Markdown output.
	if *outPath == "" {
		for i, mod := range mods {
			if i > 0 {
				fmt.Println("---")
				fmt.Println()
			}
			fmt.Print(docgen.RenderMarkdown(mod))
		}
		return 0
	}

	if len(mods) == 1 && strings.HasSuffix(strings.ToLower(*outPath), ".md") {
		if err := os.WriteFile(*outPath, []byte(docgen.RenderMarkdown(mods[0])), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "doc: write %s: %v\n", *outPath, err)
			return 1
		}
		return 0
	}

	if err := os.MkdirAll(*outPath, 0o755); err != nil {
		fmt.Fprintf(os.Stderr, "doc: mkdir %s: %v\n", *outPath, err)
		return 1
	}
	usedOutNames := make(map[string]bool)
	for _, mod := range mods {
		base := mod.Name
		outName := base + ".md"
		for n := 2; usedOutNames[outName]; n++ {
			outName = fmt.Sprintf("%s_%d.md", base, n)
		}
		usedOutNames[outName] = true
		dst := filepath.Join(*outPath, outName)
		if err := os.WriteFile(dst, []byte(docgen.RenderMarkdown(mod)), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "doc: write %s: %v\n", dst, err)
			return 1
		}
	}
	return 0
}

func indentLines(s, prefix string) string {
	lines := strings.Split(strings.TrimRight(s, "\n"), "\n")
	for i, l := range lines {
		lines[i] = prefix + l
	}
	return strings.Join(lines, "\n") + "\n"
}
