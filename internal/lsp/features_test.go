package lsp

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func decodeResult(t *testing.T, res any, dst any) {
	t.Helper()
	b, err := json.Marshal(res)
	if err != nil {
		t.Fatalf("marshal result: %v", err)
	}
	if err := json.Unmarshal(b, dst); err != nil {
		t.Fatalf("unmarshal result (%s): %v", string(b), err)
	}
}

func TestVerificationFixRechecksEditedBuffer(t *testing.T) {
	tc, cleanup := newTestServer(t)
	defer cleanup()
	uri := PathToURI(filepath.Join(t.TempDir(), "divide.anm"))
	src := "def divide(x: int) -> int:\n    return 10 / x\n"
	tc.call("initialize", map[string]any{})
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{TextDocument: TextDocumentItem{URI: uri, Version: 1, Text: src}})
	issues := tc.readDiagnostics().Diagnostics
	if len(issues) != 1 || issues[0].Data == nil || issues[0].Data.Status != "failed" || issues[0].Range.Start.Line != 1 {
		t.Fatalf("bad diagnostics: %+v", issues)
	}
	params := CodeActionParams{TextDocument: TextDocumentIdentifier{URI: uri}, Range: issues[0].Range, Context: CodeActionContext{Diagnostics: issues}}
	var actions []CodeAction
	decodeResult(t, tc.call("textDocument/codeAction", params).Result, &actions)
	if len(actions) != 1 || actions[0].IsPreferred {
		t.Fatalf("expected explicit contract edit: %+v, %+v", actions, issues[0].Data)
	}
	edit := actions[0].Edit.Changes[uri][0]
	if edit.Range.Start != (Position{Line: 1}) || edit.NewText != "    requires: x != 0\n" {
		t.Fatal(edit)
	}
	edited := strings.Replace(src, "\n", "\n"+edit.NewText, 1)
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{TextDocument: VersionedTextDocumentIdentifier{URI: uri, Version: 2}, ContentChanges: []TextDocumentContentChangeEvent{{Text: edited}}})
	if got := tc.readDiagnostics().Diagnostics; len(got) != 0 {
		t.Fatalf("after repair: %+v", got)
	}
	decodeResult(t, tc.call("textDocument/codeAction", params).Result, &actions)
	if len(actions) != 0 {
		t.Fatal("stale edit offered")
	}
}

func TestArgparseSourceTooling(t *testing.T) {
	tc, cleanup := newTestServer(t)
	defer cleanup()
	tc.call("initialize", map[string]any{})
	uri := PathToURI(filepath.Join(t.TempDir(), "app.anm"))
	src := `import std.argparse as ap
def main() -> int:
    print(ap.integer("count", "n", 3, "Count"))
    return 0
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{TextDocument: TextDocumentItem{URI: uri, Version: 1, Text: src}})
	if got := tc.readDiagnostics().Diagnostics; len(got) != 0 {
		t.Fatalf("unexpected diagnostics: %+v", got)
	}
	p := TextDocumentPositionParams{TextDocument: TextDocumentIdentifier{URI: uri}, Position: Position{Line: 2, Character: len("    print(ap.")}}
	var comp CompletionList
	decodeResult(t, tc.call("textDocument/completion", p).Result, &comp)
	found := false
	for _, item := range comp.Items {
		if strings.HasPrefix(item.Label, "_") {
			t.Errorf("private completion: %s", item.Label)
		}
		if item.Label == "integer" && strings.Contains(item.InsertText, "fallback") {
			found = true
		}
	}
	if !found {
		t.Fatal(comp)
	}
	var hover Hover
	decodeResult(t, tc.call("textDocument/hover", p).Result, &hover)
	if !strings.Contains(hover.Contents.Value, "signed decimal") {
		t.Fatal(hover)
	}
	p.Position.Character += len(`integer("count", `)
	var sig SignatureHelp
	decodeResult(t, tc.call("textDocument/signatureHelp", p).Result, &sig)
	if len(sig.Signatures) != 1 || sig.ActiveParameter != 1 || !strings.Contains(sig.Signatures[0].Label, "fallback: int") {
		t.Fatal(sig)
	}
}

func TestStdlibDownloadAndDecimalSignatures(t *testing.T) {
	tc, cleanup := newTestServer(t)
	defer cleanup()
	tc.call("initialize", map[string]any{})
	uri := PathToURI(filepath.Join(t.TempDir(), "app.anm"))
	src := `import std.requests as req
import std.decimal as dec
def main() -> int:
    print(req.download("url", {}, "file", 32, timeout_ms=50))
    print(dec.parse("1.20", 2))
    return 0
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{TextDocument: TextDocumentItem{URI: uri, Version: 1, Text: src}})
	if got := tc.readDiagnostics().Diagnostics; len(got) != 0 {
		t.Fatalf("unexpected diagnostics: %+v", got)
	}
	for _, test := range []struct {
		line         int
		prefix, want string
	}{
		{3, `    print(req.download("url", `, "headers: map[str, str]"},
		{4, `    print(dec.parse("1.20", `, "scale: int"},
	} {
		p := TextDocumentPositionParams{TextDocument: TextDocumentIdentifier{URI: uri}, Position: Position{Line: test.line, Character: len(test.prefix)}}
		var sig SignatureHelp
		decodeResult(t, tc.call("textDocument/signatureHelp", p).Result, &sig)
		if len(sig.Signatures) != 1 || sig.ActiveParameter != 1 || !strings.Contains(sig.Signatures[0].Label, test.want) {
			t.Errorf("wanted %s, got %+v", test.want, sig)
		}
	}
}

func TestLSPFullCapabilities(t *testing.T) {
	tc, cleanup := newTestServer(t)
	defer cleanup()

	tmp := t.TempDir()
	mainPath := filepath.Join(tmp, "app.anm")
	mainURI := PathToURI(mainPath)

	initMsg := tc.call("initialize", map[string]any{"rootUri": PathToURI(tmp)})
	var initRes InitializeResult
	decodeResult(t, initMsg.Result, &initRes)
	if !initRes.Capabilities.DocumentFormattingProvider ||
		!initRes.Capabilities.CodeActionProvider ||
		!initRes.Capabilities.ReferencesProvider ||
		!initRes.Capabilities.DocumentHighlightProvider ||
		!initRes.Capabilities.InlayHintProvider ||
		!initRes.Capabilities.FoldingRangeProvider ||
		!initRes.Capabilities.WorkspaceSymbolProvider ||
		initRes.Capabilities.SignatureHelpProvider == nil ||
		initRes.Capabilities.RenameProvider == nil {
		t.Fatalf("expected all new capabilities advertised, got: %+v", initRes.Capabilities)
	}

	src := `import std.io as io
import std.json as js

entity Car:
    floor: int
    door_open: bool

def add(a: int, b: int) -> int:
    total = a + b
    unused_val = 42
    return total

def demo(car: Car, xs: list[int]) -> int:
    s = "hello"
    v = add(1, 2)
    return car.floor + len(xs) + len(s) + v
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{
			URI:        mainURI,
			LanguageID: "anima",
			Version:    1,
			Text:       src,
		},
	})
	diags := tc.readDiagnostics()

	// 1. Lint diagnostics (W001 unused import js, W002 unused local unused_val)
	hasW001 := false
	hasW002 := false
	var w001Diag, w002Diag Diagnostic
	for _, d := range diags.Diagnostics {
		if d.Source == "anima-lint" && d.Code == "W001" {
			hasW001 = true
			w001Diag = d
		}
		if d.Source == "anima-lint" && d.Code == "W002" {
			hasW002 = true
			w002Diag = d
		}
	}
	if !hasW001 || !hasW002 {
		t.Fatalf("expected W001 and W002 lint diagnostics, got: %+v", diags.Diagnostics)
	}

	// 2. Code Actions (quick fixes for W001 and W002)
	caMsg := tc.call("textDocument/codeAction", CodeActionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Range:        w001Diag.Range,
		Context:      CodeActionContext{Diagnostics: []Diagnostic{w001Diag}},
	})
	var actions []CodeAction
	decodeResult(t, caMsg.Result, &actions)
	if len(actions) == 0 || !strings.Contains(actions[0].Title, "Remove unused import") {
		t.Fatalf("expected Remove unused import quick fix, got: %+v", actions)
	}

	caMsg2 := tc.call("textDocument/codeAction", CodeActionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Range:        w002Diag.Range,
		Context:      CodeActionContext{Diagnostics: []Diagnostic{w002Diag}},
	})
	var actions2 []CodeAction
	decodeResult(t, caMsg2.Result, &actions2)
	if len(actions2) == 0 || !strings.Contains(actions2[0].Title, "Prefix unused identifier with '_'") {
		t.Fatalf("expected prefix with '_' quick fix for W002, got: %+v", actions2)
	}

	// 3. Stdlib dot completion (`io.`) & Entity field completion (`car.`) & List method completion (`xs.`)
	srcWithDots := src + `
def probe(car: Car, xs: list[int]) -> int:
    a = io.
    b = car.
    c = xs.
    d = add(1, 
    return 0
`
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument: VersionedTextDocumentIdentifier{URI: mainURI, Version: 2},
		ContentChanges: []TextDocumentContentChangeEvent{
			{Text: srcWithDots},
		},
	})
	_ = tc.readDiagnostics()

	lines := strings.Split(srcWithDots, "\n")
	findLine := func(needle string) int {
		for i, ln := range lines {
			if strings.Contains(ln, needle) {
				return i
			}
		}
		t.Fatalf("line containing %q not found", needle)
		return -1
	}

	// Stdlib completion: `io.`
	ioLine := findLine("a = io.")
	compMsg := tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: ioLine, Character: len(lines[ioLine])},
	})
	var compList CompletionList
	decodeResult(t, compMsg.Result, &compList)
	foundPrompt := false
	for _, it := range compList.Items {
		if it.Label == "prompt" {
			foundPrompt = true
			if it.InsertTextFormat != InsertTextFormatSnippet {
				t.Errorf("expected snippet insertTextFormat for io.prompt, got %d", it.InsertTextFormat)
			}
		}
	}
	if !foundPrompt {
		t.Errorf("expected io.prompt in std.io completion, got %+v", compList.Items)
	}

	// Entity field completion: `car.`
	carLine := findLine("b = car.")
	compMsg = tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: carLine, Character: len(lines[carLine])},
	})
	compList = CompletionList{}
	decodeResult(t, compMsg.Result, &compList)
	foundFloor := false
	for _, it := range compList.Items {
		if it.Label == "floor" && it.Kind == CompletionKindField {
			foundFloor = true
		}
	}
	if !foundFloor {
		t.Errorf("expected Car.floor in car. completion, got %+v", compList.Items)
	}

	// List method completion: `xs.`
	xsLine := findLine("c = xs.")
	compMsg = tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: xsLine, Character: len(lines[xsLine])},
	})
	compList = CompletionList{}
	decodeResult(t, compMsg.Result, &compList)
	foundAppend := false
	for _, it := range compList.Items {
		if it.Label == "append" {
			foundAppend = true
		}
	}
	if !foundAppend {
		t.Errorf("expected list.append in xs. completion, got %+v", compList.Items)
	}

	// 4. Signature Help inside `add(1, `
	sigLine := findLine("d = add(1, ")
	sigMsg := tc.call("textDocument/signatureHelp", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: sigLine, Character: len(lines[sigLine])},
	})
	var sigHelp SignatureHelp
	decodeResult(t, sigMsg.Result, &sigHelp)
	if len(sigHelp.Signatures) == 0 || sigHelp.ActiveParameter != 1 {
		t.Fatalf("expected signatureHelp for add with activeParameter=1, got %+v", sigHelp)
	}
	if !strings.Contains(sigHelp.Signatures[0].Label, "def add(a: int, b: int) -> int") {
		t.Errorf("unexpected signature label: %q", sigHelp.Signatures[0].Label)
	}

	// Switch back to valid source for formatting, references, rename, inlay hints, folding, workspace symbols
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument: VersionedTextDocumentIdentifier{URI: mainURI, Version: 3},
		ContentChanges: []TextDocumentContentChangeEvent{
			{Text: src},
		},
	})
	_ = tc.readDiagnostics()

	// 5. Formatting (unformatted source)
	unformatted := "def   foo(x:int)->int:\n    return   x+1\n"
	fmtURI := PathToURI(filepath.Join(tmp, "fmt.anm"))
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: fmtURI, LanguageID: "anima", Version: 1, Text: unformatted},
	})
	_ = tc.readDiagnostics()
	fmtMsg := tc.call("textDocument/formatting", DocumentFormattingParams{
		TextDocument: TextDocumentIdentifier{URI: fmtURI},
		Options:      FormattingOptions{TabSize: 4, InsertSpaces: true},
	})
	var edits []TextEdit
	decodeResult(t, fmtMsg.Result, &edits)
	if len(edits) != 1 || !strings.Contains(edits[0].NewText, "def foo(x:int) -> int:") {
		t.Fatalf("expected formatted text edit, got %+v", edits)
	}

	// 6. References & Document Highlight for local `total` (line 8 in src: `    total = a + b`)
	refMsg := tc.call("textDocument/references", ReferenceParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 8, Character: 5},
		Context:      ReferenceContext{IncludeDeclaration: true},
	})
	var refs []Location
	decodeResult(t, refMsg.Result, &refs)
	if len(refs) != 2 {
		t.Fatalf("expected 2 references for local 'total', got %d: %+v", len(refs), refs)
	}

	hlMsg := tc.call("textDocument/documentHighlight", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 8, Character: 5},
	})
	var hls []DocumentHighlight
	decodeResult(t, hlMsg.Result, &hls)
	if len(hls) != 2 {
		t.Fatalf("expected 2 highlights for 'total', got %d", len(hls))
	}

	// 7. Prepare Rename + Rename local `total` -> `sum_val`
	prepMsg := tc.call("textDocument/prepareRename", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 8, Character: 5},
	})
	var prep PrepareRenameResult
	decodeResult(t, prepMsg.Result, &prep)
	if prep.Placeholder != "total" {
		t.Fatalf("expected prepareRename placeholder 'total', got %q", prep.Placeholder)
	}

	renMsg := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 8, Character: 5},
		NewName:      "sum_val",
	})
	var wsEdit WorkspaceEdit
	decodeResult(t, renMsg.Result, &wsEdit)
	if len(wsEdit.Changes[mainURI]) != 2 {
		t.Fatalf("expected 2 rename edits for 'total', got %+v", wsEdit.Changes)
	}

	// 8. Inlay Hints (`total = a + b` should show `: int`)
	ihMsg := tc.call("textDocument/inlayHint", InlayHintParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Range: Range{
			Start: Position{Line: 0, Character: 0},
			End:   Position{Line: 20, Character: 0},
		},
	})
	var hints []InlayHint
	decodeResult(t, ihMsg.Result, &hints)
	foundIntHint := false
	for _, h := range hints {
		if h.Position.Line == 8 && h.Label == ": int" {
			foundIntHint = true
		}
	}
	if !foundIntHint {
		t.Errorf("expected ': int' inlay hint on line 8, got %+v", hints)
	}

	// 9. Folding Ranges
	foldMsg := tc.call("textDocument/foldingRange", FoldingRangeParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
	})
	var folds []FoldingRange
	decodeResult(t, foldMsg.Result, &folds)
	if len(folds) < 3 {
		t.Errorf("expected at least 3 folding ranges (Car, add, demo), got %+v", folds)
	}

	// 10. Workspace Symbols
	wsMsg := tc.call("workspace/symbol", WorkspaceSymbolParams{Query: "Car"})
	var syms []SymbolInformation
	decodeResult(t, wsMsg.Result, &syms)
	foundCar := false
	for _, s := range syms {
		if s.Name == "Car" {
			foundCar = true
		}
	}
	if !foundCar {
		t.Errorf("expected workspace symbol 'Car', got %+v", syms)
	}
}

func TestLSPRenameAndCodeActionSafety(t *testing.T) {
	tc, cleanup := newTestServer(t)
	defer cleanup()

	tmp := t.TempDir()
	libPath := filepath.Join(tmp, "lib.anm")
	libURI := PathToURI(libPath)
	closedImporterPath := filepath.Join(tmp, "caller.anm")
	closedImporterURI := PathToURI(closedImporterPath)

	closedImporterSrc := `import "./lib.anm" as lib

def use_it() -> int:
    return lib.helper(1)
`
	if err := os.WriteFile(closedImporterPath, []byte(closedImporterSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	_ = tc.call("initialize", map[string]any{"rootUri": PathToURI(tmp)})

	libSrc := `entity Car:
    floor: int

def helper(floor: int) -> int:
    c = Car(floor=1)
    msg = f"你好 {floor} {c.floor}"
    print(msg)
    return floor + c.floor

def safety(unused_param: int) -> int:
    x = 1
    match x:
        1 -> x = x
        _ -> x = 2
    return x
    if x > 0:
        return 1
`
	if err := os.WriteFile(libPath, []byte(libSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{
			URI:        libURI,
			LanguageID: "anima",
			Version:    1,
			Text:       libSrc,
		},
	})
	diags := tc.readDiagnostics()

	// 1. Rename local parameter `floor` (line 3: `def helper(floor: int) -> int:`)
	// Must rename: param decl (line 3), f-string `{floor}` (line 5, UTF-16 column!), return `floor` (line 7).
	// Must NOT touch: `Car(floor=1)` (line 4), `c.floor` (line 5 & line 7), or entity field `floor: int` (line 1).
	renMsg := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: libURI},
		Position:     Position{Line: 3, Character: 12},
		NewName:      "lvl",
	})
	var wsEdit WorkspaceEdit
	decodeResult(t, renMsg.Result, &wsEdit)
	edits := wsEdit.Changes[libURI]
	if len(edits) != 3 {
		t.Fatalf("expected exactly 3 edits for local 'floor' (decl, f-string, return), got %d: %+v", len(edits), edits)
	}
	// Verify line 5 edit is UTF-16 column 16 (`    msg = f"你好 {` = 16 UTF-16 units, NOT 20 UTF-8 bytes!).
	foundFStrEdit := false
	for _, ed := range edits {
		if ed.Range.Start.Line == 5 {
			foundFStrEdit = true
			if ed.Range.Start.Character != 16 || ed.Range.End.Character != 21 {
				t.Errorf("expected UTF-16 range [16,21] on Unicode f-string line, got [%d,%d]", ed.Range.Start.Character, ed.Range.End.Character)
			}
		}
		if ed.Range.Start.Line == 1 || ed.Range.Start.Line == 4 {
			t.Errorf("rename of local 'floor' must not touch entity field or named arg on line %d", ed.Range.Start.Line)
		}
	}
	if !foundFStrEdit {
		t.Errorf("expected f-string interpolation {floor} on line 5 to be renamed, got %+v", edits)
	}

	// 2. Rename top-level function `helper` (line 3: `def helper(...)`)
	// Must update BOTH lib.anm AND closed caller.anm!
	renTop := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: libURI},
		Position:     Position{Line: 3, Character: 5},
		NewName:      "compute",
	})
	var wsTop WorkspaceEdit
	decodeResult(t, renTop.Result, &wsTop)
	if len(wsTop.Changes[libURI]) != 1 {
		t.Errorf("expected 1 edit in lib.anm for 'helper', got %+v", wsTop.Changes[libURI])
	}
	if len(wsTop.Changes[closedImporterURI]) != 1 {
		t.Errorf("expected 1 edit in closed caller.anm for 'lib.helper', got %+v", wsTop.Changes[closedImporterURI])
	}

	// 3. CodeAction safety: W003, W005 on block header, W009 on inline match arm must NOT offer destructive quick fixes.
	for _, d := range diags.Diagnostics {
		if d.Source != "anima-lint" {
			continue
		}
		if d.Code == "W003" || d.Code == "W005" || d.Code == "W009" {
			caMsg := tc.call("textDocument/codeAction", CodeActionParams{
				TextDocument: TextDocumentIdentifier{URI: libURI},
				Range:        d.Range,
				Context:      CodeActionContext{Diagnostics: []Diagnostic{d}},
			})
			var acts []CodeAction
			decodeResult(t, caMsg.Result, &acts)
			if len(acts) != 0 {
				t.Errorf("expected no unsafe quick fix for %s on line %d, got %+v", d.Code, d.Range.Start.Line, acts)
			}
		}
	}

	// 4. Escaped f-string braces `f"\{{name}}"` must NOT be treated as an interpolation reference,
	// and an escaped newline inside an interpolation must still map to the exact raw offset.
	escPath := filepath.Join(tmp, "esc.anm")
	escURI := PathToURI(escPath)
	escSrc := `def foo(name: int) -> int:
    s = f"\{{name}}"
    t = f"name {(1 +\nname)}"
    print(s)
    print(t)
    return name
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: escURI, LanguageID: "anima", Version: 1, Text: escSrc},
	})
	_ = tc.readDiagnostics()
	escRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: escURI},
		Position:     Position{Line: 0, Character: 9},
		NewName:      "title",
	})
	var escEdit WorkspaceEdit
	decodeResult(t, escRen.Result, &escEdit)
	if len(escEdit.Changes[escURI]) != 3 {
		t.Fatalf("expected 3 edits (param + interpolation after \\n + return), got %+v", escEdit.Changes[escURI])
	}
	// Verify the interpolation edit is on line 2 at the `name` AFTER `\n` (col 22), NOT literal "name" at col 10.
	foundAfterNL := false
	for _, ed := range escEdit.Changes[escURI] {
		if ed.Range.Start.Line == 2 {
			if ed.Range.Start.Character != 22 {
				t.Fatalf("expected interpolation edit at col 22 after \\n, got %+v", ed)
			}
			foundAfterNL = true
		}
	}
	if !foundAfterNL {
		t.Fatalf("expected edit on line 2, got %+v", escEdit.Changes[escURI])
	}

	// 5. Multiple loop variables shadowing a top-level function only shadow inside each loop, not outside.
	loopPath := filepath.Join(tmp, "loopshadow.anm")
	loopURI := PathToURI(loopPath)
	loopSrc := `def item(x: int) -> int:
    return x + 1

def caller(xs: list[int], ys: list[int]) -> int:
    a = item(1)
    acc = 0
    for item in xs:
        acc = acc + item
    b = item(2)
    for item in ys:
        acc = acc + item
    c = item(3)
    return a + acc + b + c
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: loopURI, LanguageID: "anima", Version: 1, Text: loopSrc},
	})
	_ = tc.readDiagnostics()
	loopRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: loopURI},
		Position:     Position{Line: 0, Character: 5},
		NewName:      "inc",
	})
	var loopEdit WorkspaceEdit
	decodeResult(t, loopRen.Result, &loopEdit)
	if len(loopEdit.Changes[loopURI]) != 4 {
		t.Fatalf("expected 4 edits (decl + item(1) + item(2) + item(3), excluding both loop vars), got %+v", loopEdit.Changes[loopURI])
	}

	// 6. Find All References starting on imported call `lib.helper(1)` must return both lib.anm and caller.anm,
	// while a parameter shadowing `lib` must NOT jump to lib.anm.
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: closedImporterURI, LanguageID: "anima", Version: 1, Text: closedImporterSrc},
	})
	_ = tc.readDiagnostics()
	impRefsMsg := tc.call("textDocument/references", ReferenceParams{
		TextDocument: TextDocumentIdentifier{URI: closedImporterURI},
		Position:     Position{Line: 3, Character: 16},
		Context:      ReferenceContext{IncludeDeclaration: true},
	})
	var impRefs []Location
	decodeResult(t, impRefsMsg.Result, &impRefs)
	if len(impRefs) != 2 {
		t.Fatalf("expected 2 cross-file references from lib.helper(1), got %+v", impRefs)
	}

	shadowImpPath := filepath.Join(tmp, "shadow_imp.anm")
	shadowImpURI := PathToURI(shadowImpPath)
	shadowImpSrc := `import "./lib.anm" as lib

entity Box:
    helper: int

def use_param(lib: Box) -> int:
    return lib.helper
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: shadowImpURI, LanguageID: "anima", Version: 1, Text: shadowImpSrc},
	})
	_ = tc.readDiagnostics()
	shRefsMsg := tc.call("textDocument/references", ReferenceParams{
		TextDocument: TextDocumentIdentifier{URI: shadowImpURI},
		Position:     Position{Line: 6, Character: 16},
		Context:      ReferenceContext{IncludeDeclaration: true},
	})
	var shRefs []Location
	decodeResult(t, shRefsMsg.Result, &shRefs)
	for _, loc := range shRefs {
		if loc.URI == libURI {
			t.Fatalf("expected shadowed parameter `lib.helper` not to resolve to imported lib.anm, got %+v", shRefs)
		}
	}

	// 7. Multiline `for` header, branch-scoped shadowing, and RHS/iterable references before rebinding.
	scopePath := filepath.Join(tmp, "scope_edges.anm")
	scopeURI := PathToURI(scopePath)
	scopeSrc := `import "./lib.anm" as lib

def item(x: int) -> int:
    return x + 1

def test_edges(xs: list[int], flag: bool) -> int:
    acc = 0
    for item in (
        xs
    ):
        acc = acc + item
    if flag:
        lib = lib.helper(1)
        acc = acc + lib
    return acc + lib.helper(2) + item(3)
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: scopeURI, LanguageID: "anima", Version: 1, Text: scopeSrc},
	})
	_ = tc.readDiagnostics()
	// Rename `item`: should update decl + `item(3)` only (NOT the multiline `for item` or `acc + item` inside body).
	mlRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: scopeURI},
		Position:     Position{Line: 2, Character: 5},
		NewName:      "inc",
	})
	var mlEdit WorkspaceEdit
	decodeResult(t, mlRen.Result, &mlEdit)
	if len(mlEdit.Changes[scopeURI]) != 2 {
		t.Fatalf("expected 2 edits for item (decl + item(3), excluding multiline for-loop), got %+v", mlEdit.Changes[scopeURI])
	}
	// References on `lib.helper(2)` (line 14): should include BOTH `lib.helper(1)` (RHS of `lib = lib.helper(1)`)
	// AND `lib.helper(2)` (after `if` branch ended) in scope_edges.anm!
	edgeRefsMsg := tc.call("textDocument/references", ReferenceParams{
		TextDocument: TextDocumentIdentifier{URI: scopeURI},
		Position:     Position{Line: 14, Character: 22},
		Context:      ReferenceContext{IncludeDeclaration: true},
	})
	var edgeRefs []Location
	decodeResult(t, edgeRefsMsg.Result, &edgeRefs)
	scopeCount := 0
	for _, loc := range edgeRefs {
		if loc.URI == scopeURI {
			scopeCount++
		}
	}
	if scopeCount != 2 {
		t.Fatalf("expected 2 references to lib.helper in scope_edges.anm (RHS of rebind + post-if), got %d: %+v", scopeCount, edgeRefs)
	}

	// 8. Parameter sharing an import alias must NOT hide qualified type annotations (`lib.Item`) inside the function.
	typeLibPath := filepath.Join(tmp, "typelib.anm")
	typeLibURI := PathToURI(typeLibPath)
	typeLibSrc := `entity Item:
    v: int
`
	if err := os.WriteFile(typeLibPath, []byte(typeLibSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: typeLibURI, LanguageID: "anima", Version: 1, Text: typeLibSrc},
	})
	_ = tc.readDiagnostics()

	typeUsePath := filepath.Join(tmp, "typeuse.anm")
	typeUseURI := PathToURI(typeUsePath)
	typeUseSrc := `import "./typelib.anm" as tl

entity Holder:
    Item: int

def keep(tl: tl.Item, cb: fn(int) -> tl.Item, opt: Option[int]) -> tl.Item:
    copy: tl.Item = tl
    m: map[str, tl.Item] = {}
    match opt:
        Some(v) -> c: tl.Item = cb(v)
        None -> pass
    return copy

def field_not_type(tl: Holder, opt: Option[int], k: str) -> int:
    m = {k: tl.Item}
    match opt:
        Some(v) -> return tl.Item + v
        None -> return m[k]

def generic_args(items: list[Holder]) -> int:
    xs = items |> map(tl => make[tl.Item](tl.Item))
    ys = items |> map(tl => f"{make[tl.Item](tl.Item)}")
    return len(xs) + len(ys)
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: typeUseURI, LanguageID: "anima", Version: 1, Text: typeUseSrc},
	})
	_ = tc.readDiagnostics()
	for _, pos := range []Position{{Line: 0, Character: 26}, {Line: 6, Character: 11}} {
		var aliasRefs []Location
		decodeResult(t, tc.call("textDocument/references", ReferenceParams{TextDocument: TextDocumentIdentifier{URI: typeUseURI}, Position: pos, Context: ReferenceContext{IncludeDeclaration: true}}).Result, &aliasRefs)
		if len(aliasRefs) != 9 {
			t.Fatalf("expected alias and eight type references, got %+v", aliasRefs)
		}
	}
	typeRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: typeLibURI},
		Position:     Position{Line: 0, Character: 8},
		NewName:      "Entry",
	})
	var typeEdit WorkspaceEdit
	decodeResult(t, typeRen.Result, &typeEdit)
	if len(typeEdit.Changes[typeUseURI]) != 8 {
		t.Fatalf("expected 6 annotations and 2 generic type arguments, got %+v", typeEdit.Changes[typeUseURI])
	}
	for _, edit := range typeEdit.Changes[typeUseURI][6:] {
		line := strings.Split(typeUseSrc, "\n")[edit.Range.Start.Line]
		if !strings.HasPrefix(line[edit.Range.Start.Character:], "Item]") {
			t.Fatalf("edited field instead of type argument: %+v", edit)
		}
		var fromArg WorkspaceEdit
		decodeResult(t, tc.call("textDocument/rename", RenameParams{
			TextDocument: TextDocumentIdentifier{URI: typeUseURI}, Position: edit.Range.Start, NewName: "Entry",
		}).Result, &fromArg)
		if len(fromArg.Changes[typeUseURI]) != 8 || len(fromArg.Changes[typeLibURI]) != 1 {
			t.Fatalf("rename from generic argument: %+v", fromArg)
		}
	}

	// 9. Inline match arm binding a top-level function name must NOT hide calls in sibling match arms.
	matchPath := filepath.Join(tmp, "match_inline.anm")
	matchURI := PathToURI(matchPath)
	matchSrc := `def item(x: int) -> int:
    return x + 1

def dispatch(opt: Option[int]) -> int:
    match opt:
        Some(item) -> return item + 1
        None -> return item(0)
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: matchURI, LanguageID: "anima", Version: 1, Text: matchSrc},
	})
	_ = tc.readDiagnostics()
	matchRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: matchURI},
		Position:     Position{Line: 0, Character: 5},
		NewName:      "inc",
	})
	var matchEdit WorkspaceEdit
	decodeResult(t, matchRen.Result, &matchEdit)
	if len(matchEdit.Changes[matchURI]) != 2 {
		t.Fatalf("expected 2 edits for item (decl + None arm's item(0)), got %+v", matchEdit.Changes[matchURI])
	}

	// 10. Top-level rename must NOT rewrite named argument labels (`identity(item = 7)`).
	namedTopPath := filepath.Join(tmp, "named_top.anm")
	namedTopURI := PathToURI(namedTopPath)
	namedTopSrc := `def item(x: int) -> int:
    return x + 1

def identity(item: int) -> int:
    return item

def use_named() -> int:
    item = identity(item = 7)
    return item
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: namedTopURI, LanguageID: "anima", Version: 1, Text: namedTopSrc},
	})
	_ = tc.readDiagnostics()
	namedTopRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: namedTopURI},
		Position:     Position{Line: 0, Character: 5},
		NewName:      "inc",
	})
	var namedTopEdit WorkspaceEdit
	decodeResult(t, namedTopRen.Result, &namedTopEdit)
	if len(namedTopEdit.Changes[namedTopURI]) != 1 {
		t.Fatalf("expected 1 edit for top-level item (decl only, NOT named arg label), got %+v", namedTopEdit.Changes[namedTopURI])
	}

	// 11. Multiline f-string interpolation rename (`f"""..."""`).
	mlFstrPath := filepath.Join(tmp, "ml_fstr.anm")
	mlFstrURI := PathToURI(mlFstrPath)
	mlFstrSrc := `def greet(user: str) -> str:
    msg = f"""
        Hello {user}!
        Welcome back, {user}.
        """
    return msg
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: mlFstrURI, LanguageID: "anima", Version: 1, Text: mlFstrSrc},
	})
	_ = tc.readDiagnostics()
	mlFstrRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: mlFstrURI},
		Position:     Position{Line: 0, Character: 11},
		NewName:      "member",
	})
	var mlFstrEdit WorkspaceEdit
	decodeResult(t, mlFstrRen.Result, &mlFstrEdit)
	if len(mlFstrEdit.Changes[mlFstrURI]) != 3 {
		t.Fatalf("expected 3 edits for user (param + 2 multiline f-string interpolations), got %+v", mlFstrEdit.Changes[mlFstrURI])
	}

	// 12. Outdented multiline string inside a function must not truncate parameter shadow range.
	outdentPath := filepath.Join(tmp, "ml_outdent.anm")
	outdentURI := PathToURI(outdentPath)
	outdentSrc := "def label() -> int:\n" +
		"    return 1\n\n" +
		"def use_param(label: int) -> str:\n" +
		"    return f\"\"\"\n" +
		"hi\n" +
		"\"\"\" + f\"{label}\"\n"
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: outdentURI, LanguageID: "anima", Version: 1, Text: outdentSrc},
	})
	_ = tc.readDiagnostics()
	outdentRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: outdentURI},
		Position:     Position{Line: 0, Character: 5},
		NewName:      "title",
	})
	var outdentEdit WorkspaceEdit
	decodeResult(t, outdentRen.Result, &outdentEdit)
	if len(outdentEdit.Changes[outdentURI]) != 1 {
		t.Fatalf("expected 1 edit for top-level label (must NOT rewrite shadowed param after outdented multiline string), got %+v", outdentEdit.Changes[outdentURI])
	}

	// 13. Line continuation joining two `{` in a multiline f-string must be treated as escaped literal braces.
	contPath := filepath.Join(tmp, "ml_cont.anm")
	contURI := PathToURI(contPath)
	contSrc := "def fmt_lit(val: int) -> str:\n" +
		"    return f\"\"\"{\\\n" +
		"{val}}\"\"\"\n"
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: contURI, LanguageID: "anima", Version: 1, Text: contSrc},
	})
	_ = tc.readDiagnostics()
	contRen := tc.call("textDocument/rename", RenameParams{
		TextDocument: TextDocumentIdentifier{URI: contURI},
		Position:     Position{Line: 0, Character: 13},
		NewName:      "num",
	})
	var contEdit WorkspaceEdit
	decodeResult(t, contRen.Result, &contEdit)
	if len(contEdit.Changes[contURI]) != 1 {
		t.Fatalf("expected 1 edit for val (param only, NOT escaped literal {{val}} joined by line continuation), got %+v", contEdit.Changes[contURI])
	}
}

func TestLSPDocCommentsHoverAndSignatureHelp(t *testing.T) {
	tc, cleanup := newTestServer(t)
	defer cleanup()

	tmp := t.TempDir()
	_ = tc.call("initialize", map[string]any{"rootUri": PathToURI(tmp)})
	tc.notify("initialized", map[string]any{})

	modPath := filepath.Join(tmp, "mod_docs.anm")
	modSrc := `##! Math helper module.

## Add one to x.
def inc(x: int) -> int:
    return x + 1
`
	if err := os.WriteFile(modPath, []byte(modSrc), 0644); err != nil {
		t.Fatal(err)
	}

	mainPath := filepath.Join(tmp, "main_docs.anm")
	mainURI := PathToURI(mainPath)
	mainSrc := `##! Application entrypoint.
import "./mod_docs.anm" as mh

## User wallet.
entity Wallet:
    ## Remaining balance.
    balance: int[0..10000]

# Ordinary comment, ignored by docs.
def plain(n: int) -> int:
    return n

## Withdraw funds from wallet.
def take_funds(w: Wallet, amt: int) -> int:
    return w.balance

def main() -> int:
    w = Wallet(balance = 10)
    a = take_funds(w, 5)
    b = plain(mh.inc(a))
    return b
`
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: mainURI, LanguageID: "anima", Version: 1, Text: mainSrc},
	})
	_ = tc.readDiagnostics()

	// 1. Hover on `take_funds` call (line 18: "    a = take_funds(w, 5)") shows doc comment.
	hovFn := tc.call("textDocument/hover", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 18, Character: 10},
	})
	var fnHover Hover
	decodeResult(t, hovFn.Result, &fnHover)
	if !strings.Contains(fnHover.Contents.Value, "Withdraw funds from wallet.") {
		t.Fatalf("expected doc comment in function hover, got: %q", fnHover.Contents.Value)
	}

	// 2. Hover on `plain` call (line 19: "    b = plain(mh.inc(a))") must NOT include `# Ordinary comment`.
	hovPlain := tc.call("textDocument/hover", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 19, Character: 10},
	})
	var plainHover Hover
	decodeResult(t, hovPlain.Result, &plainHover)
	if strings.Contains(plainHover.Contents.Value, "Ordinary comment") {
		t.Fatalf("plain # comment must not appear in hover, got: %q", plainHover.Contents.Value)
	}

	// 3. Hover on imported module alias `mh` (line 19: "    b = plain(mh.inc(a))") shows `##!` module doc.
	hovMod := tc.call("textDocument/hover", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 19, Character: 15},
	})
	var modHover Hover
	decodeResult(t, hovMod.Result, &modHover)
	if !strings.Contains(modHover.Contents.Value, "Math helper module.") {
		t.Fatalf("expected ##! module doc in import hover, got: %q", modHover.Contents.Value)
	}

	// 4. SignatureHelp inside `take_funds(w, 5)` includes doc comment.
	sigResp := tc.call("textDocument/signatureHelp", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 18, Character: 20},
	})
	var sigHelp SignatureHelp
	decodeResult(t, sigResp.Result, &sigHelp)
	if len(sigHelp.Signatures) == 0 || !strings.Contains(sigHelp.Signatures[0].Documentation, "Withdraw funds from wallet.") {
		t.Fatalf("expected doc comment in signatureHelp, got: %+v", sigHelp)
	}

	// 5. Typed entity member completion (`w.`) includes field doc comment.
	// Line 14: "    return w.balance" -> character 13 is right after "w."
	compResp := tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 14, Character: 13},
	})
	var compList CompletionList
	decodeResult(t, compResp.Result, &compList)
	foundFieldDoc := false
	for _, it := range compList.Items {
		if it.Label == "balance" && strings.Contains(it.Documentation, "Remaining balance.") {
			foundFieldDoc = true
		}
	}
	if !foundFieldDoc {
		t.Fatalf("expected balance completion item with field doc, got: %+v", compList.Items)
	}
}

func TestLambdaReferencesInInterpolation(t *testing.T) {
	src := `def show(xs: list[int]) -> str:
    return f"{xs |> map(q => q + 1)}"
`
	if refs := findIdentRangesInSource("show.anm", src, "q", identSearchOpts{}); len(refs) != 2 {
		t.Fatalf("lambda references: %v", refs)
	}
	if refs := findIdentRangesInSource("show.anm", src, "q", identSearchOpts{outerBinding: true}); len(refs) != 0 {
		t.Fatalf("outer rename included lambda references: %v", refs)
	}
}

func TestQuantifierDomainIsNotLambdaParameter(t *testing.T) {
	src := `entity Perm:
    code: str
model RBAC:
    scope Perm = 4
    fact EveryPermAssigned: forall p: Perm => p in Perm
`
	snap := analyzeDocument(PathToURI(filepath.Join(t.TempDir(), "model.anm")), src, nil)
	got := nonAliasRanges(snap, "Perm", identSearchOpts{shadowedRanges: shadowedLineSpansForTopLevel(snap, "Perm")})
	if len(got) != 4 {
		t.Fatalf("missing entity references: %+v", got)
	}
}

func TestGroupedModuleQualifier(t *testing.T) {
	src := `import "./values.anm"
def answer() -> int:
    return ((values)).value()
def other() -> int:
    return call(values).value() + obj.values.value()
`
	for name, opts := range map[string]identSearchOpts{
		"values": {aliasOnly: true, skipMemberAccess: true},
		"value":  {requireAlias: "values"},
	} {
		got := findIdentRangesInSource("use.anm", src, name, opts)
		if len(got) == 0 || got[len(got)-1].Start.Line != 2 || len(got) != map[string]int{"values": 2, "value": 1}[name] {
			t.Fatalf("%s: unexpected references %+v", name, got)
		}
	}
}

func TestPackageImportNavigation(t *testing.T) {
	tc, cleanup := newTestServer(t)
	defer cleanup()
	root := t.TempDir()
	write := func(name, src string) string {
		p := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(p), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
		return PathToURI(p)
	}
	write("anima.toml", "[package]\nname = \"myproj\"\n")
	lib := write("src/main.anm", "## Return the answer.\ndef answer() -> int:\n    return 42\n")
	src := "import myproj.main as app\n\ndef test_answer():\n    assert(app.answer() == 42)\n"
	caller := write("tests/main_test.anm", src)
	closed := write("tests/other_test.anm", "import app.answer as other\n"+src+"\ndef shadow(app: int) -> int:\n    return app.answer()\n")
	shadow := write("tests/lambda.anm", `import myproj.main as app
entity Item:
    answer: int
def read(items: list[Item]) -> int:
    xs = items |> map(app => (app).answer)
    ys = items |> map((app) => app.answer)
    return len(xs) + len(ys) + len(items |> map(app => app.answer)) + (app).answer()
`)
	tc.call("initialize", map[string]any{"rootUri": PathToURI(root)})
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{TextDocument: TextDocumentItem{URI: caller, Version: 1, Text: src}})
	tc.readDiagnostics()
	p := TextDocumentPositionParams{TextDocument: TextDocumentIdentifier{URI: caller}, Position: Position{Line: 3, Character: 15}}
	aliasPos := Position{Line: 3, Character: 12}
	for include, want := range map[bool]int{true: 2, false: 1} {
		var locations []Location
		decodeResult(t, tc.call("textDocument/references", ReferenceParams{TextDocument: p.TextDocument, Position: aliasPos, Context: ReferenceContext{IncludeDeclaration: include}}).Result, &locations)
		if len(locations) != want {
			t.Fatalf("alias references: %+v", locations)
		}
	}
	var highlights []DocumentHighlight
	decodeResult(t, tc.call("textDocument/documentHighlight", TextDocumentPositionParams{TextDocument: p.TextDocument, Position: aliasPos}).Result, &highlights)
	if len(highlights) != 2 || highlights[0].Range.Start.Line != 0 {
		t.Fatalf("alias highlights: %+v", highlights)
	}
	var def Location
	decodeResult(t, tc.call("textDocument/definition", p).Result, &def)
	if def.URI != lib || def.Range.Start.Line != 1 {
		t.Fatalf("bad definition: %+v", def)
	}
	var items CompletionList
	decodeResult(t, tc.call("textDocument/completion", p).Result, &items)
	if len(items.Items) != 1 || items.Items[0].Label != "answer" || !strings.Contains(items.Items[0].Documentation, "Return the answer.") {
		t.Fatalf("bad completion: %+v", items)
	}
	var hover Hover
	decodeResult(t, tc.call("textDocument/hover", p).Result, &hover)
	if !strings.Contains(hover.Contents.Value, "Return the answer.") {
		t.Fatalf("bad hover: %+v", hover)
	}
	var refs []Location
	decodeResult(t, tc.call("textDocument/references", ReferenceParams{TextDocument: p.TextDocument, Position: p.Position, Context: ReferenceContext{IncludeDeclaration: true}}).Result, &refs)
	if len(refs) != 4 {
		t.Fatalf("bad references: %+v", refs)
	}
	var edit WorkspaceEdit
	decodeResult(t, tc.call("textDocument/rename", RenameParams{TextDocument: p.TextDocument, Position: p.Position, NewName: "result_value"}).Result, &edit)
	for _, uri := range []string{lib, caller, closed, shadow} {
		if len(edit.Changes[uri]) != 1 {
			t.Fatalf("bad edits: %+v", edit)
		}
	}
	if edit.Changes[shadow][0].Range.Start.Line != 6 {
		t.Fatalf("renamed a lambda parameter's field: %+v", edit)
	}
	shadowSrc, err := os.ReadFile(URIToPath(shadow))
	if err != nil {
		t.Fatal(err)
	}
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{TextDocument: TextDocumentItem{URI: shadow, Version: 1, Text: string(shadowSrc)}})
	tc.readDiagnostics()
	change := func(version int, text string) {
		tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
			TextDocument:   VersionedTextDocumentIdentifier{URI: shadow, Version: version},
			ContentChanges: []TextDocumentContentChangeEvent{{Text: text}},
		})
		tc.readDiagnostics()
	}
	change(2, strings.Replace(string(shadowSrc), "    xs =", "    pending =\n    xs =", 1))
	var prepared *PrepareRenameResult
	decodeResult(t, tc.call("textDocument/prepareRename", p).Result, &prepared)
	if prepared != nil {
		t.Fatalf("offered rename with stale caller scopes: %+v", prepared)
	}
	var unsafeEdit *WorkspaceEdit
	decodeResult(t, tc.call("textDocument/rename", RenameParams{TextDocument: p.TextDocument, Position: p.Position, NewName: "result_value"}).Result, &unsafeEdit)
	if unsafeEdit != nil {
		t.Fatalf("rename used stale scopes after a parse error: %+v", unsafeEdit)
	}
	change(3, string(shadowSrc))
	decodeResult(t, tc.call("textDocument/prepareRename", p).Result, &prepared)
	if prepared == nil || prepared.Placeholder != "answer" {
		t.Fatalf("rename still blocked after caller was repaired: %+v", prepared)
	}

	write("src/values.anm", "def value() -> int:\n    return 42\n")
	collision := "import myproj.values as answer\n\ndef answer() -> int:\n    return answer.value()\n"
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{TextDocument: TextDocumentItem{URI: lib, Version: 1, Text: collision}})
	tc.readDiagnostics()
	var renamed WorkspaceEdit
	decodeResult(t, tc.call("textDocument/rename", RenameParams{TextDocument: TextDocumentIdentifier{URI: lib}, Position: Position{Line: 2, Character: 5}, NewName: "get_answer"}).Result, &renamed)
	if len(renamed.Changes[lib]) != 1 || renamed.Changes[lib][0].Range.Start.Line != 2 || len(renamed.Changes[caller]) != 1 || len(renamed.Changes[closed]) != 1 {
		t.Fatalf("function rename should leave the import alias untouched: %+v", renamed)
	}
	var aliases []Location
	decodeResult(t, tc.call("textDocument/references", ReferenceParams{TextDocument: TextDocumentIdentifier{URI: lib}, Position: Position{Line: 3, Character: 12}, Context: ReferenceContext{IncludeDeclaration: true}}).Result, &aliases)
	if len(aliases) != 2 || aliases[0].Range.Start.Line != 0 || aliases[1].Range.Start.Line != 3 {
		t.Fatalf("alias references included function: %+v", aliases)
	}
	for i, imp := range []string{`import "./values.anm"`, `import myproj.values`} {
		text := imp + "\n\ndef values() -> int:\n    return values.value()\n"
		uri := write("src/implicit"+string(rune('a'+i))+".anm", text)
		tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{TextDocument: TextDocumentItem{URI: uri, Version: 1, Text: text}})
		tc.readDiagnostics()
		p := TextDocumentPositionParams{TextDocument: TextDocumentIdentifier{URI: uri}, Position: Position{Line: 0, Character: strings.Index(imp, "values")}}
		var refs []Location
		decodeResult(t, tc.call("textDocument/references", ReferenceParams{TextDocument: p.TextDocument, Position: p.Position, Context: ReferenceContext{IncludeDeclaration: true}}).Result, &refs)
		if len(refs) != 2 || refs[0].Range.Start != p.Position || refs[1].Range.Start.Line != 3 {
			t.Fatalf("implicit alias %q: %+v", imp, refs)
		}
		var highlights []DocumentHighlight
		decodeResult(t, tc.call("textDocument/documentHighlight", p).Result, &highlights)
		if len(highlights) != 2 || highlights[1].Range.Start.Line != 3 {
			t.Fatalf("highlights %q: %+v", imp, highlights)
		}
	}
}
