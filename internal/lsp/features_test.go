package lsp

import (
	"encoding/json"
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
