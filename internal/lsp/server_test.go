package lsp

import (
	"bufio"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type testClient struct {
	t      *testing.T
	w      io.Writer
	r      *bufio.Reader
	nextID int
}

func newTestServer(t *testing.T) (*testClient, func()) {
	t.Helper()
	inR, inW := io.Pipe()
	outR, outW := io.Pipe()

	srv := NewServer()
	done := make(chan error, 1)
	go func() {
		done <- srv.Serve(inR, outW)
	}()

	tc := &testClient{t: t, w: inW, r: bufio.NewReader(outR)}
	cleanup := func() {
		_ = inW.Close()
		<-done
		_ = outR.Close()
		_ = outW.Close()
	}
	return tc, cleanup
}

func (c *testClient) notify(method string, params any) {
	c.t.Helper()
	rawParams, err := json.Marshal(params)
	if err != nil {
		c.t.Fatal(err)
	}
	if err := writeMessage(c.w, rpcMessage{
		JSONRPC: "2.0",
		Method:  method,
		Params:  rawParams,
	}); err != nil {
		c.t.Fatal(err)
	}
}

func (c *testClient) call(method string, params any) rpcMessage {
	c.t.Helper()
	c.nextID++
	idRaw, _ := json.Marshal(c.nextID)
	rawParams, _ := json.Marshal(params)
	if err := writeMessage(c.w, rpcMessage{
		JSONRPC: "2.0",
		ID:      idRaw,
		Method:  method,
		Params:  rawParams,
	}); err != nil {
		c.t.Fatal(err)
	}
	for {
		raw, err := readMessage(c.r)
		if err != nil {
			c.t.Fatalf("readMessage(%s): %v", method, err)
		}
		var msg rpcMessage
		if err := json.Unmarshal(raw, &msg); err != nil {
			c.t.Fatal(err)
		}
		if len(msg.ID) > 0 {
			return msg
		}
	}
}

func (c *testClient) readDiagnostics() PublishDiagnosticsParams {
	c.t.Helper()
	raw, err := readMessage(c.r)
	if err != nil {
		c.t.Fatalf("readDiagnostics: %v", err)
	}
	var msg rpcMessage
	if err := json.Unmarshal(raw, &msg); err != nil {
		c.t.Fatal(err)
	}
	if msg.Method != "textDocument/publishDiagnostics" {
		c.t.Fatalf("expected publishDiagnostics, got %q", msg.Method)
	}
	var p PublishDiagnosticsParams
	if err := json.Unmarshal(msg.Params, &p); err != nil {
		c.t.Fatal(err)
	}
	return p
}

func TestLSPDiagnosticsHoverDefinitionSymbolsCompletion(t *testing.T) {
	dir := t.TempDir()
	utilPath := filepath.Join(dir, "util.anm")
	utilSrc := `def add_one(x: int[0..100]) -> int[1..101]:
    ensures: result == x + 1
    return x + 1
`
	if err := os.WriteFile(utilPath, []byte(utilSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	mainPath := filepath.Join(dir, "main.anm")
	mainURI := PathToURI(mainPath)
	goodSrc := `import "./util.anm" as u

entity Point:
    x: int[0..10]
    y: int[0..10]

def compute(a: int[0..10]) -> int[1..101]:
    requires: a >= 0
    ensures: result >= 1
    return u.add_one(a)

def main() -> int:
    return compute(5)
`

	tc, cleanup := newTestServer(t)
	defer cleanup()

	// 1. Initialize
	initResp := tc.call("initialize", InitializeParams{RootURI: PathToURI(dir)})
	if initResp.Error != nil {
		t.Fatalf("initialize error: %+v", initResp.Error)
	}
	tc.notify("initialized", map[string]any{})

	// 2. Open valid document -> 0 diagnostics
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: mainURI, LanguageID: "anima", Version: 1, Text: goodSrc},
	})
	diags := tc.readDiagnostics()
	if len(diags.Diagnostics) != 0 {
		t.Fatalf("expected 0 diagnostics for valid program, got: %+v", diags.Diagnostics)
	}

	// 3. Hover on `compute` call (line 12: "    return compute(5)")
	hoverResp := tc.call("textDocument/hover", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 12, Character: 12},
	})
	hoverJSON, _ := json.Marshal(hoverResp.Result)
	if !strings.Contains(string(hoverJSON), "def compute(a: int[0..10])") || !strings.Contains(string(hoverJSON), "requires") {
		t.Fatalf("unexpected hover on compute: %s", string(hoverJSON))
	}

	// 4. Cross-file go-to-definition on `u.add_one` (line 9: "    return u.add_one(a)")
	defResp := tc.call("textDocument/definition", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 9, Character: 15},
	})
	defJSON, _ := json.Marshal(defResp.Result)
	if !strings.Contains(string(defJSON), "util.anm") {
		t.Fatalf("expected cross-file definition in util.anm, got: %s", string(defJSON))
	}

	// 5. Document symbols
	symResp := tc.call("textDocument/documentSymbol", DocumentSymbolParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
	})
	symJSON, _ := json.Marshal(symResp.Result)
	for _, want := range []string{"Point", "compute", "main"} {
		if !strings.Contains(string(symJSON), want) {
			t.Fatalf("missing symbol %q in %s", want, string(symJSON))
		}
	}

	// 6. Dot completion on `u.` (line 9 after "u.")
	compResp := tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 9, Character: 13},
	})
	compJSON, _ := json.Marshal(compResp.Result)
	if !strings.Contains(string(compJSON), "add_one") {
		t.Fatalf("expected add_one in dot completion, got: %s", string(compJSON))
	}

	// 7. SPARK violation on didChange -> anima-spark diagnostic with counterexample
	badSpark := `def bad(x: int[0..10]) -> int[0..10]:
    ensures: result > 5
    return x
`
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument:   VersionedTextDocumentIdentifier{URI: mainURI, Version: 2},
		ContentChanges: []TextDocumentContentChangeEvent{{Text: badSpark}},
	})
	diags = tc.readDiagnostics()
	if len(diags.Diagnostics) == 0 || diags.Diagnostics[0].Source != "anima-spark" {
		t.Fatalf("expected anima-spark diagnostic, got: %+v", diags.Diagnostics)
	}
	if !strings.Contains(diags.Diagnostics[0].Message, "counterexample") {
		t.Fatalf("expected counterexample in SPARK diagnostic: %s", diags.Diagnostics[0].Message)
	}

	// 8. Alloy/Rel assertion failure -> anima-rel diagnostic with counterexample
	badRel := `entity Node:
    rel next -> 0..1 Node

model Broken:
    scope Node = 2
    assert self_loop: forall n: Node => n in n.next
`
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument:   VersionedTextDocumentIdentifier{URI: mainURI, Version: 3},
		ContentChanges: []TextDocumentContentChangeEvent{{Text: badRel}},
	})
	diags = tc.readDiagnostics()
	if len(diags.Diagnostics) == 0 || diags.Diagnostics[0].Source != "anima-rel" {
		t.Fatalf("expected anima-rel diagnostic, got: %+v", diags.Diagnostics)
	}

	// 8b. LTS deadlock failure -> anima-lts diagnostic
	badLTS := `machine Dead:
    state S0:
        on go -> S1
    state S1:
        invariant: True

system DeadSys:
    compose:
        d: Dead
    check:
        deadlock_free
`
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument:   VersionedTextDocumentIdentifier{URI: mainURI, Version: 4},
		ContentChanges: []TextDocumentContentChangeEvent{{Text: badLTS}},
	})
	diags = tc.readDiagnostics()
	if len(diags.Diagnostics) == 0 || diags.Diagnostics[0].Source != "anima-lts" {
		t.Fatalf("expected anima-lts diagnostic, got: %+v", diags.Diagnostics)
	}

	// 9. Shutdown + exit
	shutResp := tc.call("shutdown", nil)
	if shutResp.Error != nil {
		t.Fatalf("shutdown error: %+v", shutResp.Error)
	}
	tc.notify("exit", nil)
}

func TestLSPReviewEdgeCases(t *testing.T) {
	dir := t.TempDir()
	utilPath := filepath.Join(dir, "util.anm")
	utilURI := PathToURI(utilPath)
	utilSrc := `def add_one(x: int[0..100]) -> int[1..101]:
    return x + 1
`
	if err := os.WriteFile(utilPath, []byte(utilSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	mainPath := filepath.Join(dir, "main.anm")
	mainURI := PathToURI(mainPath)
	mainSrc := `import "./util.anm" as u

entity A:
    val: int[0..10]

entity B:
    val: str

model A:
    scope A = 2

def main() -> int:
    x = u.add_one(1) + 1
    return x
`

	tc, cleanup := newTestServer(t)
	defer cleanup()

	tc.call("initialize", InitializeParams{RootURI: PathToURI(dir)})
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: mainURI, LanguageID: "anima", Version: 1, Text: mainSrc},
	})
	_ = tc.readDiagnostics()

	// BUG_0007: Both `entity A` and `model A` appear in documentSymbol outline.
	symResp := tc.call("textDocument/documentSymbol", DocumentSymbolParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
	})
	symJSON, _ := json.Marshal(symResp.Result)
	if strings.Count(string(symJSON), `"name":"A"`) < 2 {
		t.Fatalf("expected both entity A and model A in outline, got: %s", string(symJSON))
	}

	// BUG_0004: Later position on line with earlier `u.add_one(1) + ` offers local symbols, not `u.` members.
	compLater := tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 12, Character: 23},
	})
	compLaterJSON, _ := json.Marshal(compLater.Result)
	if !strings.Contains(string(compLaterJSON), `"label":"main"`) {
		t.Fatalf("expected local completion at later position on line, got: %s", string(compLaterJSON))
	}

	// BUG_0001: Typing incomplete `u.` preserves imports and still suggests `add_one`.
	incompleteSrc := strings.Replace(mainSrc, "x = u.add_one(1) + 1", "x = u.", 1)
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument:   VersionedTextDocumentIdentifier{URI: mainURI, Version: 2},
		ContentChanges: []TextDocumentContentChangeEvent{{Text: incompleteSrc}},
	})
	_ = tc.readDiagnostics()
	compDot := tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 12, Character: 10},
	})
	compDotJSON, _ := json.Marshal(compDot.Result)
	if !strings.Contains(string(compDotJSON), `"label":"add_one"`) {
		t.Fatalf("expected add_one completion after incomplete u., got: %s", string(compDotJSON))
	}

	// BUG_0005: `import std.` completes module suffix `bytes` (not `std.bytes`).
	stdIncomplete := "import std.\n"
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument:   VersionedTextDocumentIdentifier{URI: mainURI, Version: 3},
		ContentChanges: []TextDocumentContentChangeEvent{{Text: stdIncomplete}},
	})
	_ = tc.readDiagnostics()
	compStd := tc.call("textDocument/completion", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 0, Character: 11},
	})
	compStdJSON, _ := json.Marshal(compStd.Result)
	if !strings.Contains(string(compStdJSON), `"label":"bytes"`) || strings.Contains(string(compStdJSON), `"label":"std.bytes"`) {
		t.Fatalf("expected suffix 'bytes' after import std., got: %s", string(compStdJSON))
	}

	// BUG_0003: Unsaved edit in open util.anm updates cross-file definition line.
	tc.notify("textDocument/didChange", DidChangeTextDocumentParams{
		TextDocument:   VersionedTextDocumentIdentifier{URI: mainURI, Version: 4},
		ContentChanges: []TextDocumentContentChangeEvent{{Text: mainSrc}},
	})
	_ = tc.readDiagnostics()
	movedUtil := "\n\n\ndef add_one(x: int[0..100]) -> int[1..101]:\n    return x + 1\n"
	tc.notify("textDocument/didOpen", DidOpenTextDocumentParams{
		TextDocument: TextDocumentItem{URI: utilURI, LanguageID: "anima", Version: 1, Text: movedUtil},
	})
	_ = tc.readDiagnostics()
	defResp := tc.call("textDocument/definition", TextDocumentPositionParams{
		TextDocument: TextDocumentIdentifier{URI: mainURI},
		Position:     Position{Line: 12, Character: 12},
	})
	defJSON, _ := json.Marshal(defResp.Result)
	if !strings.Contains(string(defJSON), `"line":3`) {
		t.Fatalf("expected definition at unsaved line 3, got: %s", string(defJSON))
	}

	// BUG_0002: Saving a breaking edit to util.anm rechecks open importer main.anm.
	brokenUtil := "def renamed(x: int[0..100]) -> int[1..101]:\n    return x + 1\n"
	if err := os.WriteFile(utilPath, []byte(brokenUtil), 0o644); err != nil {
		t.Fatal(err)
	}
	tc.notify("textDocument/didSave", DidSaveTextDocumentParams{
		TextDocument: TextDocumentIdentifier{URI: utilURI},
		Text:         &brokenUtil,
	})
	// First publishDiagnostics is for util.anm, second is rechecked main.anm!
	d1 := tc.readDiagnostics()
	d2 := tc.readDiagnostics()
	var mainDiags PublishDiagnosticsParams
	if d1.URI == mainURI {
		mainDiags = d1
	} else {
		mainDiags = d2
	}
	if mainDiags.URI != mainURI || len(mainDiags.Diagnostics) == 0 {
		t.Fatalf("expected rechecked main.anm to report error after util.anm save, got d1=%+v d2=%+v", d1, d2)
	}
}

func TestURIConversion(t *testing.T) {
	if got := URIToPath("file:///C:/Users/nemo/test.anm"); got != "C:/Users/nemo/test.anm" && got != `C:\Users\nemo\test.anm` {
		t.Fatalf("unexpected Windows URI conversion: %q", got)
	}
	if got := URIToPath("file:///home/ubuntu/test.anm"); got != "/home/ubuntu/test.anm" && got != `\home\ubuntu\test.anm` {
		t.Fatalf("unexpected Unix URI conversion: %q", got)
	}
}
