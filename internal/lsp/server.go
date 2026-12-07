package lsp

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"strings"
	"sync"

	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/version"
)

// Server implements a zero-dependency Language Server Protocol (LSP 3.17) server over stdio.
type Server struct {
	mu       sync.Mutex
	docs     map[string]*docSnapshot
	rootURI  string
	out      io.Writer
	outMu    sync.Mutex
	shutdown bool
}

func NewServer() *Server {
	return &Server{
		docs: map[string]*docSnapshot{},
	}
}

// Serve runs the JSON-RPC loop reading from in and writing to out until EOF or exit.
func (s *Server) Serve(in io.Reader, out io.Writer) error {
	s.out = out
	reader := bufio.NewReader(in)
	for {
		raw, err := readMessage(reader)
		if err != nil {
			if err == io.EOF {
				return nil
			}
			return err
		}
		var req rpcMessage
		if err := json.Unmarshal(raw, &req); err != nil {
			s.sendError(nil, errCodeParseError, "invalid JSON-RPC payload")
			continue
		}
		if req.Method == "exit" {
			return nil
		}
		s.handleMessage(&req)
	}
}

func (s *Server) send(msg rpcMessage) {
	s.outMu.Lock()
	defer s.outMu.Unlock()
	if s.out != nil {
		_ = writeMessage(s.out, msg)
	}
}

func (s *Server) sendResult(id json.RawMessage, result any) {
	if len(id) == 0 {
		return
	}
	s.send(rpcMessage{
		JSONRPC: "2.0",
		ID:      id,
		Result:  result,
	})
}

func (s *Server) sendError(id json.RawMessage, code int, message string) {
	s.send(rpcMessage{
		JSONRPC: "2.0",
		ID:      id,
		Error:   &rpcError{Code: code, Message: message},
	})
}

func (s *Server) sendNotification(method string, params any) {
	raw, err := json.Marshal(params)
	if err != nil {
		return
	}
	s.send(rpcMessage{
		JSONRPC: "2.0",
		Method:  method,
		Params:  raw,
	})
}

func (s *Server) handleMessage(req *rpcMessage) {
	switch req.Method {
	case "initialize":
		var initParams InitializeParams
		_ = json.Unmarshal(req.Params, &initParams)
		if initParams.RootURI != "" {
			s.mu.Lock()
			s.rootURI = initParams.RootURI
			s.mu.Unlock()
		}
		res := InitializeResult{
			Capabilities: ServerCapabilities{
				TextDocumentSync:           1, // Full sync
				HoverProvider:              true,
				DefinitionProvider:         true,
				ReferencesProvider:         true,
				DocumentHighlightProvider:  true,
				DocumentSymbolProvider:     true,
				WorkspaceSymbolProvider:    true,
				DocumentFormattingProvider: true,
				CodeActionProvider:         true,
				RenameProvider:             &RenameOptions{PrepareProvider: true},
				InlayHintProvider:          true,
				FoldingRangeProvider:       true,
				CompletionProvider: &CompletionOptions{
					TriggerCharacters: []string{"."},
				},
				SignatureHelpProvider: &SignatureHelpOptions{
					TriggerCharacters: []string{"(", ","},
				},
			},
			ServerInfo: &ServerInfo{
				Name:    "anima-lsp",
				Version: version.Current().String(),
			},
		}
		s.sendResult(req.ID, res)

	case "initialized":
		// no-op notification

	case "shutdown":
		s.mu.Lock()
		s.shutdown = true
		s.mu.Unlock()
		s.sendResult(req.ID, nil)

	case "textDocument/didOpen":
		var p DidOpenTextDocumentParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			return
		}
		s.updateAndPublish(p.TextDocument.URI, p.TextDocument.Text)

	case "textDocument/didChange":
		var p DidChangeTextDocumentParams
		if err := json.Unmarshal(req.Params, &p); err != nil || len(p.ContentChanges) == 0 {
			return
		}
		text := p.ContentChanges[len(p.ContentChanges)-1].Text
		s.updateAndPublish(p.TextDocument.URI, text)

	case "textDocument/didSave":
		var p DidSaveTextDocumentParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			return
		}
		var text string
		if p.Text != nil {
			text = *p.Text
		} else if raw, err := os.ReadFile(URIToPath(p.TextDocument.URI)); err == nil {
			text = string(raw)
		} else {
			return
		}
		s.updateAndPublish(p.TextDocument.URI, text)
		s.recheckImporters(URIToPath(p.TextDocument.URI))

	case "textDocument/didClose":
		var p DidCloseTextDocumentParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			return
		}
		s.mu.Lock()
		delete(s.docs, p.TextDocument.URI)
		s.mu.Unlock()
		s.sendNotification("textDocument/publishDiagnostics", PublishDiagnosticsParams{
			URI:         p.TextDocument.URI,
			Diagnostics: []Diagnostic{},
		})

	case "textDocument/hover":
		var p TextDocumentPositionParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleHover(p))

	case "textDocument/definition":
		var p TextDocumentPositionParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleDefinition(p))

	case "textDocument/documentSymbol":
		var p DocumentSymbolParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleDocumentSymbol(p))

	case "textDocument/completion":
		var p TextDocumentPositionParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleCompletion(p))

	case "textDocument/signatureHelp":
		var p TextDocumentPositionParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleSignatureHelp(p))

	case "textDocument/formatting":
		var p DocumentFormattingParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleFormatting(p))

	case "textDocument/codeAction":
		var p CodeActionParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleCodeAction(p))

	case "textDocument/references":
		var p ReferenceParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleReferences(p))

	case "textDocument/documentHighlight":
		var p TextDocumentPositionParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleDocumentHighlight(p))

	case "textDocument/prepareRename":
		var p TextDocumentPositionParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handlePrepareRename(p))

	case "textDocument/rename":
		var p RenameParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleRename(p))

	case "textDocument/inlayHint":
		var p InlayHintParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleInlayHint(p))

	case "textDocument/foldingRange":
		var p FoldingRangeParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleFoldingRange(p))

	case "workspace/symbol":
		var p WorkspaceSymbolParams
		if err := json.Unmarshal(req.Params, &p); err != nil {
			s.sendError(req.ID, errCodeInvalidParams, err.Error())
			return
		}
		s.sendResult(req.ID, s.handleWorkspaceSymbol(p))

	default:
		if len(req.ID) > 0 {
			s.sendError(req.ID, errCodeMethodNotFound, fmt.Sprintf("method not supported: %s", req.Method))
		}
	}
}

func (s *Server) updateAndPublish(uri, text string) {
	s.mu.Lock()
	prev := s.docs[uri]
	s.mu.Unlock()

	snap := analyzeDocument(uri, text, prev)
	s.mu.Lock()
	s.docs[uri] = snap
	s.mu.Unlock()

	diags := snap.Diagnostics
	if diags == nil {
		diags = []Diagnostic{}
	}
	s.sendNotification("textDocument/publishDiagnostics", PublishDiagnosticsParams{
		URI:         uri,
		Diagnostics: diags,
	})
}

// recheckImporters re-verifies any open document that imports savedPath.
func (s *Server) recheckImporters(savedPath string) {
	type target struct {
		uri  string
		text string
	}
	var toRecheck []target
	s.mu.Lock()
	for uri, doc := range s.docs {
		if sameFile(doc.Path, savedPath) {
			continue
		}
		for _, imp := range doc.Imports {
			if imp.IsLocal && imp.TargetFS != "" && sameFile(imp.TargetFS, savedPath) {
				toRecheck = append(toRecheck, target{uri: uri, text: doc.Text})
				break
			}
		}
	}
	s.mu.Unlock()
	for _, t := range toRecheck {
		s.updateAndPublish(t.uri, t.text)
	}
}

// getImportedDoc prefers an open in-memory document snapshot over reading from disk.
func (s *Server) getImportedDoc(targetFS string) *docSnapshot {
	s.mu.Lock()
	for _, doc := range s.docs {
		if sameFile(doc.Path, targetFS) {
			s.mu.Unlock()
			return doc
		}
	}
	s.mu.Unlock()
	return loadImportedSymbols(targetFS)
}

func (s *Server) getDoc(uri string) *docSnapshot {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.docs[uri]
}

// wordAt extracts the identifier (and optional dotted qualifier prefix like "lex.Token") at pos.
func wordAt(lines []string, pos Position) (qual string, word string) {
	if pos.Line < 0 || pos.Line >= len(lines) {
		return "", ""
	}
	line := lines[pos.Line]
	if pos.Character < 0 {
		return "", ""
	}
	c := pos.Character
	if c > len(line) {
		c = len(line)
	}
	if c == len(line) && c > 0 && isIdentChar(line[c-1]) {
		c--
	}
	if c >= len(line) || !isIdentChar(line[c]) {
		return "", ""
	}
	start := c
	for start > 0 && isIdentChar(line[start-1]) {
		start--
	}
	end := c + 1
	for end < len(line) && isIdentChar(line[end]) {
		end++
	}
	word = line[start:end]
	if start >= 2 && line[start-1] == '.' {
		qEnd := start - 1
		qStart := qEnd
		for qStart > 0 && isIdentChar(line[qStart-1]) {
			qStart--
		}
		qual = line[qStart:qEnd]
	}
	return qual, word
}

func isIdentChar(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

func (s *Server) handleHover(p TextDocumentPositionParams) *Hover {
	snap := s.getDoc(p.TextDocument.URI)
	if snap == nil {
		return nil
	}
	qual, word := wordAt(snap.Lines, p.Position)
	if word == "" {
		return nil
	}

	// Qualified reference: alias.symbol
	if qual != "" {
		if imp, ok := snap.Imports[qual]; ok {
			if imp.IsLocal && imp.TargetFS != "" {
				if modSnap := s.getImportedDoc(imp.TargetFS); modSnap != nil {
					if sym, ok := modSnap.Symbols[word]; ok {
						return &Hover{Contents: MarkupContent{Kind: "markdown", Value: sym.Doc}}
					}
				}
			} else {
				for _, ms := range sema.StdlibMemberSigs(imp.RawPath) {
					if ms.Name == word {
						val := fmt.Sprintf("```anima\n%s.%s\n```", imp.RawPath, ms.Label)
						if spec, ok := lookupStdlibDoc(imp.RawPath); ok {
							val += fmt.Sprintf("\n\n%s\n\n*Verification:* %s", spec.Description, spec.VerificationGuarantee)
						}
						return &Hover{Contents: MarkupContent{Kind: "markdown", Value: val}}
					}
				}
				if spec, ok := lookupStdlibDoc(imp.RawPath); ok {
					return &Hover{Contents: MarkupContent{
						Kind:  "markdown",
						Value: fmt.Sprintf("**`%s.%s`**\n\n%s\n\n*Verification:* %s", imp.RawPath, word, spec.Description, spec.VerificationGuarantee),
					}}
				}
			}
		}
		// Hover on handle/builtin method (`stream.send_text`, `xs.append`, etc.).
		if sc := findScopeAtLine(snap, p.Position.Line+1); sc != nil {
			if b, ok := sc.Bindings[qual]; ok && b.Type != nil {
				if sig := methodSignatureForType(b.Type, word); sig != nil {
					return &Hover{Contents: MarkupContent{
						Kind:  "markdown",
						Value: fmt.Sprintf("```anima\n%s\n```", sig.Label),
					}}
				}
			}
		}
		// Check entity field member hover across entities deterministically
		var fieldMatches []string
		for _, name := range snap.SymbolOrder {
			sym := snap.Symbols[name]
			if sym.MemberDocs != nil {
				if m, ok := sym.MemberDocs[word]; ok {
					fieldMatches = append(fieldMatches, m.Doc)
				}
			}
		}
		if len(fieldMatches) == 1 {
			return &Hover{Contents: MarkupContent{Kind: "markdown", Value: fieldMatches[0]}}
		}
		if len(fieldMatches) > 1 {
			return &Hover{Contents: MarkupContent{
				Kind:  "markdown",
				Value: "**Ambiguous field (multiple entities):**\n\n" + strings.Join(fieldMatches, "\n\n"),
			}}
		}
	}

	// In-scope local variable or parameter hover
	if sc := findScopeAtLine(snap, p.Position.Line+1); sc != nil {
		if b, ok := sc.Bindings[word]; ok {
			kind := "local"
			if b.IsParam {
				kind = "parameter"
			}
			tyStr := b.TypeStr
			if tyStr == "" {
				tyStr = "inferred"
			}
			return &Hover{Contents: MarkupContent{
				Kind:  "markdown",
				Value: fmt.Sprintf("```anima\n(%s) %s: %s\n```", kind, b.Name, tyStr),
			}}
		}
	}

	// Direct symbol in current document
	if sym, ok := snap.Symbols[word]; ok {
		return &Hover{Contents: MarkupContent{Kind: "markdown", Value: sym.Doc}}
	}

	// Built-in function hover
	if b, ok := builtinByName[word]; ok {
		return &Hover{Contents: MarkupContent{
			Kind:  "markdown",
			Value: fmt.Sprintf("```anima\nbuiltin %s(%s) -> %s\n```\n\n%s", b.Name, strings.Join(b.Params, ", "), b.Ret, b.Doc),
		}}
	}

	// Import alias hover
	if imp, ok := snap.Imports[word]; ok {
		if !imp.IsLocal {
			if spec, ok := lookupStdlibDoc(imp.RawPath); ok {
				return &Hover{Contents: MarkupContent{
					Kind:  "markdown",
					Value: fmt.Sprintf("**module `%s`** (alias `%s`)\n\n%s\n\n*Verification:* %s", imp.RawPath, imp.Alias, spec.Description, spec.VerificationGuarantee),
				}}
			}
		}
		val := fmt.Sprintf("**local module `%s`** (alias `%s`)", imp.RawPath, imp.Alias)
		if imp.TargetFS != "" {
			if modSnap := s.getImportedDoc(imp.TargetFS); modSnap != nil && modSnap.ModuleDoc != "" {
				val += "\n\n" + modSnap.ModuleDoc
			}
		}
		return &Hover{Contents: MarkupContent{
			Kind:  "markdown",
			Value: val,
		}}
	}

	// Built-in keyword / verification construct hover
	if doc, ok := keywordDocs[word]; ok {
		return &Hover{Contents: MarkupContent{Kind: "markdown", Value: doc}}
	}

	return nil
}

func (s *Server) handleDefinition(p TextDocumentPositionParams) *Location {
	snap := s.getDoc(p.TextDocument.URI)
	if snap == nil {
		return nil
	}
	qual, word := wordAt(snap.Lines, p.Position)
	if word == "" {
		return nil
	}

	// Qualified reference: alias.symbol -> jump into imported .anm file
	if qual != "" {
		if imp, ok := snap.Imports[qual]; ok && imp.IsLocal && imp.TargetFS != "" {
			if modSnap := s.getImportedDoc(imp.TargetFS); modSnap != nil {
				if sym, ok := modSnap.Symbols[word]; ok {
					return &Location{
						URI:   sym.URI,
						Range: spanToRange(sym.Span, modSnap.Lines),
					}
				}
			}
			return &Location{
				URI:   PathToURI(imp.TargetFS),
				Range: Range{Start: Position{Line: 0, Character: 0}, End: Position{Line: 0, Character: 1}},
			}
		}
		// Jump to entity field definition (`car.floor` -> `floor` in `entity Car`).
		if sc := findScopeAtLine(snap, p.Position.Line+1); sc != nil {
			if b, ok := sc.Bindings[qual]; ok {
				entName := b.TypeStr
				if et, ok := b.Type.(*sema.EntityType); ok {
					entName = et.Name
				}
				if sym, ok := snap.Symbols[entName]; ok && sym.MemberDocs != nil {
					if m, ok := sym.MemberDocs[word]; ok {
						return &Location{
							URI:   sym.URI,
							Range: spanToRange(m.Span, snap.Lines),
						}
					}
				}
			}
		}
	}

	// Jump to in-scope local variable or parameter declaration
	if sc := findScopeAtLine(snap, p.Position.Line+1); sc != nil {
		if b, ok := sc.Bindings[word]; ok && b.Span.Line > 0 {
			return &Location{
				URI:   snap.URI,
				Range: spanToRange(b.Span, snap.Lines),
			}
		}
	}

	// Direct symbol in current file
	if sym, ok := snap.Symbols[word]; ok {
		return &Location{
			URI:   sym.URI,
			Range: spanToRange(sym.Span, snap.Lines),
		}
	}

	// Clicking on local import alias jumps to the imported file
	if imp, ok := snap.Imports[word]; ok && imp.IsLocal && imp.TargetFS != "" {
		return &Location{
			URI:   PathToURI(imp.TargetFS),
			Range: Range{Start: Position{Line: 0, Character: 0}, End: Position{Line: 0, Character: 1}},
		}
	}

	return nil
}

func (s *Server) handleDocumentSymbol(p DocumentSymbolParams) []DocumentSymbol {
	snap := s.getDoc(p.TextDocument.URI)
	if snap == nil {
		return []DocumentSymbol{}
	}
	out := make([]DocumentSymbol, 0, len(snap.Outline))
	for _, sym := range snap.Outline {
		rng := spanToRange(sym.Span, snap.Lines)
		ds := DocumentSymbol{
			Name:           sym.Name,
			Detail:         sym.Detail,
			Kind:           sym.Kind,
			Range:          rng,
			SelectionRange: rng,
		}
		for _, ch := range sym.Children {
			cr := spanToRange(ch.Span, snap.Lines)
			ds.Children = append(ds.Children, DocumentSymbol{
				Name:           ch.Name,
				Detail:         ch.Detail,
				Kind:           ch.Kind,
				Range:          cr,
				SelectionRange: cr,
			})
		}
		out = append(out, ds)
	}
	return out
}

func (s *Server) handleCompletion(p TextDocumentPositionParams) CompletionList {
	snap := s.getDoc(p.TextDocument.URI)
	if snap == nil {
		return CompletionList{Items: []CompletionItem{}}
	}
	items := s.buildCompletions(snap, p.Position)
	if items == nil {
		items = []CompletionItem{}
	}
	return CompletionList{Items: items}
}

func docOrDetail(kw string) string {
	if d, ok := keywordDocs[kw]; ok {
		return d
	}
	return "keyword"
}

var animaKeywords = []string{
	"import", "as", "type", "entity", "rel", "invariant",
	"def", "requires", "ensures", "decreases", "return",
	"if", "elif", "else", "while", "for", "in", "match",
	"workflow", "verify", "start", "step", "fork", "join", "choice", "merge", "sync", "run_workflow",
	"machine", "monitor", "state", "on", "port", "extern",
	"system", "compose", "check", "deadlock_free", "satisfies", "property", "progress",
	"model", "scope", "fact", "assert", "run", "all", "some", "no", "one",
	"protocol", "role", "network", "action", "send", "recv", "reachable",
	"True", "False", "Ok", "Err", "Some", "None",
}

var keywordDocs = map[string]string{
	"requires":  "**SPARK Precondition**: verified at every call site by AnimaSMT.",
	"ensures":   "**SPARK Postcondition**: proved on every return path (may reference `result`).",
	"decreases": "**SPARK Termination Measure**: proved non-negative and strictly decreasing on every loop iteration or recursive call.",
	"invariant": "**Invariant**: enforced on entity construction/update, loop iterations, or protocol global states.",
	"workflow":  "**Petri / WF-Net Workflow**: verified for boundedness, 1-safety, soundness, and L4-liveness.",
	"machine":   "**FSP/LTS State Machine**: composed in `system` blocks for deadlock, safety, and progress verification.",
	"monitor":   "**Passive LTS Monitor**: synchronizes with machines/workflows via `sync Monitor.action`.",
	"model":     "**Bounded Relational Model (Alloy/Kodkod-style)**: checks `fact`, `assert`, and `run` over finite entity scopes.",
	"protocol":  "**Distributed Protocol Model**: explicit-state bounded model checking under async/drop/duplicate/reorder/crash/partition faults.",
}
