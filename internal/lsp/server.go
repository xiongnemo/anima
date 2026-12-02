package lsp

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"strings"
	"sync"

	"github.com/xiongnemo/anima/internal/stdlib"
	"github.com/xiongnemo/anima/internal/version"
)

// Server implements a zero-dependency Language Server Protocol (LSP 3.17) server over stdio.
type Server struct {
	mu       sync.Mutex
	docs     map[string]*docSnapshot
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
		res := InitializeResult{
			Capabilities: ServerCapabilities{
				TextDocumentSync:       1, // Full sync
				HoverProvider:          true,
				DefinitionProvider:     true,
				DocumentSymbolProvider: true,
				CompletionProvider: &CompletionOptions{
					TriggerCharacters: []string{"."},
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
			} else if spec, ok := lookupStdlibDoc(imp.RawPath); ok {
				return &Hover{Contents: MarkupContent{
					Kind:  "markdown",
					Value: fmt.Sprintf("**`%s.%s`**\n\n%s\n\n*Verification:* %s", imp.RawPath, word, spec.Description, spec.VerificationGuarantee),
				}}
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

	// Direct symbol in current document
	if sym, ok := snap.Symbols[word]; ok {
		return &Hover{Contents: MarkupContent{Kind: "markdown", Value: sym.Doc}}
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
		return &Hover{Contents: MarkupContent{
			Kind:  "markdown",
			Value: fmt.Sprintf("**local module `%s`** (alias `%s`)", imp.RawPath, imp.Alias),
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

	// Detect immediate dot-completion right before cursor: `<alias>.` or `<alias>.<identPrefix>`
	if p.Position.Line >= 0 && p.Position.Line < len(snap.Lines) {
		line := snap.Lines[p.Position.Line]
		c := p.Position.Character
		if c > len(line) {
			c = len(line)
		}
		prefixText := line[:c]
		// Walk backward over any partial identifier being typed after the dot.
		identStart := len(prefixText)
		for identStart > 0 && isIdentChar(prefixText[identStart-1]) {
			identStart--
		}
		if identStart > 0 && prefixText[identStart-1] == '.' {
			dot := identStart - 1
			qStart := dot
			for qStart > 0 && isIdentChar(prefixText[qStart-1]) {
				qStart--
			}
			alias := prefixText[qStart:dot]
			if alias == "std" && strings.HasPrefix(strings.TrimSpace(prefixText), "import ") {
				items := make([]CompletionItem, 0, len(stdlib.Modules))
				for _, mod := range stdlib.Modules {
					suffix := strings.TrimPrefix(mod.Path, "std.")
					items = append(items, CompletionItem{
						Label:         suffix,
						Kind:          CompletionKindModule,
						Detail:        mod.Description,
						Documentation: mod.VerificationGuarantee,
					})
				}
				return CompletionList{Items: items}
			}
			if imp, ok := snap.Imports[alias]; ok {
				if imp.IsLocal && imp.TargetFS != "" {
					if modSnap := s.getImportedDoc(imp.TargetFS); modSnap != nil {
						items := make([]CompletionItem, 0, len(modSnap.SymbolOrder))
						for _, name := range modSnap.SymbolOrder {
							sym := modSnap.Symbols[name]
							items = append(items, CompletionItem{
								Label:         sym.Name,
								Kind:          sym.CompKind,
								Detail:        sym.Detail,
								Documentation: sym.Doc,
							})
						}
						return CompletionList{Items: items}
					}
				}
			}
		}
	}

	var items []CompletionItem
	for _, name := range snap.SymbolOrder {
		sym := snap.Symbols[name]
		items = append(items, CompletionItem{
			Label:         sym.Name,
			Kind:          sym.CompKind,
			Detail:        sym.Detail,
			Documentation: sym.Doc,
		})
	}
	for alias, imp := range snap.Imports {
		items = append(items, CompletionItem{
			Label:  alias,
			Kind:   CompletionKindModule,
			Detail: "import " + imp.RawPath,
		})
	}
	for _, mod := range stdlib.Modules {
		items = append(items, CompletionItem{
			Label:         mod.Path,
			Kind:          CompletionKindModule,
			Detail:        mod.Description,
			Documentation: mod.VerificationGuarantee,
		})
	}
	for _, kw := range animaKeywords {
		items = append(items, CompletionItem{
			Label:  kw,
			Kind:   CompletionKindKeyword,
			Detail: docOrDetail(kw),
		})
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
