package docgen

import (
	"fmt"
	"path/filepath"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/loader"
)

// DocIndex holds extracted `##!` module documentation and line-indexed `##`
// declaration documentation for a single Anima source file.
type DocIndex struct {
	ModuleDoc string
	lines     []string
}

// Extract scans source lines for `##!` module doc comments and stores line
// information for on-demand `##` declaration doc lookup via DocForLine.
func Extract(src string) *DocIndex {
	norm := strings.ReplaceAll(src, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")
	lines := strings.Split(norm, "\n")

	var modParts []string
	// Collect contiguous/leading `##!` lines at the top of the file (skipping
	// blank lines and plain `#` comments before the first code line).
	for _, raw := range lines {
		trimmed := strings.TrimSpace(raw)
		if trimmed == "" {
			continue
		}
		if strings.HasPrefix(trimmed, "##!") {
			modParts = append(modParts, stripDocPrefix(trimmed, "##!"))
			continue
		}
		if strings.HasPrefix(trimmed, "##") && !strings.HasPrefix(trimmed, "###") {
			// A declaration doc comment (`##`) marks the start of item docs; stop module doc scan.
			break
		}
		if strings.HasPrefix(trimmed, "#") {
			// Plain comment or decorative banner (`###`) at top of file: keep scanning for `##!`.
			continue
		}
		// Reached first code line.
		break
	}

	return &DocIndex{
		ModuleDoc: strings.TrimRight(strings.Join(modParts, "\n"), "\n"),
		lines:     lines,
	}
}

// DocForLine returns the Markdown doc comment attached to a declaration on
// 1-based line `line1`, composed of contiguous `##` lines immediately above it
// at the same indentation level. Decorative `###` lines and `##!` module docs
// are excluded.
func (d *DocIndex) DocForLine(line1 int) string {
	if d == nil || line1 <= 1 || line1 > len(d.lines) {
		return ""
	}
	targetIndent := leadingIndentWidth(d.lines[line1-1])
	var rev []string
	for idx := line1 - 2; idx >= 0; idx-- {
		raw := d.lines[idx]
		trimmed := strings.TrimSpace(raw)
		if trimmed == "" {
			break
		}
		if !isOuterDocComment(trimmed) {
			break
		}
		if leadingIndentWidth(raw) != targetIndent {
			break
		}
		rev = append(rev, stripDocPrefix(trimmed, "##"))
	}
	if len(rev) == 0 {
		return ""
	}
	// Reverse to restore top-to-bottom order.
	for i, j := 0, len(rev)-1; i < j; i, j = i+1, j-1 {
		rev[i], rev[j] = rev[j], rev[i]
	}
	return strings.TrimRight(strings.Join(rev, "\n"), "\n")
}

func isOuterDocComment(trimmed string) bool {
	if !strings.HasPrefix(trimmed, "##") {
		return false
	}
	if strings.HasPrefix(trimmed, "###") || strings.HasPrefix(trimmed, "##!") {
		return false
	}
	return true
}

func stripDocPrefix(trimmed, prefix string) string {
	rest := strings.TrimPrefix(trimmed, prefix)
	if strings.HasPrefix(rest, " ") || strings.HasPrefix(rest, "\t") {
		rest = rest[1:]
	}
	return strings.TrimRight(rest, " \t")
}

func leadingIndentWidth(line string) int {
	w := 0
	for i := 0; i < len(line); i++ {
		if line[i] == ' ' {
			w++
		} else if line[i] == '\t' {
			w += 4
		} else {
			break
		}
	}
	return w
}

// MemberDoc describes a documented member (entity field, relation, variant,
// machine state, port extern, etc.).
type MemberDoc struct {
	Name      string `json:"name"`
	Kind      string `json:"kind"`
	Signature string `json:"signature"`
	Doc       string `json:"doc,omitempty"`
	Line      int    `json:"line"`
}

// ItemDoc describes a top-level Anima declaration for `anima doc`.
type ItemDoc struct {
	Name      string      `json:"name"`
	Kind      string      `json:"kind"`
	Signature string      `json:"signature"`
	Doc       string      `json:"doc,omitempty"`
	Contracts []string    `json:"contracts,omitempty"`
	Members   []MemberDoc `json:"members,omitempty"`
	Line      int         `json:"line"`
}

// ModuleDoc is the structured documentation model for a single `.anm` file.
type ModuleDoc struct {
	File      string    `json:"file"`
	Name      string    `json:"name"`
	ModuleDoc string    `json:"module_doc,omitempty"`
	Items     []ItemDoc `json:"items"`
}

// BuildModuleDoc parses `src` and builds structured documentation from `##!`,
// `##`, signatures, and formal contracts.
func BuildModuleDoc(filePath, src string) (*ModuleDoc, error) {
	prog, err := loader.ParseModule(filePath, src)
	if err != nil {
		return nil, err
	}
	return FromProgram(filePath, src, prog)
}

func FromProgram(filePath, src string, prog *ast.Program) (*ModuleDoc, error) {
	idx := Extract(src)
	base := filepath.Base(filePath)
	modName := strings.TrimSuffix(base, filepath.Ext(base))
	mod := &ModuleDoc{
		File:      filePath,
		Name:      modName,
		ModuleDoc: idx.ModuleDoc,
	}

	for _, d := range prog.Decls {
		switch decl := d.(type) {
		case *ast.TypeDecl:
			var sig string
			var members []MemberDoc
			if decl.Alias != nil {
				sig = fmt.Sprintf("type %s = %s", decl.Name, formatType(decl.Alias))
			} else {
				vnames := make([]string, 0, len(decl.Variants))
				for _, v := range decl.Variants {
					vnames = append(vnames, v.Name)
					varDoc := ""
					if v.Span.Line != decl.Span.Line {
						varDoc = idx.DocForLine(v.Span.Line)
					}
					members = append(members, MemberDoc{
						Name:      v.Name,
						Kind:      "variant",
						Signature: formatVariant(v),
						Doc:       varDoc,
						Line:      v.Span.Line,
					})
				}
				sig = fmt.Sprintf("type %s = %s", decl.Name, strings.Join(vnames, " | "))
			}
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "type",
				Signature: sig,
				Doc:       idx.DocForLine(decl.Span.Line),
				Members:   members,
				Line:      decl.Span.Line,
			})

		case *ast.EntityDecl:
			var members []MemberDoc
			for _, f := range decl.Fields {
				members = append(members, MemberDoc{
					Name:      f.Name,
					Kind:      "field",
					Signature: fmt.Sprintf("%s: %s", f.Name, formatType(f.Type)),
					Doc:       idx.DocForLine(f.Span.Line),
					Line:      f.Span.Line,
				})
			}
			for _, r := range decl.Relations {
				members = append(members, MemberDoc{
					Name:      r.Name,
					Kind:      "relation",
					Signature: fmt.Sprintf("rel %s -> %s", r.Name, r.Target),
					Doc:       idx.DocForLine(r.Span.Line),
					Line:      r.Span.Line,
				})
			}
			var contracts []string
			if len(decl.Invariants) > 0 {
				contracts = append(contracts, fmt.Sprintf("%d entity invariant(s)", len(decl.Invariants)))
			}
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "entity",
				Signature: fmt.Sprintf("entity %s", decl.Name),
				Doc:       idx.DocForLine(decl.Span.Line),
				Contracts: contracts,
				Members:   members,
				Line:      decl.Span.Line,
			})

		case *ast.FuncDecl:
			params := make([]string, 0, len(decl.Params))
			for _, p := range decl.Params {
				ps := p.Name
				if p.Mut {
					ps = "mut " + ps
				} else if p.Own {
					ps = "own " + ps
				}
				if p.Type != nil {
					ps += ": " + formatType(p.Type)
				}
				params = append(params, ps)
			}
			ret := "void"
			if decl.ReturnType != nil {
				ret = formatType(decl.ReturnType)
			}
			var contracts []string
			if len(decl.Requires) > 0 {
				contracts = append(contracts, fmt.Sprintf("%d precondition(s) (`requires`)", len(decl.Requires)))
			}
			if len(decl.Ensures) > 0 {
				contracts = append(contracts, fmt.Sprintf("%d postcondition(s) (`ensures`)", len(decl.Ensures)))
			}
			if decl.Decreases != nil {
				contracts = append(contracts, "termination measure (`decreases`)")
			}
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "def",
				Signature: fmt.Sprintf("def %s(%s) -> %s", decl.Name, strings.Join(params, ", "), ret),
				Doc:       idx.DocForLine(decl.Span.Line),
				Contracts: contracts,
				Line:      decl.Span.Line,
			})

		case *ast.WorkflowDecl:
			params := make([]string, 0, len(decl.Params))
			for _, p := range decl.Params {
				ps := p.Name
				if p.Type != nil {
					ps += ": " + formatType(p.Type)
				}
				params = append(params, ps)
			}
			ret := "void"
			if decl.ReturnType != nil {
				ret = formatType(decl.ReturnType)
			}
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "workflow",
				Signature: fmt.Sprintf("workflow %s(%s) -> %s", decl.Name, strings.Join(params, ", "), ret),
				Doc:       idx.DocForLine(decl.Span.Line),
				Line:      decl.Span.Line,
			})

		case *ast.MachineDecl:
			kind := decl.Kind
			if kind == "" {
				kind = "machine"
			}
			var members []MemberDoc
			for _, st := range decl.States {
				members = append(members, MemberDoc{
					Name:      st.Name,
					Kind:      "state",
					Signature: fmt.Sprintf("state %s", st.Name),
					Doc:       idx.DocForLine(st.Span.Line),
					Line:      st.Span.Line,
				})
			}
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      kind,
				Signature: fmt.Sprintf("%s %s", kind, decl.Name),
				Doc:       idx.DocForLine(decl.Span.Line),
				Members:   members,
				Line:      decl.Span.Line,
			})

		case *ast.PortDecl:
			var members []MemberDoc
			for _, ex := range decl.Externs {
				params := make([]string, 0, len(ex.Params))
				for _, p := range ex.Params {
					params = append(params, p.Name+": "+formatType(p.Type))
				}
				ret := "void"
				if ex.ReturnType != nil {
					ret = formatType(ex.ReturnType)
				}
				members = append(members, MemberDoc{
					Name:      ex.Name,
					Kind:      "extern",
					Signature: fmt.Sprintf("extern %s(%s) -> %s", ex.Name, strings.Join(params, ", "), ret),
					Doc:       idx.DocForLine(ex.Span.Line),
					Line:      ex.Span.Line,
				})
			}
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "port",
				Signature: fmt.Sprintf("port %s", decl.Name),
				Doc:       idx.DocForLine(decl.Span.Line),
				Members:   members,
				Line:      decl.Span.Line,
			})

		case *ast.SystemDecl:
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "system",
				Signature: fmt.Sprintf("system %s", decl.Name),
				Doc:       idx.DocForLine(decl.Span.Line),
				Line:      decl.Span.Line,
			})

		case *ast.ModelDecl:
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "model",
				Signature: fmt.Sprintf("model %s", decl.Name),
				Doc:       idx.DocForLine(decl.Span.Line),
				Line:      decl.Span.Line,
			})

		case *ast.ProtocolDecl:
			mod.Items = append(mod.Items, ItemDoc{
				Name:      decl.Name,
				Kind:      "protocol",
				Signature: fmt.Sprintf("protocol %s", decl.Name),
				Doc:       idx.DocForLine(decl.Span.Line),
				Line:      decl.Span.Line,
			})
		}
	}

	return mod, nil
}

// RenderMarkdown formats a ModuleDoc into clean Markdown API documentation.
func RenderMarkdown(mod *ModuleDoc) string {
	var b strings.Builder
	fmt.Fprintf(&b, "# Module `%s`\n\n", mod.Name)
	if mod.ModuleDoc != "" {
		b.WriteString(mod.ModuleDoc)
		b.WriteString("\n\n")
	}

	sectionOrder := []struct {
		kind  string
		title string
	}{
		{"type", "Types"},
		{"entity", "Entities"},
		{"def", "Functions"},
		{"workflow", "Workflows"},
		{"machine", "Machines"},
		{"monitor", "Monitors"},
		{"port", "Ports"},
		{"system", "Systems"},
		{"model", "Relational Models"},
		{"protocol", "Distributed Protocols"},
	}

	for _, sec := range sectionOrder {
		var items []ItemDoc
		for _, it := range mod.Items {
			if it.Kind == sec.kind {
				items = append(items, it)
			}
		}
		if len(items) == 0 {
			continue
		}
		fmt.Fprintf(&b, "## %s\n\n", sec.title)
		for _, it := range items {
			fmt.Fprintf(&b, "### `%s`\n\n", it.Name)
			fmt.Fprintf(&b, "```anima\n%s\n```\n\n", it.Signature)
			if it.Doc != "" {
				b.WriteString(it.Doc)
				b.WriteString("\n\n")
			}
			if len(it.Contracts) > 0 {
				b.WriteString("**Verification:** " + strings.Join(it.Contracts, ", ") + "\n\n")
			}
			if len(it.Members) > 0 {
				for _, m := range it.Members {
					if m.Doc != "" {
						fmt.Fprintf(&b, "- `%s` — %s\n", m.Signature, strings.ReplaceAll(m.Doc, "\n", " "))
					} else {
						fmt.Fprintf(&b, "- `%s`\n", m.Signature)
					}
				}
				b.WriteString("\n")
			}
		}
	}

	return strings.TrimRight(b.String(), "\n") + "\n"
}

func formatVariant(v ast.VariantDecl) string {
	if len(v.Fields) == 0 {
		return v.Name
	}
	fs := make([]string, 0, len(v.Fields))
	for _, f := range v.Fields {
		fs = append(fs, fmt.Sprintf("%s: %s", f.Name, formatType(f.Type)))
	}
	return fmt.Sprintf("%s(%s)", v.Name, strings.Join(fs, ", "))
}

func formatType(te ast.TypeExpr) string {
	if te == nil {
		return "any"
	}
	return te.String()
}
