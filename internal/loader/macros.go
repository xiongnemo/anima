package loader

import (
	"fmt"
	"os"
	"runtime"
	"strings"
	"sync"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/lexer"
	"github.com/xiongnemo/anima/internal/parser"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/dist"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/rel"
	"github.com/xiongnemo/anima/internal/verify/spark"
	"github.com/xiongnemo/anima/internal/vm"
	"github.com/xiongnemo/anima/selfhost"
)

// Only the fixed, embedded compiler runs in the VM. User tokens are input data.
var macroEngine = sync.OnceValues(func() (*vm.CompiledProgram, error) {
	p, err := parser.Parse("selfhost/macros.anm", selfhost.Macros)
	if err != nil {
		return nil, err
	}
	info, err := sema.Check(p)
	if err != nil {
		return nil, err
	}
	for _, r := range []interface {
		OK() bool
		Errors() []string
	}{
		spark.Verify(info), lts.Verify(info), petri.Verify(info), rel.Verify(info), dist.Verify(info),
	} {
		if !r.OK() {
			return nil, fmt.Errorf("macro engine verification failed: %v", r.Errors())
		}
	}
	return vm.Compile(info, selfhost.Macros, true)
})

var escapeLiteral = strings.NewReplacer("\\", "\\\\", `"`, `\"`, "\n", `\n`, "\t", `\t`, "\r", `\r`)

func spelling(t lexer.Token) string {
	switch t.Kind {
	case lexer.TokIndent:
		return "\t"
	case lexer.TokDedent:
		return "\r"
	case lexer.TokStr:
		return `"` + escapeLiteral.Replace(t.Text) + `"`
	case lexer.TokFStr:
		return `f"` + escapeLiteral.Replace(t.Text) + `"`
	}
	return t.Text
}

func macroWords(ts []lexer.Token) vm.Value {
	words := make([]vm.Value, 0, len(ts))
	for _, t := range ts {
		if t.Kind != lexer.TokEOF {
			words = append(words, vm.Value{Kind: vm.ValEntity, Entity: &vm.EntityInstance{
				TypeName: "Word", Fields: map[string]vm.Value{
					"text": vm.VStr(spelling(t)), "line": vm.VInt(int64(t.Span.Line)), "origin": vm.VStr(""), "col": vm.VInt(int64(t.Span.Col)),
				},
			}})
		}
	}
	return vm.VList(words)
}

func macroCall(machine *vm.VM, name string, args ...vm.Value) (vm.Value, error) {
	v, err := machine.CallFunction(name, args...)
	if err != nil {
		return vm.Value{}, err
	}
	if v.Variant == nil || len(v.Variant.Fields) != 1 {
		return vm.Value{}, fmt.Errorf("invalid macro engine result")
	}
	if v.Variant.Name != "Ok" {
		return vm.Value{}, fmt.Errorf("%s", v.Variant.Fields[0].Str)
	}
	return v.Variant.Fields[0], nil
}

type expansion struct {
	source  string
	tokens  []lexer.Token
	origins []string
}

func (l *linker) expand(file, src string, local bool) (expansion, error) {
	var zero expansion
	ts, err := lexer.Lex(file, src)
	if err != nil {
		return zero, err
	}
	active := false
	for i, t := range ts {
		decl := i+1 < len(ts) && t.Kind == lexer.TokIdent && t.Text == "macro" && (ts[i+1].Kind == lexer.TokIdent || ts[i+1].Kind == lexer.TokStr || ts[i+1].Kind == lexer.TokDef)
		if t.Kind == lexer.TokBang || t.Kind == lexer.TokAt || t.Kind == lexer.TokDollar || decl {
			active = true
			break
		}
	}
	if !active {
		return expansion{source: src, tokens: ts}, nil
	}
	if len(ts) > 4097 || len(src) > 1_000_000 {
		return zero, fmt.Errorf("macro input exceeds budget")
	}
	engine, err := macroEngine()
	if err != nil {
		return zero, err
	}
	machine := vm.NewVM(engine, vm.RunOptions{})
	var imports []vm.Value
	var input []lexer.Token
	aliases := map[string]bool{}
	size := len(src)
	for i := 0; i < len(ts); i++ {
		if i+2 >= len(ts) || ts[i].Kind != lexer.TokImport || ts[i+1].Kind != lexer.TokIdent || ts[i+1].Text != "macro" || ts[i+2].Kind != lexer.TokStr {
			input = append(input, ts[i])
			continue
		}
		if !local {
			return zero, fmt.Errorf("local macro imports are unavailable in Playground")
		}
		if ts[i].Span.Col != 1 || i+5 >= len(ts) || ts[i+3].Kind != lexer.TokAs || ts[i+4].Kind != lexer.TokIdent || ts[i+5].Kind != lexer.TokNewline {
			return zero, fmt.Errorf("%s: expected top-level import macro \"path\" as alias", ts[i].Span)
		}
		alias := ts[i+4].Text
		if aliases[alias] {
			return zero, fmt.Errorf("duplicate macro alias %s", alias)
		}
		aliases[alias] = true
		target, err := l.resolveImportPath(file, ts[i+2].Text)
		if err != nil {
			return zero, err
		}
		if l.allowedRoot != "" && !isWithinRoot(l.allowedRoot, target) {
			return zero, fmt.Errorf("macro import escapes allowed project root")
		}
		raw, err := os.ReadFile(target)
		if err != nil {
			return zero, err
		}
		size += len(raw)
		if size > 1_000_000 {
			return zero, fmt.Errorf("macro input exceeds budget")
		}
		lib, err := lexer.Lex(target, string(raw))
		if err != nil {
			return zero, err
		}
		if len(lib) > 4097 {
			return zero, fmt.Errorf("macro library too large")
		}
		m, err := macroCall(machine, "collect", macroWords(lib), vm.VStr(alias+"."))
		if err != nil {
			return zero, fmt.Errorf("%s: %w", target, err)
		}
		if len(*m.Entity.Fields["code"].List) != 0 {
			return zero, fmt.Errorf("%s: expected only macro declarations", target)
		}
		imports = append(imports, *m.Entity.Fields["rules"].List...)
		if len(imports) > 128 {
			return zero, fmt.Errorf("too many imported macro rules")
		}
		i += 5
	}
	cfg := []vm.Value{vm.VStr(runtime.GOOS)}
	for _, flag := range l.features {
		cfg = append(cfg, vm.VStr(flag))
	}
	result, err := macroCall(machine, "expand", macroWords(input), vm.VList(imports), vm.VList(cfg), vm.VStr(file))
	if err != nil {
		return zero, fmt.Errorf("%s: %w", file, err)
	}
	rendered, err := macroCall(machine, "render", result)
	if err != nil {
		return zero, err
	}
	out, err := lexer.Lex(file, rendered.Str)
	if err != nil {
		return zero, err
	}
	words := *result.List
	if len(words)+1 != len(out) {
		return zero, fmt.Errorf("macro changed token boundaries")
	}
	e := expansion{source: rendered.Str, tokens: out}
	for i, word := range words {
		f := word.Entity.Fields
		if spelling(out[i]) != f["text"].Str {
			return zero, fmt.Errorf("invalid generated token %q", f["text"].Str)
		}
		out[i].Span.Line = int(f["line"].Int)
		out[i].Span.Col = int(f["col"].Int)
		out[i].Span.Expansion = f["origin"].Str
		if note := f["origin"].Str; note != "" && (len(e.origins) == 0 || note != e.origins[len(e.origins)-1]) && len(e.origins) < 8 {
			e.origins = append(e.origins, note)
		}
	}
	return e, nil
}

func (l *linker) parse(file, src string, local bool) (*ast.Program, error) {
	e, err := l.expand(file, src, local)
	if err != nil {
		return nil, err
	}
	p, err := parser.ParseTokens(file, e.tokens)
	if err != nil && len(e.origins) > 0 {
		return nil, fmt.Errorf("%w (expanded from %s)", err, strings.Join(e.origins, ", "))
	}
	return p, err
}

func ParseSingle(file, src string) (*ast.Program, error) {
	return new(linker).parse(file, src, false)
}

func ParseModule(file, src string) (*ast.Program, error) {
	return new(linker).parse(file, src, true)
}

func Expand(file, src string, features []string) (string, error) {
	e, err := (&linker{features: features}).expand(file, src, true)
	if err != nil {
		return "", err
	}
	if _, err := parser.ParseTokens(file, e.tokens); err != nil {
		return "", err
	}
	return e.source, nil
}
