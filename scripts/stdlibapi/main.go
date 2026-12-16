// Command stdlibapi emits the public standard library for the site builder.
package main

import (
	"encoding/json"
	"fmt"
	"log"
	"os"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/docgen"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/stdlib"
)

type item struct {
	Kind      string   `json:"kind"`
	Signature string   `json:"signature"`
	Fields    []string `json:"fields,omitempty"`
}

type module map[string]item

// Generic notation for calls whose result is inferred at the call site.
var generic = map[string]string{
	"prelude.abs":                 "abs(x: int) -> int",
	"prelude.min":                 "min(a: int, b: int) -> int",
	"prelude.max":                 "max(a: int, b: int) -> int",
	"prelude.len":                 "len(x: str | list[T] | map[K, V]) -> int[0..1000000000]",
	"prelude.print":               "print(*values: any) -> void",
	"prelude.assert":              "assert(condition: bool, message?: str) -> void",
	"prelude.str":                 "str(value: any) -> str",
	"prelude.to_str":              "to_str(value: any) -> str",
	"std.fp.filter":               "filter(xs: list[T], predicate: fn(T) -> bool) -> list[T]",
	"std.fp.map":                  "map(xs: list[T], f: fn(T) -> U) -> list[U]",
	"std.fp.flat_map":             "flat_map(xs: list[T], f: fn(T) -> list[U]) -> list[U]",
	"std.fp.any":                  "any(xs: list[T], predicate: fn(T) -> bool) -> bool",
	"std.fp.all":                  "all(xs: list[T], predicate: fn(T) -> bool) -> bool",
	"std.fp.find":                 "find(xs: list[T], predicate: fn(T) -> bool) -> Option[T]",
	"std.fp.fold":                 "fold(xs: list[T], init: U, f: fn(U, T) -> U) -> U",
	"std.fp.sum":                  "sum(xs: list[int]) -> int",
	"std.fp.take":                 "take(xs: list[T], n: int) -> list[T]",
	"std.fp.drop":                 "drop(xs: list[T], n: int) -> list[T]",
	"std.fp.filter_ok":            "filter_ok(xs: list[Result[T, E]] | list[Option[T]]) -> list[T]",
	"std.fp.unwrap_or":            "unwrap_or(value: Option[T] | Result[T, E], fallback: T) -> T",
	"std.fp.and_then":             "and_then(value: Option[T], f: fn(T) -> Option[U]) -> Option[U]\nand_then(value: Result[T, E], f: fn(T) -> Result[U, E]) -> Result[U, E]",
	"std.concurrent.Mutex":        "Mutex(value: T) -> Mutex[T]",
	"std.concurrent.parallel_map": "parallel_map(xs: list[T], f: fn(T) -> U) -> list[U]",
	"conc.ThreadPool.submit":      "submit(task: fn() -> T) -> Future[T]",
	"conc.Mutex.with_lock":        "with_lock(f: fn(T) -> T) -> void",
	"std.requests.gather":         "gather(futures: list[Future[T]]) -> list[T]",
	"std.json.decode":             "decode[Entity](text: str) -> Result[Entity, str]\ndecode(text: str) -> Result[unknown, str]",
}

func addADT(m module, adt *sema.ADTType) {
	result := adt.Name
	if len(adt.TypeParams) != 0 {
		result += "[" + strings.Join(adt.TypeParams, ", ") + "]"
	}
	var variants []string
	for _, v := range adt.Variants {
		var fields []string
		for _, f := range v.Fields {
			fields = append(fields, fmt.Sprintf("%s: %s", f.Name, f.Type))
		}
		sig := v.Name
		if len(fields) == 0 {
			m[v.Name] = item{Kind: "constant", Signature: sig + ": " + result}
		} else {
			sig += "(" + strings.Join(fields, ", ") + ")"
			m[v.Name] = item{Kind: "constructor", Signature: sig + " -> " + result}
		}
		variants = append(variants, sig)
	}
	m[adt.Name] = item{Kind: "type", Signature: "type " + result + " = " + strings.Join(variants, " | ")}
}

func main() {
	api := map[string]module{"prelude": {
		"int":         {Kind: "type", Signature: "int, int[lo..hi]"},
		"bool":        {Kind: "type", Signature: "bool"},
		"void":        {Kind: "type", Signature: "void"},
		"list":        {Kind: "type", Signature: "list[T]"},
		"map":         {Kind: "type", Signature: "map[K, V]"},
		"byte":        {Kind: "type", Signature: "type byte = int[0..255]"},
		"str.len":     {Kind: "method", Signature: "str.len() -> int[0..1000000000]"},
		"list.len":    {Kind: "method", Signature: "list[T].len() -> int[0..1000000000]"},
		"list.append": {Kind: "method", Signature: "list[T].append(item: T) -> list[T]"},
		"map.keys":    {Kind: "method", Signature: "map[K, V].keys() -> list[K]"},
		"map.delete":  {Kind: "method", Signature: "map[K, V].delete(key: K) -> bool"},
	}}
	for _, mod := range stdlib.Modules {
		name := strings.TrimPrefix(mod.Path, "std.")
		m := module{}
		api[name] = m
		if source, ok := stdlib.Source(mod.Path); ok {
			doc, err := docgen.BuildModuleDoc(name+".anm", source)
			if err != nil {
				log.Fatal(err)
			}
			for _, decl := range doc.Items {
				if strings.HasPrefix(decl.Name, "_") {
					continue
				}
				it := item{Kind: decl.Kind, Signature: strings.TrimPrefix(decl.Signature, "def ")}
				for _, f := range decl.Members {
					it.Fields = append(it.Fields, f.Signature)
				}
				m[decl.Name] = it
			}
		}
	}
	info, err := sema.Check(&ast.Program{Decls: []ast.Decl{&ast.ImportDecl{Path: "std.fs", Alias: "fs"}}})
	if err != nil {
		log.Fatal(err)
	}
	for owner, name := range map[string]string{"socket": "Datagram", "requests": "HttpResponse"} {
		it := item{Kind: "entity", Signature: "entity " + name}
		for _, f := range info.Entities[name].Fields {
			it.Fields = append(it.Fields, fmt.Sprintf("%s: %s", f.Name, f.Type))
		}
		api[owner][name] = it
	}
	api["socket"]["IoErr"] = item{Kind: "type", Signature: "type IoErr = str"}
	for owner, handles := range map[string][]string{
		"bytes": {"ByteView"}, "socket": {"TcpListener", "TcpStream", "UdpSocket"},
		"fs": {"File"}, "concurrent": {"Future[T]"},
	} {
		for _, handle := range handles {
			name, _, _ := strings.Cut(handle, "[")
			api[owner][name] = item{Kind: "type", Signature: handle}
		}
	}
	addADT(api["prelude"], info.ADTs["Option"])
	addADT(api["prelude"], info.ADTs["Result"])
	addADT(api["fs"], info.ADTs["FileError"])

	calls, err := info.StandardCalls()
	if err != nil {
		log.Fatal(err)
	}
	for key, signature := range calls {
		if name, ok := strings.CutPrefix(key, "prelude."); ok && info.Variants[name] != nil {
			continue
		}
		if signature == "" {
			signature = generic[key]
			if signature == "" {
				log.Fatalf("missing generic signature: %s", key)
			}
		}
		prefix, member, _ := strings.Cut(strings.TrimPrefix(key, "std."), ".")
		kind := "def"
		if !strings.HasPrefix(key, "std.") && prefix != "prelude" {
			if prefix == "Future" {
				prefix, member = "conc", key
			}
			owner, _, _ := strings.Cut(member, ".")
			prefix = map[string]string{"sock": "socket", "req": "requests", "conc": "concurrent", "bytes": "bytes", "fs": "fs"}[prefix]
			switch owner {
			case "Channel", "Mutex", "Future":
				owner += "[T]"
			}
			signature = owner + "." + signature
			kind = "method"
		} else if member[0] >= 'A' && member[0] <= 'Z' {
			kind = "constructor"
		}
		if api[prefix] == nil {
			log.Fatalf("unmapped call: %s", key)
		}
		api[prefix][member] = item{Kind: kind, Signature: signature}
	}
	if err := json.NewEncoder(os.Stdout).Encode(api); err != nil {
		log.Fatal(err)
	}
}
