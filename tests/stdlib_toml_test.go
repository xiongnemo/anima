package tests

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestTOMLGetters(t *testing.T) {
	vm, native := bothBackends(t, "toml_read", `import std.toml as t
import std.cli as cli
import std.bytes as bytes

def read_config(text: str) -> Result[bool, str]:
    doc = t.parse(text)?
    print(t.has(doc, "title"), t.has(doc, "server"), t.has_table(doc, "server"), t.has_table(doc, "server.http"), t.has_table(doc, "http"))
    title = t.get_str(doc, "title")?
    print(bytes.from_str(title).to_hex())
    enabled = t.get_bool(doc, "server.http.enabled")?
    port = t.get_int(doc, "server.http.port")?
    print(enabled, port)
    names: list[str] = t.get_strings(doc, "server.http.names")?
    for name in names:
        print(f"[{name}]")
    limits: list[int] = t.get_ints(doc, "server.http.limits")?
    for n in limits:
        print(n)
    flags: list[bool] = t.get_bools(doc, "server.http.flags")?
    for flag in flags:
        print(flag)
    s: list[str] = t.get_strings(doc, "empty")?
    ints: list[int] = t.get_ints(doc, "empty")?
    bools: list[bool] = t.get_bools(doc, "empty")?
    print(len(s), len(ints), len(bools))
    match t.get_int(doc, "port"):
        Err(msg) -> print(msg)
        Ok(_) -> print("accepted missing")
    match t.get_str(doc, "server.http.port"):
        Err(msg) -> print(msg)
        Ok(_) -> print("coerced integer")
    match t.get_bools(doc, "server.http.enabled"):
        Err(msg) -> print(msg)
        Ok(_) -> print("coerced scalar")
    match t.get_int(doc, "server.http.limits"):
        Err(msg) -> print(msg)
        Ok(_) -> print("coerced list")
    match t.get_strings(doc, "server.http.flags"):
        Err(msg) -> print(msg)
        Ok(_) -> print("coerced elements")
    again = t.parse(t.dumps(doc))?
    reread = t.get_int(again, "server.http.port")?
    return Ok(reread == port and t.dumps(doc) == text)

def main() -> int:
    argv: list[str] = cli.args()
    for i in 1..len(argv):
        match read_config(argv[i]):
            Err(msg) -> print(msg)
            Ok(valid) -> print(valid)
    return 0
`)
	input := `# Example
title = "a\"\\\b\t\n\f\r#=" # embedded punctuation and escapes
empty=[]
[ server . http ] # server is implicit
enabled = false
port = +8_080
names = [
  'a\b', "東京", # Literal backslash, UTF-8
  "", '#,[x]=', "😀",
]
limits = [-9223372036854775808, +9_223_372_036_854_775_807, -0]
flags = [true, false]`
	checkArgparse(t, vm, native, []string{strings.ReplaceAll(input, "\n", "\r\n")}, 0, `True False True True False
61225c08090a0c0d233d
False 8080
[a\b]
[東京]
[]
[#,[x]=]
[😀]
-9223372036854775808
9223372036854775807
0
True
False
0 0 0
missing key: port
wrong type: server.http.port
wrong type: server.http.enabled
wrong type: server.http.limits
wrong type: server.http.flags
True`)
}

func TestTOMLGrammar(t *testing.T) {
	vm, native := bothBackends(t, "toml_check", `import std.toml as toml
import std.cli as cli
import std.fs as fs

def main() -> int:
    argv: list[str] = cli.args()
    for i in 1..len(argv):
        match fs.read_text(argv[i]):
            Err(msg) -> print(msg)
            Ok(text) ->
                match toml.parse(text):
                    Err(_) -> print(i, "error")
                    Ok(doc) -> print(i, toml.dumps(doc) == text)
    return 0
`)
	var entries strings.Builder
	for i := 0; i < 1024; i++ {
		fmt.Fprintf(&entries, "k%d=1\n", i)
	}
	maxText := "#" + strings.Repeat("x", 65535)
	valid := []string{
		"", " \t# ignored \r\n\n", "abc-0_ = 'x'\n123=true",
		"[a.b]\nx=1\n[a]\nx=2\n[a.c]\nx=3", "[a]\n[b]\n[a.c.d]\n[a.c]",
		"a = [#x\n #y\n]\n", "x = [ 1, # c\n+2,\n-3 ]", "a = [ 'abc', \"def\" ]",
		"t = \"\t\"\nkey = '\"'", "v = -0", "f=+0", "t=true#comment",
		"t='" + "\xc2\x80\xe0\xa0\x80\xed\x9f\xbf\xf0\x90\x80\x80\xf4\x8f\xbf\xbf" + "'",
		maxText, entries.String(), "a=[" + strings.Repeat("1,", 256) + "]",
		"a=\"" + strings.Repeat(`\n`, 256) + "\"", "[" + strings.Repeat("b.", 15) + "c]",
	}
	invalid := []string{
		"a=1\na=1", "a=1\na='x'", "[a]\nx=1\nx=true", "[a]\n[a]",
		"[a.b]\n[a . b]", "a=1\n[a]", "a=[]\n[a.b]", "[a]\nb=1\n[a.b.c]",
		"[a.b.c]\n[a]\nb=1", "[a.b]\n[a]\n[a]", "[a]\nx=1\n[other]\n[a]",
		"a", "x=", "=1", "x=1 y=2", "x=1,2", "x=1 # ok\noops", "xy z = 1",
		"[x] a=1", "[x", "[]", "[.a]", "[a.]", "[a..b]", "[a b]", "[[a]]",
		"a.b=1", "'a'=1", "[\"a\"]", "a = {x=1}", "x=+a", "+x=1", "é=3",
		"t=1.0", "t=0xff", "t=1e2", "t=inf", "t=1979-05-27", "t=True",
		"t=+", "t=-", "t=00", "t=-01", "t=+0_1", "t=1_", "t=1__1", "t=_1", "t=-_1",
		"t=9223372036854775808", "t=-9223372036854775809", "x=1\nbad=2\nbroken=3oops",
		"t='abc", "t=\"abc\\", "t='a\nb'", "t='''a'''", `t="""abc"""`,
		`t="\q"`, `t="\u0041"`, `t="a" "b"`, `t="a"b`, `t="abc\"`,
		"x=[1", "x=[", "x=[1, # unterminated\n", "x=[,]", "x=[1,,2]", "x=[1 2]",
		"x=[true,'false']", "x=[1,true]", "x=[[1]]", "x=[]]", "x=[1] [2]", "x=[1]#ok\n,2",
		"x=1\r", "x=1\ry=2", "x='a\x01'", "x='a\x7f'", "#\x0b", "#\xff", "#\xc0\x80",
		"#\xe0\x9f\x80", "#\xed\xa0\x80", "#\xf0\x8f\x80\x80", "#\xf4\x90\x80\x80", "#\xc2",
		maxText + "x", entries.String() + "tail=2", "x=[" + strings.Repeat("1,", 256) + "1]",
		"x=\"" + strings.Repeat(`\t`, 257) + "\"", "[" + strings.Repeat("a.", 16) + "b]",
		"[" + strings.Repeat("a", 257) + "]",
	}
	dir := t.TempDir()
	var paths, want []string
	for i, input := range append(valid, invalid...) {
		path := filepath.Join(dir, fmt.Sprintf("%d.toml", i+1))
		if err := os.WriteFile(path, []byte(input), 0600); err != nil {
			t.Fatal(err)
		}
		paths = append(paths, path)
		result := "error"
		if i < len(valid) {
			result = "True"
		}
		want = append(want, fmt.Sprintf("%d %s", i+1, result))
	}
	checkArgparse(t, vm, native, paths, 0, strings.Join(want, "\n"))
}
