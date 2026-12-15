package tests

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// Check the actual field boundaries as well as the canonical wire bytes.
// Hex keeps embedded CR, LF and whitespace independent of stdout conventions.
func TestCSVRoundTrip(t *testing.T) {
	vm, native := bothBackends(t, "csv_roundtrip", `import std.csv as csv
import std.cli as cli
import std.bytes as bytes

def roundtrip(text: str) -> Result[list[list[str]], str]:
    rows = csv.read(text)?
    wire = csv.write(rows)?
    print("wire=" + bytes.from_str(wire).to_hex())
    return csv.read(wire)

def main() -> int:
    args: list[str] = cli.args()
    for i in 1..len(args):
        match roundtrip(args[i]):
            Ok(rows) ->
                for row in rows:
                    print("row")
                    for field in row:
                        print("field=" + bytes.from_str(field).to_hex())
            Err(msg) -> print(msg)
    return 0
`)
	var inputs []string
	var want strings.Builder
	for _, tc := range []struct {
		input, wire string
		rows        [][]string
	}{
		{"", "", nil},
		{"\n\n", "\"\"\r\n\"\"\r\n", [][]string{{""}, {""}}},
		{"\"\"", "\"\"\r\n", [][]string{{""}}},
		{"a,b,\r\n,,", "a,b,\r\n,,\r\n", [][]string{{"a", "b", ""}, {"", "", ""}}},
		{"\"abc\", 東京 \n  ,x", "abc, 東京 \r\n  ,x\r\n", [][]string{{"abc", " 東京 "}, {"  ", "x"}}},
		{"\"a,b\",\"a\"\"b\",\"\"\"\"\r\n", "\"a,b\",\"a\"\"b\",\"\"\"\"\r\n", [][]string{{"a,b", "a\"b", "\""}}},
		{"\"a\r\nb\",\"c\rd\",\"e\nf\"", "\"a\r\nb\",\"c\rd\",\"e\nf\"\r\n", [][]string{{"a\r\nb", "c\rd", "e\nf"}}},
		{"one,2\n\"\"\"ok\"\"\",", "one,2\r\n\"\"\"ok\"\"\",\r\n", [][]string{{"one", "2"}, {"\"ok\"", ""}}},
	} {
		inputs = append(inputs, tc.input)
		fmt.Fprintf(&want, "wire=%x\n", tc.wire)
		for _, row := range tc.rows {
			want.WriteString("row\n")
			for _, field := range row {
				fmt.Fprintf(&want, "field=%x\n", field)
			}
		}
	}
	checkCSVOutput(t, vm, native, inputs, want.String())
}

const csvShadowSource = `import std.csv as csv
def map(n: int) -> int:
    return n
def take(n: int) -> int:
    return n
def main() -> int:
    print(7 |> map() |> take())
    print(csv.read("abc"))
    return 0
`

func TestCSVStageNames(t *testing.T) {
	vm, native := bothBackends(t, "csv_stages", csvShadowSource)
	checkCSVOutput(t, vm, native, nil, "7\nOk([[abc]])\n")
}

func TestCSVManyRecords(t *testing.T) {
	vm, native := bothBackends(t, "csv_many", `import std.csv as csv
import std.cli as cli

def convert(text: str) -> Result[str, str]:
    rows = csv.read(text)?
    return csv.write(rows)

def main() -> int:
    args: list[str] = cli.args()
    if len(args) > 1:
        match convert(args[1]):
            Ok(wire) -> print(len(wire))
            Err(msg) -> print(msg)
    return 0
`)
	checkCSVOutput(t, vm, native, []string{strings.Repeat("x,y\n", 5000)}, "25000\n")
}

func TestCSVInvalidRows(t *testing.T) {
	vm, native := bothBackends(t, "csv_errors", `import std.csv as csv

def parse(text: str):
    match csv.read(text):
        Err(msg) -> print(msg)
        Ok(_) -> print("unexpected success")

def encode(rows: list[list[str]]):
    match csv.write(rows):
        Err(msg) -> print(msg)
        Ok(_) -> print("unexpected success")

def main() -> int:
    parse("a,b\r\nc")
    parse("a\nb,c\n")
    parse(" \"x\"")
    parse("x,\"abc\" ")
    parse("\"ab\r\ncd\"\n\"unterminated")
    parse("\"x\"\"")
    parse("x\ry")
    parse("a\r")
    encode([[]])
    encode([["x"], ["y", "z"]])
    return 0
`)
	const want = `csv row 2: expected 2 fields, got 1
csv row 2: expected 1 fields, got 2
csv row 1: quote in unquoted field
csv row 1: unexpected character after closing quote
csv row 2: unterminated quoted field
csv row 1: unterminated quoted field
csv row 1: bare CR
csv row 1: bare CR
csv row 1: expected at least one field
csv row 2: expected 1 fields, got 2
`
	checkCSVOutput(t, vm, native, nil, want)
}

func checkCSVOutput(t *testing.T, vm, native, inputs []string, want string) {
	t.Helper()
	for _, cmd := range [][]string{append(vm, "--"), native} {
		out, err := exec.Command(cmd[0], append(cmd[1:], inputs...)...).CombinedOutput()
		if err != nil || strings.ReplaceAll(string(out), "\r\n", "\n") != want {
			t.Errorf("%v: %v\n%s\nwant:\n%s", cmd, err, out, want)
		}
	}
}

func TestCSVTypes(t *testing.T) {
	tmp := t.TempDir()
	bin := buildCLI(t, tmp)
	path := filepath.Join(tmp, "bad_csv.anm")
	for _, tc := range []struct{ call, want string }{
		{"csv.read(1)", "expects str, got int"},
		{"csv.write([1])", "expects list[list[str]], got list[int]"},
		{"csv.write([[1]])", "expects list[list[str]], got list[list[int]]"},
	} {
		src := fmt.Sprintf("import std.csv as csv\ndef main() -> int:\n    result = %s\n    return 0\n", tc.call)
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(bin, "check", path).CombinedOutput()
		if err == nil || !strings.Contains(string(out), tc.want) {
			t.Errorf("%s: expected %q, got %v\n%s", tc.call, tc.want, err, out)
		}
	}
}
