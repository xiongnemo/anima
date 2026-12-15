package tests

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func checkRegexBackends(t *testing.T, source, want string) {
	t.Helper()
	vm, native := bothBackends(t, "regex", source)
	for _, cmd := range [][]string{vm, native} {
		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		out, err := exec.CommandContext(ctx, cmd[0], cmd[1:]...).CombinedOutput()
		cancel()
		if err != nil || strings.ReplaceAll(string(out), "\r\n", "\n") != want {
			t.Errorf("%q: %v, got\n%s\nwant\n%s", cmd, err, out, want)
		}
	}
}

func TestRegexParity(t *testing.T) {
	checkRegexBackends(t, `import std.regex as rx

def main() -> int:
    match rx.search("[A-Z]{2}-[0-9]+", "id=ZZ-512"):
        Err(msg) ->
            print(msg)
            return 1
        Ok(hit) ->
            match hit:
                Some(value) -> print(value)
                None -> print("no match")
    print(rx.fullmatch("(ab|c){2,3}", "abcc"))
    print(rx.fullmatch("(ab|c){2,3}", "abccc"))
    print(rx.fullmatch("(a*b?){2,}c", "aababc"))
    print(rx.fullmatch("a{0}b{0,2}c{2,}", "bccc"))
    print(rx.fullmatch("a{0,2}", "aaa"))
    print(rx.fullmatch("", ""))
    print(rx.fullmatch("", "a"))
    print(rx.fullmatch("^(a?|b*)*$", "baabb"))
    print(rx.fullmatch("(^|ab)+", "abab"))
    print(rx.fullmatch("(a|)b", "b"))
    print(rx.fullmatch("[^A-Z\\d]+", "ab好"))
    print(rx.fullmatch("[\\w-]+\\s\\S\\D\\W", "xy-0\t_猫!"))
    print(rx.fullmatch("\\[x\\]\\+\\.\\?\\{\\}\\\\", "[x]+.?{}\\"))
    print(rx.fullmatch("[一-龥].", "猫😀"))
    print(rx.fullmatch(".", "\n"))
    print(rx.fullmatch("\\n\\t", "\n\t"))
    print(rx.is_match("a+", "xxaaa"))
    print(rx.is_match("^a+", "xxaaa"))
    print(rx.is_match("a$", "a\n"))
    print(rx.is_match("[\\d]", "１"))
    print(rx.search("a|abc", "xabcaa"))
    print(rx.search("ba*|a+", "xbaaayaaaaaa"))
    print(rx.search("z", "abc"))
    print(rx.search("$", "猫"))
    print(rx.find_all("[a-z]+\\d+", "a2 xc3 z045", limit=2))
    print(rx.find_all("a.*z|a", "abacad", 4096))
    print(rx.find_all("b*", "b猫b", 16))
    print(rx.find_all("a", "", 1))
    print(rx.find_all("^|$", "abc", 10))
    return 0
`, `ZZ-512
Ok(True)
Ok(False)
Ok(True)
Ok(True)
Ok(False)
Ok(True)
Ok(False)
Ok(True)
Ok(True)
Ok(True)
Ok(True)
Ok(True)
Ok(True)
Ok(True)
Ok(False)
Ok(True)
Ok(True)
Ok(False)
Ok(False)
Ok(False)
Ok(Some(abc))
Ok(Some(baaa))
Ok(None)
Ok(Some())
Ok([a2, xc3])
Ok([a, a, a])
Ok([b, , b, ])
Ok([])
Ok([, ])
`)
}

func TestRegexErrorsAndBudgets(t *testing.T) {
	// Double the subject without a huge source literal. The failing nested
	// repetition would take exponential time in a backtracking engine.
	src := `import std.regex as rx
import std.bytes as bytes
def main() -> int:
    for pattern in ["(", ")", "[]", "[z-a]", "[\\d-a]", "x{3,2}", "x{256}", "x{", "a??", "*", "^+", "\\1", "\\", "(?=a)", "猫["]:
        print(rx.search(pattern, "anything"))
    print(rx.is_match("(a{255}){9}", ""))
    print(rx.is_match("DEPTH", ""))
    text = "a"
` + strings.Repeat("    text = text + text\n", 16) + `    print(rx.fullmatch("^(a+)+$", "!" + text))
    print(rx.is_match("b(a|aa)*", text))
    print(rx.search("a{255}", text))
    print(rx.is_match(text, ""))
    match bytes.from_hex("e78c").to_str():
        Ok(truncated) -> print(rx.search(".", truncated))
        Err(msg) -> print(msg)
` + strings.Repeat("    text = text + text\n", 4) + `    print(rx.is_match("b", text))
    print(rx.fullmatch(".*", text + "a"))
    return 0
`
	src = strings.Replace(src, "DEPTH", strings.Repeat("(", 33)+strings.Repeat(")", 33), 1)
	checkRegexBackends(t, src, `Err(regex at byte 1: unclosed group)
Err(regex at byte 0: unmatched ))
Err(regex at byte 1: empty or unclosed class)
Err(regex at byte 4: invalid range)
Err(regex at byte 5: invalid range)
Err(regex at byte 6: invalid repetition)
Err(regex at byte 5: repeat count exceeds 255)
Err(regex at byte 2: expected repeat count)
Err(regex at byte 2: unexpected metacharacter)
Err(regex at byte 0: unexpected metacharacter)
Err(regex at byte 1: unexpected metacharacter)
Err(regex at byte 2: unsupported escape)
Err(regex at byte 1: trailing escape)
Err(regex at byte 1: unexpected metacharacter)
Err(regex at byte 4: empty or unclosed class)
Err(regex at byte 11: too many states)
Err(regex at byte 33: group nesting exceeds 32)
Ok(False)
Ok(False)
Err(regex: work limit exceeded)
Err(regex: input too long)
Err(regex: invalid UTF-8)
Ok(False)
Err(regex: input too long)
`)
}

func TestRegexCheckedCalls(t *testing.T) {
	dir := t.TempDir()
	cli := buildCLI(t, dir)
	path := filepath.Join(dir, "bad.anm")
	for _, tc := range []struct{ call, want string }{
		{`rx.search(1, "x")`, "a str"},
		{`rx.is_match("x", False)`, "a str"},
		{`rx.fullmatch("a")`, "takes 2"},
		{`rx.find_all("x", "x", "1")`, "an int"},
		{`rx.find_all("x", "x", 0)`, "limit_bounds"},
		{`rx.find_all("x", "x", 4097)`, "limit_bounds"},
		{`rx.find_all("x", "x", n)`, "limit_bounds"},
	} {
		src := `import std.regex as rx
def test_call(n: int) -> int:
    print(` + tc.call + `)
    return 0
def main() -> int:
    return test_call(2)
`
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		for _, args := range [][]string{{"run", path}, {"build", "-o", filepath.Join(dir, "bad"), path}} {
			out, err := exec.Command(cli, args...).CombinedOutput()
			if err == nil || !strings.Contains(string(out), tc.want) {
				t.Errorf("%s %s: want rejection containing %q, got %v\n%s", args[0], tc.call, tc.want, err, out)
			}
		}
	}
}
