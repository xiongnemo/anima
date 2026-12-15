package tests

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestLibraryBoundaryRefusals(t *testing.T) {
	dir := t.TempDir()
	cli := buildCLI(t, dir)
	path := filepath.Join(dir, "invalid.anm")
	for _, tc := range []struct{ src, reason string }{
		{"import std.requests as r\ndef main() -> int:\n    print(r.download(\"url\", {}, \"file\", 0, timeout_ms=100))\n    return 0\n", "max_bytes_bounds"},
		{"import std.requests as r\ndef main() -> int:\n    print(r.get_headers(\"url\", {\"n\":1}, timeout_ms=100))\n    return 0\n", "map[str, str]"},
		{"import std.requests as r\ndef main() -> int:\n    print(r.download(\"url\", {}, \"file\", 10))\n    return 0\n", "timeout_ms"},
		{"import std.fs as fs\ndef main() -> int:\n    print(fs.read_bytes(\"empty\", 0))\n    return 0\n", "max_bytes_bounds"},
		{"import std.fs as fs\ndef main() -> int:\n    match fs.open(\"empty\"):\n        Ok(f) ->\n            f.close()\n            print(f.read_bytes(1))\n        Err(e) -> print(e)\n    return 0\n", "use-after-close"},
		{"import std.strings as s\ndef main() -> int:\n    print(s.join([1], \"\"))\n    return 0\n", "list[str]"},
		{"import std.strings as s\ndef main() -> int:\n    xs = [\"a\", 1, \"b\"]\n    print(s.join(xs, \"\"))\n    return 0\n", "list[str]"},
		{"import std.fs as fs\ndef f() -> Result[int, str]:\n    data = fs.read_bytes(\"empty\", 32)?\n    return Ok(data.len())\ndef main() -> int:\n    return 0\n", "propagates an error"},
	} {
		if err := os.WriteFile(path, []byte(tc.src), 0600); err != nil {
			t.Fatal(err)
		}
		for _, mode := range []string{"run", "build"} {
			cmd := exec.Command(cli, mode, path)
			cmd.Dir = dir
			if out, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(out), tc.reason) {
				t.Errorf("%s: expected %s, got %v: %s", mode, tc.reason, err, out)
			}
		}
	}
}

func TestMainFileErrorExit(t *testing.T) {
	vm, native := bothBackends(t, "missing", `import std.fs as fs
def main() -> int:
    data = fs.read_bytes("absent.bin", 32)?
    return data.len()
`)
	for _, cmd := range [][]string{vm, native} {
		c := exec.Command(cmd[0], cmd[1:]...)
		c.Dir = t.TempDir()
		if out, err := c.CombinedOutput(); err == nil || !strings.Contains(string(out), "FileMissing(absent.bin)") {
			t.Errorf("%v: %v %s", cmd, err, out)
		}
	}
}

func TestStringsUTF8(t *testing.T) {
	vm, native := bothBackends(t, "unicode", `import std.strings as s
import std.utf8 as u
import std.bytes as b
def main() -> int:
    print(s.join(s.split(s.trim("\tA::::中:: \n"), "::"), "/"))
    print(s.lower_ascii("ABä"), s.upper_ascii("xyß"), len(s.split("abc", "")))
    print(s.contains("ab", "b"), s.starts_with("ab", ""), s.ends_with("ab", "abc"))
    print(s.parse_int("-42"), s.parse_int("9223372036854775808"))
    print(u.count("中🌍"), u.decode(b.from_hex("f09f8c8d")))
    for h in ["00", "c080", "eda080", "f4908080", "ff"]:
        print(u.decode(b.from_hex(h)))
    print(u.decode(b.from_hex("e4b8ad").slice(0, 2)))
    return 0
`)
	checkArgparse(t, vm, native, nil, 0, `A//中/
abä XYß 1
True True False
Ok(-42) Err(integer out of range)
Ok(2) Ok(🌍)
Err(text holds a NUL)
Err(invalid UTF-8)
Err(invalid UTF-8)
Err(invalid UTF-8)
Err(invalid UTF-8)
Err(invalid UTF-8)`)
}

func TestBinaryFiles(t *testing.T) {
	vm, native := bothBackends(t, "binary", `import std.fs as fs
import std.path as p
import std.bytes as b
def show(r: Result[b.ByteView, FileError]):
    match r:
        Ok(v) -> print(v.to_hex())
        Err(FileEnd(_)) -> print("end")
        Err(FileMissing(_)) -> print("missing")
        Err(FileLimit(_)) -> print("limit")
        Err(_) -> print("other")
def main() -> int:
    root = "out"
    path = p.join(root, "z.bin")
    print(p.base(path), p.ext(path), p.dir(path) == root, p.ext(".env") == "")
    print(fs.mkdir(root))
    show(fs.read_bytes(path, 10))
    print(fs.write_bytes_atomic(path, b.from_hex("4100ff")))
    match fs.open(path, "a"):
        Ok(f) ->
            wrote = f.write_bytes(b.from_hex("4200"))
            print(wrote, f.sync())
            f.close()
        Err(m) -> print(m)
    show(fs.read_bytes(path, 4))
    show(fs.read_bytes(path, 5))
    match fs.open(path):
        Ok(f) ->
            show(f.read_bytes(2))
            show(f.read_bytes(8))
            show(f.read_bytes(1))
            f.close()
        Err(m) -> print(m)
    created = fs.write_atomic(p.join(root, "a"), "")
    print(created, fs.read_dir(root))
    return 0
`)
	const want = `z.bin .bin True True
Ok(0)
missing
Ok(3)
Ok(2) Ok(0)
limit
4100ff4200
4100
ff4200
end
Ok(0) Ok([a, z.bin])
`
	for _, cmd := range [][]string{vm, native} {
		c := exec.Command(cmd[0], cmd[1:]...)
		c.Dir = t.TempDir()
		if out, err := c.CombinedOutput(); err != nil || strings.ReplaceAll(string(out), "\r\n", "\n") != want {
			t.Fatalf("%v: %v\n%s", cmd, err, out)
		}
	}
}
