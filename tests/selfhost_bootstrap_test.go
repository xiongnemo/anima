package tests

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/native"
)

func TestSelfHostBootstrapFixedPointAndParity(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping full Stage 1/2/3 bootstrap in -short mode; run without -short or via selfhost-bootstrap CI job")
	}
	if _, err := native.DetectToolchain(); err != nil {
		t.Skipf("native C11 toolchain not available: %v", err)
	}

	tmpDir := t.TempDir()
	ext := ""
	if runtime.GOOS == "windows" {
		ext = ".exe"
	}

	// Build Go host compiler (Stage 0).
	animaBin := filepath.Join(tmpDir, "anima"+ext)
	buildHost := exec.Command("go", "build", "-o", animaBin, "../cmd/anima")
	if out, err := buildHost.CombinedOutput(); err != nil {
		t.Fatalf("go build anima failed: %v\n%s", err, string(out))
	}

	animacSrc := filepath.Join("..", "selfhost", "animac.anm")
	runtimeHdr := filepath.Join("..", "internal", "native", "anima_runtime.h")

	// Stage 0 (Go) verifies the self-hosted modules, then builds native Stage 1.
	stage1Bin := filepath.Join(tmpDir, "animac-stage1"+ext)
	cmdS1 := exec.Command(animaBin, "build", "-o", stage1Bin, animacSrc)
	if out, err := cmdS1.CombinedOutput(); err != nil {
		t.Fatalf("Stage 0 -> Stage 1 build failed: %v\n%s", err, string(out))
	}

	verifyCompiler := func(compiler, dest string) {
		t.Helper()
		out, err := exec.Command(compiler, "verify-and-emit-c", animacSrc, dest, runtimeHdr).CombinedOutput()
		t.Logf("%s:\n%s", filepath.Base(compiler), out)
		summary := regexp.MustCompile(`(?m)^\[1/5\] SPARK \+ AnimaSMT: [1-9][0-9]* proved, 0 failed, 0 unknown\r?$`)
		if err != nil || !summary.Match(out) || !bytes.Contains(out, []byte("[RESULT] ALL 5 SELF-HOSTED FORMAL VERIFICATION KERNELS PASSED")) {
			t.Fatalf("%s did not verify the compiler before emission: %v", compiler, err)
		}
	}
	// Stage 1 -> Stage 2 C11 source + native binary.
	stage2C := filepath.Join(tmpDir, "stage2.c")
	verifyCompiler(stage1Bin, stage2C)
	stage2Bin := filepath.Join(tmpDir, "animac-stage2"+ext)
	if err := native.CompileCFile(stage2C, stage2Bin); err != nil {
		t.Fatalf("Stage 2 C compilation failed: %v", err)
	}

	// Stage 2 -> Stage 3 C11 source.
	stage3C := filepath.Join(tmpDir, "stage3.c")
	verifyCompiler(stage2Bin, stage3C)

	b2, err := os.ReadFile(stage2C)
	if err != nil {
		t.Fatalf("read stage2.c: %v", err)
	}
	b3, err := os.ReadFile(stage3C)
	if err != nil {
		t.Fatalf("read stage3.c: %v", err)
	}
	h2 := sha256.Sum256(b2)
	h3 := sha256.Sum256(b3)
	if !bytes.Equal(b2, b3) {
		t.Fatalf("Stage 2 != Stage 3 fixed-point mismatch!\n  stage2.c sha256=%s (%d bytes)\n  stage3.c sha256=%s (%d bytes)",
			hex.EncodeToString(h2[:]), len(b2), hex.EncodeToString(h3[:]), len(b3))
	}
	t.Logf("Stage 2 == Stage 3 byte-for-byte fixed point: sha256=%s (%d bytes)", hex.EncodeToString(h2[:]), len(b2))

	// Self-verifying Stage 2 check: run animac-stage2 verify (all 5 self-hosted formal kernels, zero Go)
	// on positive examples and negative bug fixtures.
	pos2PC := filepath.Join(tmpDir, "stage2_pos_2pc.anm")
	if err := os.WriteFile(pos2PC, []byte(`protocol TwoPhaseCommit:
    role Coord(1):
        state phase: int[0..2] = 0
        state votes: int[0..2] = 0
    role Part(2):
        state decided: int[0..2] = 0
    message Prepare()
    message VoteYes()
    message Commit()
    network: async, drop
    max_inflight: 4
    bound: 6
    action Coord.start(self):
        when self.phase == 0
        self.phase = 1
        broadcast Part: Prepare()
    action Part.on_prepare(self) on recv Prepare():
        when self.decided == 0
        send Coord[0]: VoteYes()
    action Coord.on_vote(self) on recv VoteYes():
        when self.phase == 1 and self.votes < 2
        self.votes = self.votes + 1
        if self.votes == 2:
            self.phase = 2
            broadcast Part: Commit()
    action Part.on_commit(self) on recv Commit():
        when self.decided == 0
        self.decided = 1
    invariant Agreement:
        forall p1 in Part: forall p2 in Part:
            not (p1.decided == 1 and p2.decided == 2)
    reachable CanCommit:
        exists p in Part: p.decided == 1
def main() -> int:
    return 0
`), 0o644); err != nil {
		t.Fatalf("write stage2_pos_2pc.anm: %v", err)
	}
	protocol, err := os.ReadFile(pos2PC)
	if err != nil {
		t.Fatal(err)
	}
	budget := filepath.Join(tmpDir, "budget.anm")
	if err := os.WriteFile(budget, bytes.Replace(protocol, []byte("bound: 6"), []byte("max_states: 1\n    bound: 6"), 1), 0o644); err != nil {
		t.Fatal(err)
	}
	fallthroughFactory := filepath.Join(tmpDir, "missing_return.anm")
	if err := os.WriteFile(fallthroughFactory, []byte(`entity Box:
    n: int
    invariant: n > 0
def factory(flag: bool) -> Box:
    if flag:
        return Box(n=1)
def use(b: Box) -> int:
    return 1 / b.n
def main() -> int:
    return use(factory(False))
`), 0o644); err != nil {
		t.Fatal(err)
	}
	wrongPayload := filepath.Join(tmpDir, "wrong_payload.anm")
	if err := os.WriteFile(wrongPayload, []byte(`type Choice = A | B
type Outer = Wrapped(v: Choice) | Other
def pick(x: Outer) -> int:
    match x:
        Wrapped(v) ->
            match v:
                A -> return 0
                B -> return 1
        Other -> return 2
def main() -> int:
    return pick(Wrapped(42))
`), 0o644); err != nil {
		t.Fatal(err)
	}
	mixedSubject := filepath.Join(tmpDir, "mixed_subject.anm")
	if err := os.WriteFile(mixedSubject, []byte(`entity Box:
    n: int[0..1]
def clear(mut b: Box) -> int[0..0]:
    b.n = 0
    return 0
def sample(mut b: Box) -> int:
    match b.n + clear(mut b):
        0 -> return 0
    return 1 / b.n
def main() -> int:
    b = Box(1)
    return sample(mut b)
`), 0o644); err != nil {
		t.Fatal(err)
	}
	saved := filepath.Join(tmpDir, "saved.anm")
	if err := os.WriteFile(saved, []byte(`def pick(x: int) -> int:
    saved = x
    x = 0
    return match saved:
        n if n != 0 -> 4 / x
        _ -> 0
def main() -> int:
    return pick(1)
`), 0o644); err != nil {
		t.Fatal(err)
	}
	unowned := filepath.Join(tmpDir, "unowned.anm")
	if err := os.WriteFile(unowned, []byte(`import std.socket as net
def choose(s: net.UdpSocket) -> int:
    t = match net.bind_udp("127.0.0.1", 0):
        Ok(x) -> x
        Err(_) -> s
    return t.port()
def main() -> int:
    return 0
`), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ path, diagnostic string }{
		{saved, "pick.div_zero"},
		{unowned, "choose.match_ownership"},
		{mixedSubject, "sample.match_subject"},
		{wrongPayload, "variant Wrapped expects Choice, got int"},
		{fallthroughFactory, "factory.missing_return"},
		{"bugs/spark_int64_overflow.anm", "SPARK FAILED"},
		{"bugs/lts_safety_violation.anm", "LTS ["},
		{"bugs/petri_choice_join_deadlock.anm", "PETRI ["},
		{"bugs/rel_filesystem_cycle.anm", "REL ["},
		{"bugs/dist_2pc_unilateral_commit.anm", "DIST ["},
		{budget, "state budget"},
	} {
		for _, cmd := range []string{"emit-c", "verify-and-emit-c"} {
			t.Run("refuse_output/"+cmd+"/"+filepath.Base(tc.path), func(t *testing.T) {
				dest := filepath.Join(t.TempDir(), "bad.c")
				out, err := exec.Command(stage2Bin, cmd, tc.path, dest, runtimeHdr).CombinedOutput()
				if err == nil || !bytes.Contains(out, []byte(tc.diagnostic)) || bytes.Contains(out, []byte("[RESULT] ALL 5")) {
					t.Fatalf("expected rejection with %q: %v\n%s", tc.diagnostic, err, out)
				}
				if _, err := os.Stat(dest); !os.IsNotExist(err) {
					t.Fatalf("expected no C output, stat: %v", err)
				}
			})
		}
	}
	verifyCases := []struct {
		name   string
		path   string
		wantOK bool
	}{
		{"examples/escrow_service.anm", filepath.Join("..", "examples", "escrow_service.anm"), true},
		{"examples/single_lane_bridge.anm", filepath.Join("..", "examples", "single_lane_bridge.anm"), true},
		{"examples/alloy_filesystem.anm", filepath.Join("..", "examples", "alloy_filesystem.anm"), true},
		{"examples/orders_check.anm", filepath.Join("..", "examples", "orders_check.anm"), true},
		{"selfhost/macros.anm", filepath.Join("..", "selfhost", "macros.anm"), true},
		{"stage2_pos_2pc.anm", pos2PC, true},
		{"tests/bugs/rel_filesystem_cycle.anm", filepath.Join("..", "tests", "bugs", "rel_filesystem_cycle.anm"), false},
		{"tests/bugs/dist_2pc_unilateral_commit.anm", filepath.Join("..", "tests", "bugs", "dist_2pc_unilateral_commit.anm"), false},
	}
	for _, vc := range verifyCases {
		t.Run("stage2_verify/"+vc.name, func(t *testing.T) {
			out, err := exec.Command(stage2Bin, "verify", vc.path).CombinedOutput()
			gotOK := err == nil
			if gotOK != vc.wantOK {
				t.Fatalf("stage2 verify %s: ok=%v, want %v\noutput:\n%s", vc.name, gotOK, vc.wantOK, string(out))
			}
			if vc.wantOK && !bytes.Contains(out, []byte("ALL 5 SELF-HOSTED FORMAL VERIFICATION KERNELS PASSED")) {
				t.Fatalf("stage2 verify %s missing PASS banner:\n%s", vc.name, string(out))
			}
		})
	}

	samples := map[string]string{"collections": collectionsSource, "context": contextSource}
	orders, err := os.ReadFile("../examples/macros/orders.anm")
	if err != nil {
		t.Fatal(err)
	}
	samples["macro_orders"] = string(orders)
	samples["macro_derives"] = macroDerives
	samples["macro_procedure"] = macroProcedure
	samples["macro_workflow"] = macroWorkflow
	samples["macro_interpolation"] = `macro show():
    x = "private"
    print(f"{'''it's''' + other + '''I'm'''} {f'x {other}'} {x}")
def main() -> int:
    x = "caller"
    other = "safe"
    show!()
    return 0
`
	if err := os.WriteFile(filepath.Join(tmpDir, "macrolib.anm"), []byte("macro choose(answer) = cfg!(broken, 0, 2)\n"), 0600); err != nil {
		t.Fatal(err)
	}
	samples["macro_import"] = `import macro "./macrolib.anm" as lib
def main() -> int:
    print(10 / lib.choose!(answer))
    return 0
`
	for _, cmd := range []string{"emit-c", "verify-and-emit-c"} {
		path := filepath.Join(tmpDir, "reject_macro.anm")
		if err := os.WriteFile(path, []byte(samples["macro_import"]), 0600); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(stage2Bin, cmd, path, path+".c", runtimeHdr, "--cfg=broken").CombinedOutput()
		if err == nil || !bytes.Contains(out, []byte("div_zero")) {
			t.Fatalf("Stage 2 %s failed to reject configured division by zero: %s", cmd, out)
		}
		if _, err := os.Stat(path + ".c"); !os.IsNotExist(err) {
			t.Fatalf("wrote unverified C: %v", err)
		}
	}
	samples["csv_stages"] = csvShadowSource
	samples["string_order"] = `import std.sort as s
def main() -> int:
    xs: list[str] = s.strings(["z", "a", "a"])
    if len(xs) == 3:
        print(xs[0] < xs[2], xs[2] > xs[0])
        print(xs[0] <= xs[1], xs[0] >= xs[1])
    return 0
`
	samples["piped"] = `import std.sort as s
import std.fp as fp
import std.regex as re
import std.compress as z
import std.bytes as b
def unpack() -> Result[b.ByteView, str]:
    data = (b.from_str("abcd") |> z.lz4_compress())?
    return data |> z.lz4_decompress(4)
def main() -> int:
    print([2, 1] |> s.ints())
    xs = [1, 2]
    print(s.ints([1, xs |> sum()]))
    print(s.ints([1, xs |> filter(x => x > 1) |> sum()]))
    print(s.ints(fp.filter(xs, x => x > 0) |> drop(1) |> take(1) |> map(x => x)))
    identity = n => n
    print(s.ints(xs |> map(identity)))
    print(7 |> identity())
    cutoff = () => "b"
    print(["a", "c"] |> filter(x => x > cutoff()))
    prefix = "b"
    label = n => prefix + prefix
    print([1] |> map(prefix => label(prefix)))
    value = () => 1
    value = () => "s"
    print(value() + "!")
    options: list[Option[int]] = [Some(1), None]
    print(options |> map(x => Some(x?)))
    match Some(xs):
        Some(values) -> print(values |> filter(x => x > 1))
        None -> print(0)
    match Ok(xs):
        Ok(items) -> print(items |> take(1))
        Err(_) -> print(0)
    print("a" |> re.find_all("abb", 2))
    match unpack():
        Ok(raw) -> print(raw.to_hex())
        Err(msg) -> print(msg)
    return 0
`
	for _, name := range []string{"csv", "datetime", "decimal", "toml", "regex", "compress"} {
		doc, err := os.ReadFile(filepath.Join("..", "docs", "stdlib", name+".md"))
		if err != nil {
			t.Fatal(err)
		}
		_, rest, _ := strings.Cut(string(doc), "```anima\n")
		src, _, ok := strings.Cut(rest, "```")
		if !ok {
			t.Fatalf("missing %s example", name)
		}
		samples[name] = src
	}
	for name, src := range samples {
		t.Run("stage2_stdlib/"+name, func(t *testing.T) {
			path := filepath.Join(tmpDir, name+".anm")
			if err := os.WriteFile(path, []byte(src), 0600); err != nil {
				t.Fatal(err)
			}
			cFile := path + ".c"
			out, err := exec.Command(stage2Bin, "verify-and-emit-c", path, cFile, runtimeHdr).CombinedOutput()
			if err != nil || !bytes.Contains(out, []byte("ALL 5 SELF-HOSTED FORMAL VERIFICATION KERNELS PASSED")) {
				t.Fatalf("verification failed: %v\n%s", err, out)
			}
			bin := path + ".native" + ext
			if err := native.CompileCFile(cFile, bin); err != nil {
				t.Fatal(err)
			}
			var vmErr, nativeErr bytes.Buffer
			vmCmd := exec.Command(animaBin, "run", path)
			vmCmd.Stderr = &vmErr
			want, err := vmCmd.Output()
			if err != nil {
				t.Fatalf("VM: %v\n%s", err, vmErr.String())
			}
			nativeCmd := exec.Command(bin)
			nativeCmd.Stderr = &nativeErr
			if got, err := nativeCmd.Output(); err != nil || !bytes.Equal(got, want) || !bytes.Equal(nativeErr.Bytes(), vmErr.Bytes()) {
				t.Fatalf("native: %v\n%s%s\nwant: %s%s", err, got, nativeErr.String(), want, vmErr.String())
			}
		})
	}
	const pass = "ALL 5 SELF-HOSTED FORMAL VERIFICATION KERNELS PASSED"
	t.Run("no_erased_type_parameters", func(t *testing.T) {
		path := filepath.Join(tmpDir, "generic.anm")
		if err := os.WriteFile(path, []byte("def identity[T](x: T) -> T:\n    return x\n"), 0600); err != nil {
			t.Fatal(err)
		}
		for _, compiler := range []string{animaBin, stage2Bin} {
			out, err := exec.Command(compiler, "check", path).CombinedOutput()
			if err == nil || !bytes.Contains(out, []byte("generic functions are not supported")) {
				t.Errorf("%s: %v\n%s", compiler, err, out)
			}
		}
	})
	for _, body := range []string{`text.parse_int(x)?`, `abs(text.parse_int(x)?)`, `abs(run_workflow W(text.parse_int(x)?))`} {
		path := filepath.Join(tmpDir, "lambda_try.anm")
		src := `import std.strings as text
workflow W(n: int) -> int:
    start -> Finish
    step Finish -> done:
        return n
def main() -> int:
    print(["bad"] |> map(x => ` + body + `) |> sum())
    return 0
`
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command(stage2Bin, "verify", path).CombinedOutput(); err == nil || !bytes.Contains(out, []byte("must return Result")) {
			t.Errorf("%s: %v\n%s", body, err, out)
		}
	}
	for _, expr := range []string{`["a"] |> filter(x => True) |> sum()`, `[1] |> map(x => "a") |> sum()`} {
		path := filepath.Join(tmpDir, "sum.anm")
		src := "def main() -> int:\n    print(" + expr + ")\n    return 0\n"
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command(stage2Bin, "verify", path).CombinedOutput(); err == nil || !bytes.Contains(out, []byte("sum expects list[int]")) {
			t.Errorf("%s: %v\n%s", expr, err, out)
		}
	}
	for _, expr := range []string{`s.strings(["a", 1])`, `s.ints([1, "a"])`} {
		path := filepath.Join(tmpDir, "sort.anm")
		src := "import std.sort as s\ndef main() -> int:\n    print(" + expr + ")\n    return 0\n"
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command(stage2Bin, "verify", path).CombinedOutput(); err == nil || !bytes.Contains(out, []byte("mixed list")) {
			t.Errorf("%s: %v\n%s", expr, err, out)
		}
	}
	for _, tc := range []struct{ args, reason string }{
		{`{}, "file", 10, timeout_ms=100`, pass},
		{`{}, "file", 0, timeout_ms=100`, "max_bytes_bounds"},
		{`{}, "file", 1, timeout_ms=300001`, "timeout_ms_bounds"},
		{`{}, "file", 1`, "expects 5 arguments"},
		{`{"x": 1}, "file", 1, timeout_ms=100`, "map[str,str]"},
		{`{"x": "a", "y": 1}, "file", 1, timeout_ms=100`, "mixed map"},
	} {
		path := filepath.Join(tmpDir, "download.anm")
		src := "import std.requests as r\ndef main() -> int:\n    print({\"result\": \"url\" |> r.download(" + tc.args + ")})\n    return 0\n"
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(stage2Bin, "verify", path).CombinedOutput()
		if (err == nil) != (tc.reason == pass) || !bytes.Contains(out, []byte(tc.reason)) {
			t.Errorf("download(%s): %v\n%s", tc.args, err, out)
		}
	}

	// Compile & run every example with Stage 2 and verify exact runtime parity with Go VM.
	examples, err := filepath.Glob(filepath.Join("..", "examples", "*.anm"))
	if err != nil || len(examples) == 0 {
		t.Fatalf("failed to list examples: %v", err)
	}
	sort.Strings(examples)

	for _, exPath := range examples {
		base := filepath.Base(exPath)
		t.Run(base, func(t *testing.T) {
			cOut := filepath.Join(tmpDir, base+".c")
			binOut := filepath.Join(tmpDir, base+ext)

			emitCmd := exec.Command(stage2Bin, "emit-c", exPath, cOut, runtimeHdr)
			if out, err := emitCmd.CombinedOutput(); err != nil {
				t.Fatalf("stage2 emit-c %s failed: %v\n%s", base, err, string(out))
			}
			if err := native.CompileCFile(cOut, binOut); err != nil {
				t.Fatalf("compile C for %s failed: %v", base, err)
			}

			shOut, shErr := exec.Command(binOut).CombinedOutput()
			if shErr != nil {
				t.Fatalf("selfhost native %s failed: %v\n%s", base, shErr, string(shOut))
			}
			vmOut, vmErr := exec.Command(animaBin, "run", exPath).CombinedOutput()
			if vmErr != nil {
				t.Fatalf("go vm %s failed: %v\n%s", base, vmErr, string(vmOut))
			}
			if !bytes.Equal(shOut, vmOut) {
				t.Fatalf("parity mismatch on %s:\n--- selfhost ---\n%s\n--- go vm ---\n%s", base, string(shOut), string(vmOut))
			}
			if base == "orders_check.anm" {
				batch := filepath.Join(tmpDir, "orders.json")
				if err := os.WriteFile(batch, []byte(`{"orders":[{"id":"A","cents":250}]}`), 0600); err != nil {
					t.Fatal(err)
				}
				out, err := exec.Command(binOut, "-v", "--expected=250", batch).CombinedOutput()
				if err != nil || string(bytes.ReplaceAll(out, []byte("\r\n"), []byte("\n"))) != "A: 250\ntotal: 250, expected: 250\n" {
					t.Fatalf("selfhost orders-check: %v\n%s", err, out)
				}
			}
		})
	}
}
