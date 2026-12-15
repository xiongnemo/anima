package playground

import (
	"strings"
	"testing"
)

func TestBundledArgparse(t *testing.T) {
	src := `import std.argparse as ap
def main() -> int:
    specs = [ap.integer("count", "n", 1, "Count"), ap.positional("file", "File")]
    match ap.parse_args("demo", specs, ["-n", "5", "data"]):
        Ok(args) -> print(ap.number(args, "count"), ap.text(args, "file"))
        Err(msg) -> print(msg)
    return 0
`
	resp := Execute(Request{Action: "run", Source: src})
	if !resp.OK || resp.Stdout != "5 data\n" || resp.Kernels[0].Status != "proved" {
		t.Fatal(resp)
	}
	bad := strings.Replace(src, `return 0`, `return 1 / 0`, 1)
	if r := Execute(Request{Action: "run", Source: bad}); r.OK || r.Stdout != "" || r.Stage != "verify" {
		t.Fatal(r)
	}
}

func TestExecuteRunVerifiedProgram(t *testing.T) {
	src := `##! Verified arithmetic example.

## Safe division: caller must prove divisor != 0.
def safe_div(a: int[0..1000], b: int[1..100]) -> int:
    ensures: result >= 0
    return a / b

def main() -> int:
    print(f"42 / 6 = {safe_div(42, 6)}")
    return 0
`
	resp := Execute(Request{Action: "run", Source: src})
	if !resp.OK {
		t.Fatalf("expected OK, got stage=%s stderr=%s", resp.Stage, resp.Stderr)
	}
	if !strings.Contains(resp.Stdout, "42 / 6 = 7") {
		t.Fatalf("unexpected stdout: %q", resp.Stdout)
	}
	if len(resp.Kernels) != 5 {
		t.Fatalf("want 5 kernels: %+v", resp.Kernels)
	}
	for i, want := range []string{"proved", "not_applicable", "not_applicable", "not_applicable", "not_applicable"} {
		if resp.Kernels[i].Status != want {
			t.Errorf("want %s: %+v", want, resp.Kernels[i])
		}
	}
}

func TestExecuteFailClosedRefusesUnverifiedRun(t *testing.T) {
	src := `def bad_div(a: int, b: int) -> int:
    return a / b

def main() -> int:
    print(bad_div(10, 0))
    return 0
`
	resp := Execute(Request{Action: "run", Source: src})
	if resp.OK {
		t.Fatalf("expected verification failure, got OK with stdout=%q", resp.Stdout)
	}
	if resp.Stage != "verify" {
		t.Fatalf("expected stage=verify, got %q", resp.Stage)
	}
	if resp.Stdout != "" {
		t.Fatalf("unverified program must not execute; got stdout=%q", resp.Stdout)
	}
	if !strings.Contains(resp.Stderr, "refusing to run unverified program") {
		t.Fatalf("expected fail-closed refusal in stderr, got %q", resp.Stderr)
	}
}

func TestGuardSuggestionStillChecksCallers(t *testing.T) {
	src := "def divide(x: int) -> int:\n    return 10 / x\n\ndef main() -> int:\n    return divide(0)\n"
	resp := Execute(Request{Action: "check", Source: src})
	if len(resp.Diagnostics) == 0 || resp.Diagnostics[0].Suggestion == nil {
		t.Fatal(resp)
	}
	fix := resp.Diagnostics[0].Suggestion
	lines := strings.Split(src, "\n")
	lines[fix.Line-1] = fix.Insert + lines[fix.Line-1]
	edited := strings.Join(lines, "\n")
	bad := Execute(Request{Action: "run", Source: edited})
	if bad.OK || bad.Stdout != "" || len(bad.Diagnostics) == 0 || bad.Diagnostics[0].Code != "spark_precondition" {
		t.Fatal(bad)
	}
	good := Execute(Request{Action: "check", Source: strings.Replace(edited, "divide(0)", "divide(2)", 1)})
	if !good.OK {
		t.Fatal(good)
	}
}

func TestExecuteStdinInteractive(t *testing.T) {
	src := `import std.io as io

def main() -> int:
    match io.read_line():
        Ok(line) ->
            print(f"echo: {line}")
        Err(_) ->
            print("eof")
    return 0
`
	resp := Execute(Request{Action: "run", Source: src, Stdin: "hello playground\n"})
	if !resp.OK {
		t.Fatalf("expected OK, got stderr=%s", resp.Stderr)
	}
	if strings.TrimSpace(resp.Stdout) != "echo: hello playground" {
		t.Fatalf("unexpected stdout: %q", resp.Stdout)
	}
}

func TestExecuteFormatLintDoc(t *testing.T) {
	src := `##! Demo module.

## Greet a user.
def greet(name: str) -> str:
    return f"hi {name}"

def main() -> int:
    unused = 1
    print(greet("anima"))
    return 0
`
	fmtResp := Execute(Request{Action: "format", Source: src})
	if !fmtResp.OK || fmtResp.Formatted == "" {
		t.Fatalf("format failed: %+v", fmtResp)
	}

	lintResp := Execute(Request{Action: "lint", Source: src})
	if !lintResp.OK || len(lintResp.Diagnostics) == 0 {
		t.Fatalf("expected lint finding for unused variable, got %+v", lintResp)
	}

	docResp := Execute(Request{Action: "doc", Source: src})
	if !docResp.OK || !strings.Contains(docResp.DocMarkdown, "Demo module.") || !strings.Contains(docResp.DocMarkdown, "Greet a user.") {
		t.Fatalf("unexpected doc markdown: %q", docResp.DocMarkdown)
	}
}

func TestExecuteFiveKernelsCheck(t *testing.T) {
	src := `entity Dir:
    name: str
    rel subdirs -> 0..* Dir

model FileSystem:
    scope Dir = 3
    fact AcyclicDirs: acyclic(Dir.subdirs)
    assert NoSelfDir: forall d: Dir => d not in d.^subdirs

protocol Ping:
    role Client(1):
        state phase: int[0..1] = 0
    message Ack(r: int[0..0])
    network: async, drop
    max_inflight: 2
    bound: 3
    action Client.finish(self):
        when self.phase == 0
        self.phase = 1
    invariant ValidPhase:
        forall c in Client:
            c.phase >= 0 and c.phase <= 1
`
	resp := Execute(Request{Action: "check", Source: src})
	if !resp.OK {
		t.Fatalf("expected 5-kernel check OK, got stderr=%s", resp.Stderr)
	}
	if len(resp.Kernels) != 5 || resp.Kernels[3].Status != "bounded_pass" || resp.Kernels[4].Status != "bounded_pass" {
		t.Fatalf("expected 5 kernels, got %d", len(resp.Kernels))
	}
}

func TestExecuteNonzeroExitCode(t *testing.T) {
	src := `def main() -> int:
    print("before exit")
    return 2
`
	resp := Execute(Request{Action: "run", Source: src})
	if resp.OK {
		t.Fatalf("expected OK=false for nonzero exit code, got OK=true")
	}
	if resp.Stage != "run" {
		t.Fatalf("expected stage=run, got %q", resp.Stage)
	}
	if !strings.Contains(resp.Stdout, "before exit") {
		t.Fatalf("expected stdout to be preserved, got %q", resp.Stdout)
	}
	if !strings.Contains(resp.Stderr, "status 2") {
		t.Fatalf("expected exit status in stderr, got %q", resp.Stderr)
	}
}
