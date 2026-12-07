package format

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFormatCanonicalRules(t *testing.T) {
	in := "\n\n# leading comment\ndef add( a: int[0..10],b: int[0..10] )->int:   \r\n  # inner comment\r\n  return a + b  # keep   spaces   inside comment\r\n\r\n\r\n\r\ndef main()->int:\r\n\tx = [1,2,3] |> map((v)=>v+1) |> sum()\r\n\tprint(f\"hello,   world -> {x}\")\r\n\treturn 0\r\n\r\n"
	want := "# leading comment\ndef add(a: int[0..10], b: int[0..10]) -> int:\n    # inner comment\n    return a + b  # keep   spaces   inside comment\n\ndef main() -> int:\n    x = [1, 2, 3] |> map((v) => v+1) |> sum()\n    print(f\"hello,   world -> {x}\")\n    return 0\n"

	got, err := Format("sample.anm", in)
	if err != nil {
		t.Fatalf("Format failed: %v", err)
	}
	if got != want {
		t.Fatalf("Format mismatch:\n--- got ---\n%s\n--- want ---\n%s", got, want)
	}

	// Idempotent check
	got2, err := Format("sample.anm", got)
	if err != nil {
		t.Fatalf("second Format failed: %v", err)
	}
	if got2 != got {
		t.Fatalf("Format is not idempotent:\n--- 1st ---\n%s\n--- 2nd ---\n%s", got, got2)
	}
}

func TestFormatRejectsInvalidSyntax(t *testing.T) {
	_, err := Format("broken.anm", "def main( -> int:\n    return 0\n")
	if err == nil || !strings.Contains(err.Error(), "cannot format invalid") {
		t.Fatalf("expected invalid syntax error, got: %v", err)
	}
}

func TestFormatEmptyInput(t *testing.T) {
	got, err := Format("empty.anm", "   \n\t\n")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "" {
		t.Fatalf("expected empty output, got %q", got)
	}
}

func TestFormatAllExamplesAndSelfhostIdempotent(t *testing.T) {
	var files []string
	for _, pat := range []string{"../../examples/*.anm", "../../selfhost/*.anm"} {
		matches, err := filepath.Glob(pat)
		if err != nil {
			t.Fatalf("Glob(%s): %v", pat, err)
		}
		files = append(files, matches...)
	}
	if len(files) < 20 {
		t.Fatalf("expected at least 20 .anm files, got %d", len(files))
	}
	for _, f := range files {
		raw, err := os.ReadFile(f)
		if err != nil {
			t.Fatalf("ReadFile(%s): %v", f, err)
		}
		once, err := Format(f, string(raw))
		if err != nil {
			t.Fatalf("Format(%s) failed: %v", f, err)
		}
		twice, err := Format(f, once)
		if err != nil {
			t.Fatalf("second Format(%s) failed: %v", f, err)
		}
		if once != twice {
			t.Fatalf("Format(%s) is not idempotent", f)
		}
	}
}

func TestFormatMultilineStringPreserved(t *testing.T) {
	src := `def main() -> int:
    msg = """
        # not a comment
        a  ->  b

        done
        """
    return 0
`
	got, err := Format("ml.anm", src)
	if err != nil {
		t.Fatalf("Format failed: %v", err)
	}
	if got != src {
		t.Fatalf("multiline string altered by formatter:\ngot:\n%s\nwant:\n%s", got, src)
	}

	// Opening line of a multiline string ending with literal trailing spaces must format cleanly.
	withTrailingSpaces := "def main() -> int:\n    msg = \"\"\"hello   \n    world\n    \"\"\"\n    return 0\n"
	got2, err := Format("ml_trail.anm", withTrailingSpaces)
	if err != nil {
		t.Fatalf("Format failed on multiline string with opening-line trailing spaces: %v", err)
	}
	if got2 != withTrailingSpaces {
		t.Fatalf("opening-line trailing spaces altered:\ngot:\n%q\nwant:\n%q", got2, withTrailingSpaces)
	}
}
