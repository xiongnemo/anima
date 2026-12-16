package docgen

import (
	"strings"
	"testing"
)

func TestParameterModes(t *testing.T) {
	doc, err := BuildModuleDoc("test.anm", "def update(mut xs: list[int], own file: fs.File):\n    file.close()\n")
	if err != nil {
		t.Fatal(err)
	}
	if got := doc.Items[0].Signature; got != "def update(mut xs: list[int], own file: fs.File) -> void" {
		t.Fatal(got)
	}
}

func TestExtractModuleAndItemDocs(t *testing.T) {
	src := `##! Bank account module.
##!
##! Demonstrates SPARK balance invariants.

### ============================
### Decorative banner (ignored)
### ============================

## A user bank account.
entity Account:
    ## Current balance in cents.
    balance: int[0..1_000_000]

# Plain comment (ignored)
def helper() -> int:
    return 1

## Withdraw ` + "`amount`" + ` from ` + "`acc`" + `.
##
## - Rejects overdrafts at compile time.
def withdraw(acc: Account, amount: int) -> int:
    requires: amount > 0
    requires: amount <= acc.balance
    ensures: result == acc.balance - amount
    return acc.balance - amount
`
	idx := Extract(src)
	wantMod := "Bank account module.\n\nDemonstrates SPARK balance invariants."
	if idx.ModuleDoc != wantMod {
		t.Fatalf("ModuleDoc = %q, want %q", idx.ModuleDoc, wantMod)
	}

	mod, err := BuildModuleDoc("bank.anm", src)
	if err != nil {
		t.Fatalf("BuildModuleDoc failed: %v", err)
	}
	if mod.ModuleDoc != wantMod {
		t.Fatalf("mod.ModuleDoc = %q, want %q", mod.ModuleDoc, wantMod)
	}
	if len(mod.Items) != 3 {
		t.Fatalf("got %d items, want 3", len(mod.Items))
	}

	// Account entity + balance field doc
	acc := mod.Items[0]
	if acc.Name != "Account" || acc.Doc != "A user bank account." {
		t.Fatalf("unexpected Account item: %+v", acc)
	}
	if len(acc.Members) != 1 || acc.Members[0].Doc != "Current balance in cents." {
		t.Fatalf("unexpected Account members: %+v", acc.Members)
	}

	// helper has plain `#` comment, NOT `##`
	if mod.Items[1].Name != "helper" || mod.Items[1].Doc != "" {
		t.Fatalf("plain comment should not attach as doc: %+v", mod.Items[1])
	}

	// withdraw doc + contracts
	wd := mod.Items[2]
	if !strings.Contains(wd.Doc, "Withdraw `amount` from `acc`.") || !strings.Contains(wd.Doc, "- Rejects overdrafts") {
		t.Fatalf("unexpected withdraw doc: %q", wd.Doc)
	}
	if len(wd.Contracts) != 2 {
		t.Fatalf("expected 2 contract summaries, got %+v", wd.Contracts)
	}

	md := RenderMarkdown(mod)
	for _, want := range []string{
		"# Module `bank`",
		"Bank account module.",
		"## Entities",
		"### `Account`",
		"Current balance in cents.",
		"## Functions",
		"### `withdraw`",
		"**Verification:** 2 precondition(s) (`requires`), 1 postcondition(s) (`ensures`)",
	} {
		if !strings.Contains(md, want) {
			t.Errorf("rendered markdown missing %q:\n%s", want, md)
		}
	}
}

func TestDocCommentIndentAndBlankLineIsolation(t *testing.T) {
	src := `## Detached doc (blank line below)

def a() -> int:
    return 1

entity Box:
    ## Field doc
    x: int
    ## Stray indented doc at end of entity
def b() -> int:
    return 2
`
	mod, err := BuildModuleDoc("iso.anm", src)
	if err != nil {
		t.Fatalf("BuildModuleDoc failed: %v", err)
	}
	for _, it := range mod.Items {
		if (it.Name == "a" || it.Name == "b") && it.Doc != "" {
			t.Errorf("item %s should have empty doc, got %q", it.Name, it.Doc)
		}
	}
}

func TestInlineVariantsDoNotInheritTypeDoc(t *testing.T) {
	src := "## A geometric shape.\ntype Shape = Circle | Dot\n"
	mod, err := BuildModuleDoc("shape.anm", src)
	if err != nil {
		t.Fatalf("BuildModuleDoc failed: %v", err)
	}
	if len(mod.Items) != 1 {
		t.Fatalf("expected 1 item, got %d", len(mod.Items))
	}
	if mod.Items[0].Doc != "A geometric shape." {
		t.Fatalf("expected type doc, got %q", mod.Items[0].Doc)
	}
	for _, m := range mod.Items[0].Members {
		if m.Doc != "" {
			t.Fatalf("inline variant %s must not inherit parent type doc, got %q", m.Name, m.Doc)
		}
	}
}
