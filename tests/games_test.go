package tests

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// Each game is refused before it runs once one rule it relies on is broken:
// a chip or bounds check (SPARK), the order of play (FSP/LTS), or the return
// of a pooled token (Petri/WF-Net).
func TestE2EGamesAreRefusedWhenBroken(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	for i, c := range []struct{ file, old, new, want string }{
		// Blackjack paid 2:1 instead of 3:2: the house can go below zero.
		{"blackjack.anm", "        extra = p + half\n", "        extra = p + p\n", "def:settle.field_g.house_bounds"},
		// The dealer draws before the player stands.
		{"blackjack.anm", "        on stand -> DealerTurn\n", "        on draw -> PlayerTurn\n        on stand -> DealerTurn\n", `PROPERTY HandOrder VIOLATED (ERROR=-1): action "draw" illegal in property state "Player"`},
		// The stake is never handed back.
		{"blackjack.anm", "            release stake\n", "", "IMPROPER COMPLETION"},
		// A bet the computer's stack cannot cover.
		{"holdem.anm", "    if amt > t.bot:\n        amt = t.bot\n", "", "def:street.call_put_requires_1"},
		// The turn dealt before the flop.
		{"holdem.anm", "    state Preflop:\n", "    state Preflop:\n        on turn -> Turn\n", `PROPERTY StreetOrder VIOLATED (ERROR=-1): action "turn" illegal in property state "Pre"`},
		// The dealer button is never handed back.
		{"holdem.anm", "            release button\n", "", "IMPROPER COMPLETION"},
		// A disc dropped into a full column.
		{"connect4.anm", "    if h >= 6:\n        return -1\n", "", "def:drop.index_bounds"},
		// You move twice in a row.
		{"connect4.anm", "        on it -> YouMove:\n", "        on you -> YouMove\n        on it -> YouMove:\n", `PROPERTY Alternate VIOLATED (ERROR=-1): action "you" illegal in property state "Its"`},
		// The column lock is never handed back.
		{"connect4.anm", "            release column\n", "", "IMPROPER COMPLETION"},
	} {
		raw, err := os.ReadFile(filepath.Join("..", "examples", c.file))
		if err != nil {
			t.Fatal(err)
		}
		src := string(raw)
		if strings.Count(src, c.old) != 1 {
			t.Fatalf("case %d: %s has %q %d times", i, c.file, c.old, strings.Count(src, c.old))
		}
		path := filepath.Join(tmp, fmt.Sprintf("game_%d.anm", i))
		if err := os.WriteFile(path, []byte(strings.Replace(src, c.old, c.new, 1)), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(animaBin, "check", path).CombinedOutput()
		if err == nil || !strings.Contains(string(out), c.want) {
			t.Errorf("case %d: %s without %q is not refused with %s (err=%v):\n%s", i, c.file, c.old, c.want, err, lastLines(string(out), 12))
		}
		if out, err := exec.Command(animaBin, "run", path).CombinedOutput(); err == nil {
			t.Errorf("case %d: the broken %s ran:\n%s", i, c.file, lastLines(string(out), 12))
		}
	}
}

// Each game plays a scripted session to the same bytes on the VM and as a
// native binary, and the session reaches the expected lines.
func TestE2EGamesParity(t *testing.T) {
	cases := []struct {
		name, file, in string
		want           []string
	}{
		{"blackjack", "blackjack.anm", "help\nbet 10\nh\n50\ns\nchips\nfoo\nnul\x00\n100\nh\n",
			[]string{"bet N | N", "you: 9 6 Q = 25\n  bust", "dealer: 7 3 9 = 19\n  dealer wins", "you 440, house 1560", "unknown command: foo", "text holds a NUL", "you leave with 340 chips"}},
		{"holdem", "holdem.anm", "deal\nc\nb\nc\nc\nc\nx\nf\nchips\n\nb\nb\nb\nb\nquit\n",
			[]string{"you hold Tc 7d", "board: Kh 8h 8c 6d 4c", "type c or f", "you fold", "you 930, computer 1070", "you win 260 with a flush", "you leave with 1060 chips"}},
		{"connect4-win", "connect4.anm", "x\n7\n5\n4\n6\n4\n5\n5\n2\n3\n",
			[]string{"type a column 1-7", "computer plays 4", "You win!"}},
		{"connect4-full", "connect4.anm", "4\n4\n4\n4\nquit\n",
			[]string{"that column is full"}},
	}
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			src := filepath.Join("..", "examples", c.file)
			nativeBin := filepath.Join(tmp, c.name)
			if out, err := exec.Command(animaBin, "build", "-o", nativeBin, src).CombinedOutput(); err != nil {
				t.Fatalf("anima build failed: %v\n%s", err, out)
			}
			outs := map[string]string{}
			for name, cmd := range map[string]*exec.Cmd{"VM": exec.Command(animaBin, "run", src), "native": exec.Command(nativeBin)} {
				cmd.Stdin = strings.NewReader(c.in)
				var out bytes.Buffer
				cmd.Stdout = &out
				cmd.Stderr = &out
				if err := cmd.Run(); err != nil {
					t.Fatalf("%s: %v\n%s", name, err, out.String())
				}
				outs[name] = out.String()
			}
			if outs["VM"] != outs["native"] {
				t.Fatalf("VM and native differ:\nVM:\n%s\nnative:\n%s", outs["VM"], outs["native"])
			}
			for _, w := range c.want {
				if !strings.Contains(outs["VM"], w) {
					t.Errorf("output lacks %q:\n%s", w, outs["VM"])
				}
			}
		})
	}
}
