package tests

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/verify/smt"
)

type cnfCase struct {
	name    string
	numVars int
	clauses [][]int
}

func formatDIMACS(c cnfCase) string {
	var b strings.Builder
	fmt.Fprintf(&b, "c %s\np cnf %d %d\n", c.name, c.numVars, len(c.clauses))
	for _, cl := range c.clauses {
		for _, lit := range cl {
			fmt.Fprintf(&b, "%d ", lit)
		}
		b.WriteString("0\n")
	}
	return b.String()
}

// Pigeonhole Principle PHP(pigeons, holes): pigeons = holes + 1 -> UNSAT.
func makePHP(pigeons, holes int) cnfCase {
	numVars := pigeons * holes
	var clauses [][]int
	varID := func(p, h int) int { return p*holes + h + 1 }
	for p := 0; p < pigeons; p++ {
		cl := make([]int, 0, holes)
		for h := 0; h < holes; h++ {
			cl = append(cl, varID(p, h))
		}
		clauses = append(clauses, cl)
	}
	for h := 0; h < holes; h++ {
		for p1 := 0; p1 < pigeons; p1++ {
			for p2 := p1 + 1; p2 < pigeons; p2++ {
				clauses = append(clauses, []int{-varID(p1, h), -varID(p2, h)})
			}
		}
	}
	return cnfCase{name: fmt.Sprintf("php_%d_%d", pigeons, holes), numVars: numVars, clauses: clauses}
}

// Graph k-coloring of complete graph K_n (SAT iff n <= k).
func makeCliqueColoring(n, k int) cnfCase {
	numVars := n * k
	var clauses [][]int
	varID := func(v, c int) int { return v*k + c + 1 }
	for v := 0; v < n; v++ {
		cl := make([]int, 0, k)
		for c := 0; c < k; c++ {
			cl = append(cl, varID(v, c))
		}
		clauses = append(clauses, cl)
	}
	for u := 0; u < n; u++ {
		for v := u + 1; v < n; v++ {
			for c := 0; c < k; c++ {
				clauses = append(clauses, []int{-varID(u, c), -varID(v, c)})
			}
		}
	}
	return cnfCase{name: fmt.Sprintf("k%d_%dcolor", n, k), numVars: numVars, clauses: clauses}
}

// N-Queens encoding (3-Queens UNSAT, 4-Queens SAT).
func makeNQueens(n int) cnfCase {
	numVars := n * n
	var clauses [][]int
	varID := func(r, c int) int { return r*n + c + 1 }
	for r := 0; r < n; r++ {
		cl := make([]int, 0, n)
		for c := 0; c < n; c++ {
			cl = append(cl, varID(r, c))
		}
		clauses = append(clauses, cl)
		for c1 := 0; c1 < n; c1++ {
			for c2 := c1 + 1; c2 < n; c2++ {
				clauses = append(clauses, []int{-varID(r, c1), -varID(r, c2)})
			}
		}
	}
	for c := 0; c < n; c++ {
		for r1 := 0; r1 < n; r1++ {
			for r2 := r1 + 1; r2 < n; r2++ {
				clauses = append(clauses, []int{-varID(r1, c), -varID(r2, c)})
			}
		}
	}
	for r1 := 0; r1 < n; r1++ {
		for c1 := 0; c1 < n; c1++ {
			for r2 := r1 + 1; r2 < n; r2++ {
				for c2 := 0; c2 < n; c2++ {
					dr := r2 - r1
					dc := c2 - c1
					if dc < 0 {
						dc = -dc
					}
					if dr == dc {
						clauses = append(clauses, []int{-varID(r1, c1), -varID(r2, c2)})
					}
				}
			}
		}
	}
	return cnfCase{name: fmt.Sprintf("%d_queens", n), numVars: numVars, clauses: clauses}
}

// Deterministic pseudo-random 3-SAT instances.
func makeRandom3SAT(name string, numVars, numClauses int, seed uint64) cnfCase {
	state := seed
	next := func() uint64 {
		state = state*6364136223846793005 + 1442695040888963407
		return state >> 33
	}
	clauses := make([][]int, 0, numClauses)
	for i := 0; i < numClauses; i++ {
		cl := make([]int, 0, 3)
		for k := 0; k < 3; k++ {
			v := int(next()%uint64(numVars)) + 1
			if next()%2 == 1 {
				v = -v
			}
			cl = append(cl, v)
		}
		clauses = append(clauses, cl)
	}
	return cnfCase{name: name, numVars: numVars, clauses: clauses}
}

func parseBatchOutput(t *testing.T, out string) map[string]struct {
	status string
	model  map[int]bool
} {
	t.Helper()
	res := make(map[string]struct {
		status string
		model  map[int]bool
	})
	lines := strings.Split(strings.ReplaceAll(out, "\r\n", "\n"), "\n")
	var curFile string
	for _, line := range lines {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "===FILE:") && strings.HasSuffix(line, "===") {
			curFile = strings.TrimSuffix(strings.TrimPrefix(line, "===FILE:"), "===")
			continue
		}
		if curFile == "" {
			t.Fatalf("unexpected output before file header: %q", line)
		}
		if line == "SAT" || line == "UNSAT" || line == "UNKNOWN" {
			entry := res[curFile]
			entry.status = line
			res[curFile] = entry
		} else if strings.HasPrefix(line, "v ") {
			m := make(map[int]bool)
			for _, tok := range strings.Fields(line[2:]) {
				v, err := strconv.Atoi(tok)
				if err != nil {
					t.Fatalf("invalid model literal %q in %s: %v", tok, curFile, err)
				}
				if v == 0 {
					break
				}
				if v > 0 {
					m[v] = true
				} else {
					m[-v] = false
				}
			}
			entry := res[curFile]
			entry.model = m
			res[curFile] = entry
		} else {
			t.Fatalf("unexpected solver output line for %s: %q", curFile, line)
		}
	}
	return res
}

func checkModelSatisfies(t *testing.T, label string, c cnfCase, model map[int]bool) {
	t.Helper()
	for ci, cl := range c.clauses {
		sat := false
		for _, lit := range cl {
			v := lit
			want := true
			if v < 0 {
				v = -v
				want = false
			}
			if val, ok := model[v]; ok && val == want {
				sat = true
				break
			}
		}
		if !sat {
			t.Fatalf("%s: SAT model fails clause #%d (%v)", label, ci, cl)
		}
	}
}

func TestSelfhostSatVerificationAndDifferentialParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	satSrc := "../selfhost/sat.anm"

	// 1. Formal verification gate: 0 failed, 0 unknown + Petri sound/1-safe/L4-live.
	chkOut, err := exec.Command(animaBin, "check", "--explain", satSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima check failed on %s: %v\n%s", satSrc, err, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "FORMAL VERIFICATION KERNELS PASSED") {
		t.Fatalf("missing pass banner on %s:\n%s", satSrc, string(chkOut))
	}
	if !strings.Contains(string(chkOut), "0 failed, 0 unknown") {
		t.Fatalf("expected 0 failed, 0 unknown on %s:\n%s", satSrc, string(chkOut))
	}

	// 2. Build native binary of selfhost/sat.anm.
	nativeBin := filepath.Join(tmp, "selfhost_sat")
	if runtime.GOOS == "windows" {
		nativeBin += ".exe"
	}
	bldOut, err := exec.Command(animaBin, "build", "-o", nativeBin, satSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("anima build failed on %s: %v\n%s", satSrc, err, string(bldOut))
	}

	// 3. Built-in self-test must pass identically on VM and Native backends.
	vmSelf, err := exec.Command(animaBin, "run", satSrc).CombinedOutput()
	if err != nil {
		t.Fatalf("VM self_test failed: %v\n%s", err, string(vmSelf))
	}
	natSelf, err := exec.Command(nativeBin).CombinedOutput()
	if err != nil {
		t.Fatalf("Native self_test failed: %v\n%s", err, string(natSelf))
	}
	if string(vmSelf) != string(natSelf) || !strings.Contains(string(natSelf), "selfhost_sat self_test PASS") {
		t.Fatalf("self_test mismatch:\nVM:\n%s\nNative:\n%s", string(vmSelf), string(natSelf))
	}

	// 4. Differential benchmark suite vs internal/verify/smt.SolveCNF on BOTH Native and VM.
	cases := []cnfCase{
		{name: "empty_formula", numVars: 0, clauses: nil},
		{name: "no_clauses", numVars: 3, clauses: nil},
		{name: "empty_clause", numVars: 2, clauses: [][]int{{}}},
		{name: "duplicate_lits_sat", numVars: 2, clauses: [][]int{{1, 1}, {-1, 2, 2}}},
		{name: "duplicate_lits_unsat", numVars: 1, clauses: [][]int{{1, 1}, {-1, -1}}},
		{name: "tautology_sat", numVars: 2, clauses: [][]int{{1, -1}, {-2, 2}, {1, 2}}},
		{name: "unit_chain_sat", numVars: 5, clauses: [][]int{{1}, {-1, 2}, {-2, 3}, {-3, 4}, {-4, 5}}},
		{name: "unit_chain_unsat", numVars: 4, clauses: [][]int{{1}, {-1, 2}, {-2, 3}, {-3, 4}, {-4}}},
		{name: "two_sat_sat", numVars: 4, clauses: [][]int{{1, 2}, {-1, 3}, {-2, 4}, {-3, -4}}},
		{name: "two_sat_unsat", numVars: 2, clauses: [][]int{{1, 2}, {1, -2}, {-1, 2}, {-1, -2}}},
		{name: "xor_chain_sat", numVars: 4, clauses: [][]int{
			{1, 2}, {-1, -2}, {2, 3}, {-2, -3}, {3, 4}, {-3, -4}, {1},
		}},
		{name: "xor_chain_unsat", numVars: 3, clauses: [][]int{
			{1, 2}, {-1, -2}, {2, 3}, {-2, -3}, {3, 1}, {-3, -1},
		}},
		makePHP(3, 2),
		makePHP(4, 3),
		makeCliqueColoring(3, 3),
		makeCliqueColoring(4, 3),
		makeNQueens(3),
		makeNQueens(4),
		makeRandom3SAT("rand3sat_10_42_s1", 10, 42, 101),
		makeRandom3SAT("rand3sat_10_42_s2", 10, 42, 202),
		makeRandom3SAT("rand3sat_12_52_s3", 12, 52, 303),
		makeRandom3SAT("rand3sat_12_52_s4", 12, 52, 404),
		makeRandom3SAT("rand3sat_14_60_s5", 14, 60, 505),
	}

	paths := make([]string, 0, len(cases))
	caseByPath := make(map[string]cnfCase, len(cases))
	goSatByPath := make(map[string]bool, len(cases))

	for _, c := range cases {
		p := filepath.Join(tmp, c.name+".cnf")
		if err := os.WriteFile(p, []byte(formatDIMACS(c)), 0o644); err != nil {
			t.Fatalf("write %s: %v", p, err)
		}
		paths = append(paths, p)
		caseByPath[p] = c
		sat, _ := smt.SolveCNF(c.numVars, c.clauses)
		goSatByPath[p] = sat
	}

	natArgs := append([]string{"solve-many"}, paths...)
	natOut, err := exec.Command(nativeBin, natArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("Native selfhost sat failed: %v\n%s", err, string(natOut))
	}
	natRes := parseBatchOutput(t, string(natOut))

	vmArgs := append([]string{"run", satSrc, "--", "solve-many"}, paths...)
	vmOut, err := exec.Command(animaBin, vmArgs...).CombinedOutput()
	if err != nil {
		t.Fatalf("VM selfhost sat failed: %v\n%s", err, string(vmOut))
	}
	vmRes := parseBatchOutput(t, string(vmOut))

	for _, p := range paths {
		c := caseByPath[p]
		wantStatus := "UNSAT"
		if goSatByPath[p] {
			wantStatus = "SAT"
		}
		nr, ok := natRes[p]
		if !ok {
			t.Fatalf("Native output missing result for %s", c.name)
		}
		vr, ok := vmRes[p]
		if !ok {
			t.Fatalf("VM output missing result for %s", c.name)
		}
		if nr.status != wantStatus {
			t.Fatalf("Native mismatch on %s: Go smt.SolveCNF=%s, Native=%s", c.name, wantStatus, nr.status)
		}
		if vr.status != wantStatus {
			t.Fatalf("VM mismatch on %s: Go smt.SolveCNF=%s, VM=%s", c.name, wantStatus, vr.status)
		}
		if wantStatus == "SAT" {
			checkModelSatisfies(t, c.name+" (Native)", c, nr.model)
			checkModelSatisfies(t, c.name+" (VM)", c, vr.model)
		}
	}

	// 5. Valid comment line without space after 'c' must be accepted.
	noSpaceComment := filepath.Join(tmp, "comment_nospace.cnf")
	if err := os.WriteFile(noSpaceComment, []byte("ccomment without space\np cnf 2 1\n1 2 0\n"), 0o644); err != nil {
		t.Fatalf("write comment_nospace.cnf: %v", err)
	}
	if out, err := exec.Command(nativeBin, "solve", noSpaceComment).CombinedOutput(); err != nil || !strings.HasPrefix(string(out), "SAT") {
		t.Fatalf("Native selfhost sat failed on no-space comment: %v\n%s", err, string(out))
	}
	if out, err := exec.Command(animaBin, "run", satSrc, "--", "solve", noSpaceComment).CombinedOutput(); err != nil || !strings.HasPrefix(string(out), "SAT") {
		t.Fatalf("VM selfhost sat failed on no-space comment: %v\n%s", err, string(out))
	}

	// 6. Malformed DIMACS inputs must be rejected cleanly on both backends.
	badInputs := []struct {
		name string
		src  string
	}{
		{"empty_file", ""},
		{"bad_header", "x cnf 2 1\n1 0\n"},
		{"joined_pcnf", "pcnf 2 1\n1 0\n"},
		{"joined_cnf1", "p cnf1 1\n1 0\n"},
		{"var_out_of_range", "p cnf 2 1\n3 0\n"},
		{"unterminated_clause", "p cnf 2 1\n1 2\n"},
		{"truncated_clauses", "p cnf 2 2\n1 0\n"},
		{"extra_clauses", "p cnf 2 1\n1 0\n2 0\n"},
		{"midline_c_token", "p cnf 2 1\n1 0 cgarbage\n"},
		{"non_int_token", "p cnf 2 1\n1 foo 0\n"},
	}
	for _, tc := range badInputs {
		bp := filepath.Join(tmp, tc.name+".cnf")
		if err := os.WriteFile(bp, []byte(tc.src), 0o644); err != nil {
			t.Fatalf("write bad cnf %s: %v", tc.name, err)
		}
		if out, err := exec.Command(nativeBin, "solve", bp).CombinedOutput(); err == nil {
			t.Fatalf("Native selfhost sat unexpectedly accepted malformed %s:\n%s", tc.name, string(out))
		}
		if out, err := exec.Command(animaBin, "run", satSrc, "--", "solve", bp).CombinedOutput(); err == nil {
			t.Fatalf("VM selfhost sat unexpectedly accepted malformed %s:\n%s", tc.name, string(out))
		}
	}

	// 7. Fileless solve / solve-many commands must fail instead of running self_test.
	for _, cmdName := range []string{"solve", "solve-many"} {
		if out, err := exec.Command(nativeBin, cmdName).CombinedOutput(); err == nil {
			t.Fatalf("Native selfhost sat unexpectedly succeeded for fileless %s:\n%s", cmdName, string(out))
		}
		if out, err := exec.Command(animaBin, "run", satSrc, "--", cmdName).CombinedOutput(); err == nil {
			t.Fatalf("VM selfhost sat unexpectedly succeeded for fileless %s:\n%s", cmdName, string(out))
		}
	}
}
