package tests

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/native"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
)

type selfhostWFRes struct {
	name     string
	places   int
	trans    int
	markings int
	bounded  bool
	oneSafe  bool
	proper   bool
	option   bool
	noDead   bool
	sound    bool
	l4       bool
	errs     int
}

type selfhostSysRes struct {
	name         string
	states       int
	deadlockFree bool
	safety       bool
	progress     bool
	ltl          bool
	ok           bool
	errs         int
}

func parseKV(fields []string) map[string]string {
	m := map[string]string{}
	for _, f := range fields {
		if k, v, ok := strings.Cut(f, "="); ok {
			m[k] = v
		}
	}
	return m
}

func parseSelfhostPetriOutput(out string) (bool, map[string]selfhostWFRes, error) {
	okVal := false
	seenSummary := false
	wfs := map[string]selfhostWFRes{}
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "PETRI_SUMMARY ") {
			kv := parseKV(strings.Fields(line)[1:])
			okVal = kv["ok"] == "true"
			seenSummary = true
		} else if strings.HasPrefix(line, "WF ") {
			fs := strings.Fields(line)
			if len(fs) < 3 {
				continue
			}
			kv := parseKV(fs[2:])
			places, _ := strconv.Atoi(kv["places"])
			trans, _ := strconv.Atoi(kv["trans"])
			markings, _ := strconv.Atoi(kv["markings"])
			errs, _ := strconv.Atoi(kv["errs"])
			wfs[fs[1]] = selfhostWFRes{
				name:     fs[1],
				places:   places,
				trans:    trans,
				markings: markings,
				bounded:  kv["bounded"] == "true",
				oneSafe:  kv["one_safe"] == "true",
				proper:   kv["proper"] == "true",
				option:   kv["option"] == "true",
				noDead:   kv["no_dead"] == "true",
				sound:    kv["sound"] == "true",
				l4:       kv["l4"] == "true",
				errs:     errs,
			}
		} else if strings.HasPrefix(line, "READ_ERR ") || strings.HasPrefix(line, "LEX_ERR ") || strings.HasPrefix(line, "PARSE_ERR ") {
			return false, nil, fmt.Errorf("selfhost cli error: %s", line)
		}
	}
	if !seenSummary {
		return false, nil, fmt.Errorf("missing PETRI_SUMMARY in output:\n%s", out)
	}
	return okVal, wfs, nil
}

func parseSelfhostLTSOutput(out string) (bool, map[string]selfhostSysRes, error) {
	okVal := false
	seenSummary := false
	syss := map[string]selfhostSysRes{}
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "LTS_SUMMARY ") {
			kv := parseKV(strings.Fields(line)[1:])
			okVal = kv["ok"] == "true"
			seenSummary = true
		} else if strings.HasPrefix(line, "SYS ") {
			fs := strings.Fields(line)
			if len(fs) < 3 {
				continue
			}
			kv := parseKV(fs[2:])
			states, _ := strconv.Atoi(kv["states"])
			errs, _ := strconv.Atoi(kv["errs"])
			syss[fs[1]] = selfhostSysRes{
				name:         fs[1],
				states:       states,
				deadlockFree: kv["deadlock_free"] == "true",
				safety:       kv["safety"] == "true",
				progress:     kv["progress"] == "true",
				ltl:          kv["ltl"] == "true",
				ok:           kv["ok"] == "true",
				errs:         errs,
			}
		} else if strings.HasPrefix(line, "READ_ERR ") || strings.HasPrefix(line, "LEX_ERR ") || strings.HasPrefix(line, "PARSE_ERR ") {
			return false, nil, fmt.Errorf("selfhost cli error: %s", line)
		}
	}
	if !seenSummary {
		return false, nil, fmt.Errorf("missing LTS_SUMMARY in output:\n%s", out)
	}
	return okVal, syss, nil
}

func checkPetriParity(t *testing.T, cliBin, label, path string, wantOK bool) {
	t.Helper()
	prog, err := loader.Load(path)
	if err != nil {
		t.Fatalf("%s: go loader.Load: %v", label, err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("%s: go sema.Check: %v", label, err)
	}
	goRep := petri.Verify(info)
	goOK := len(goRep.Errors()) == 0
	if goOK != wantOK {
		t.Fatalf("%s: Go petri ok=%v, want %v (errors=%v)", label, goOK, wantOK, goRep.Errors())
	}

	out, _ := exec.Command(cliBin, "--petri", path).CombinedOutput()
	shOK, shWFs, perr := parseSelfhostPetriOutput(string(out))
	if perr != nil {
		t.Fatalf("%s: parse selfhost petri output: %v\nraw:\n%s", label, perr, string(out))
	}
	if shOK != goOK {
		t.Fatalf("%s: Petri ok mismatch: selfhost=%v vs go=%v\nselfhost output:\n%s\ngo errors: %v",
			label, shOK, goOK, string(out), goRep.Errors())
	}
	if len(shWFs) != len(goRep.Workflows) {
		t.Fatalf("%s: workflow count mismatch: selfhost=%d vs go=%d", label, len(shWFs), len(goRep.Workflows))
	}
	for _, gw := range goRep.Workflows {
		sw, ok := shWFs[gw.Name]
		if !ok {
			t.Fatalf("%s: missing workflow %s in selfhost output", label, gw.Name)
		}
		if sw.places != gw.Places || sw.trans != gw.Transitions || sw.markings != gw.ReachableMarkings ||
			sw.bounded != gw.Bounded || sw.oneSafe != gw.OneSafe ||
			sw.proper != gw.ProperCompletion || sw.option != gw.OptionToComplete ||
			sw.noDead != gw.NoDeadTransitions || sw.sound != gw.Sound ||
			sw.l4 != gw.ShortCircuitL4 {
			t.Fatalf("%s/%s: Petri property mismatch:\n  selfhost: %+v\n  go:       places=%d trans=%d markings=%d bounded=%v oneSafe=%v proper=%v option=%v noDead=%v sound=%v l4=%v",
				label, gw.Name, sw, gw.Places, gw.Transitions, gw.ReachableMarkings,
				gw.Bounded, gw.OneSafe, gw.ProperCompletion, gw.OptionToComplete,
				gw.NoDeadTransitions, gw.Sound, gw.ShortCircuitL4)
		}
	}
}

func checkLTSParity(t *testing.T, cliBin, label, path string, wantOK bool) {
	t.Helper()
	prog, err := loader.Load(path)
	if err != nil {
		t.Fatalf("%s: go loader.Load: %v", label, err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("%s: go sema.Check: %v", label, err)
	}
	goRep := lts.Verify(info)
	goOK := len(goRep.Errors()) == 0
	if goOK != wantOK {
		t.Fatalf("%s: Go LTS ok=%v, want %v (errors=%v)", label, goOK, wantOK, goRep.Errors())
	}

	out, _ := exec.Command(cliBin, "--lts", path).CombinedOutput()
	shOK, shSyss, perr := parseSelfhostLTSOutput(string(out))
	if perr != nil {
		t.Fatalf("%s: parse selfhost lts output: %v\nraw:\n%s", label, perr, string(out))
	}
	if shOK != goOK {
		t.Fatalf("%s: LTS ok mismatch: selfhost=%v vs go=%v\nselfhost output:\n%s\ngo errors: %v",
			label, shOK, goOK, string(out), goRep.Errors())
	}
	if len(goRep.BuildErrors) == 0 {
		if len(shSyss) != len(goRep.Systems) {
			t.Fatalf("%s: system count mismatch: selfhost=%d vs go=%d", label, len(shSyss), len(goRep.Systems))
		}
		for _, gs := range goRep.Systems {
			ss, ok := shSyss[gs.SystemName]
			if !ok {
				t.Fatalf("%s: missing system %s in selfhost output", label, gs.SystemName)
			}
			goSysOK := len(gs.Failures) == 0
			if ss.ok != goSysOK || ss.states != gs.NumStates {
				t.Fatalf("%s/%s: system mismatch: selfhost=(ok=%v,states=%d) vs go=(ok=%v,states=%d)\nselfhost:\n%s\ngo failures: %v",
					label, gs.SystemName, ss.ok, ss.states, goSysOK, gs.NumStates, string(out), gs.Failures)
			}
		}
	}
}

func TestSelfhostPetriAndLTSVerificationAndParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := filepath.Join(tmp, "anima")
	if runtime.GOOS == "windows" {
		animaBin += ".exe"
	}
	cmd := exec.Command("go", "build", "-o", animaBin, "../cmd/anima")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build anima failed: %v\n%s", err, string(out))
	}

	// 1. Formally verify selfhost/petri.anm and selfhost/lts.anm with all 3 Anima kernels (0 failed, 0 unknown).
	runAnimaCheck(t, animaBin, "selfhost/petri.anm")
	runAnimaCheck(t, animaBin, "selfhost/lts.anm")

	// 2. Compile selfhost/petri_lts_cli.anm to a native binary via Go's native backend.
	cliSrc := filepath.Join("..", "selfhost", "petri_lts_cli.anm")
	prog, err := loader.Load(cliSrc)
	if err != nil {
		t.Fatalf("load petri_lts_cli.anm: %v", err)
	}
	info, serr := sema.Check(prog)
	if serr != nil {
		t.Fatalf("sema petri_lts_cli.anm: %v", serr)
	}
	cliBin := filepath.Join(tmp, "selfhost_petri_lts_cli")
	if runtime.GOOS == "windows" {
		cliBin += ".exe"
	}
	if err := native.BuildNative(info, cliBin, ""); err != nil {
		t.Fatalf("BuildNative petri_lts_cli.anm: %v", err)
	}

	// 3. Parity across all examples/*.anm for both Petri and LTS.
	examples, err := filepath.Glob(filepath.Join("..", "examples", "*.anm"))
	if err != nil || len(examples) == 0 {
		t.Fatalf("glob examples failed: %v", err)
	}
	sort.Strings(examples)
	for _, ex := range examples {
		base := filepath.Base(ex)
		t.Run("example_petri/"+base, func(t *testing.T) {
			checkPetriParity(t, cliBin, base, ex, true)
		})
		t.Run("example_lts/"+base, func(t *testing.T) {
			checkLTSParity(t, cliBin, base, ex, true)
		})
	}

	// 4. Positive & Negative Petri fixtures (soundness, fork/join, pool leak, improper completion, deadlock).
	petriCases := []struct {
		name   string
		wantOK bool
		src    string
	}{
		{
			name:   "sound_fork_join_pool",
			wantOK: true,
			src: `workflow GoodPool() -> int:
    verify: sound, 1_safe
    pool slots: int[0..2] = 2
    start -> fanout:
        x = 1
    fork fanout:
        branch a:
            acquire slots
            step work_a
            release slots
        branch b:
            acquire slots
            step work_b
            release slots
    join merged
    step finish after merged -> done:
        return 0
`,
		},
		{
			name:   "fork_merge_improper_completion",
			wantOK: false,
			src: `workflow BadForkMerge() -> int:
    verify: sound
    start -> fanout:
        x = 1
    fork fanout:
        branch a:
            step work_a
        branch b:
            step work_b
    merge bad_merge
    step finish after bad_merge -> done:
        return 0
`,
		},
		{
			name:   "choice_join_option_to_complete_fail",
			wantOK: false,
			src: `workflow BadChoiceJoin(flag: bool) -> int:
    verify: sound
    start -> decide:
        x = 1
    choice after decide:
        when flag -> left
        when not flag -> right
    step left -> stuck_join:
        y = 1
    step right -> stuck_join:
        y = 2
    join stuck_join
    step finish after stuck_join -> done:
        return 0
`,
		},
		{
			name:   "pool_resource_leak",
			wantOK: false,
			src: `workflow LeakyPool() -> int:
    verify: sound
    pool slots: int[0..2] = 2
    start -> fanout:
        x = 1
    fork fanout:
        branch a:
            acquire slots
            step work_a
        branch b:
            step work_b
    join merged
    step finish after merged -> done:
        return 0
`,
		},
		{
			name:   "always_return_step",
			wantOK: true,
			src: `workflow EarlyReturn(flag: bool) -> int:
    verify: sound, 1_safe
    start -> pick:
        x = 1
    choice after pick:
        when flag -> fast
        when not flag -> slow
    step fast -> done:
        return 1
    step slow -> done:
        return 2
`,
		},
		{
			name:   "dead_transition_unreachable_step",
			wantOK: false,
			src: `workflow DeadStep() -> int:
    verify: sound
    start -> done:
        return 0
    step orphan -> done:
        return 1
`,
		},
	}
	for _, tc := range petriCases {
		t.Run("petri_fixture/"+tc.name, func(t *testing.T) {
			p := filepath.Join(tmp, "petri_"+tc.name+".anm")
			if err := os.WriteFile(p, []byte(tc.src), 0o600); err != nil {
				t.Fatalf("write fixture: %v", err)
			}
			checkPetriParity(t, cliBin, tc.name, p, tc.wantOK)
		})
	}

	// 5. Positive & Negative LTS fixtures (deadlock, safety, progress starvation, LTL always/never/response/vacuity).
	ltsCases := []struct {
		name   string
		wantOK bool
		src    string
	}{
		{
			name:   "deadlock_philosophers",
			wantOK: false,
			src: `machine Fork:
    state Free:
        on take -> Held
    state Held:
        on drop -> Free

machine Phil:
    state Hungry:
        on left.take -> HasLeft
    state HasLeft:
        on right.take -> Eating
    state Eating:
        on right.drop -> DropLeft
    state DropLeft:
        on left.drop -> Hungry

system DeadlockDiners:
    compose:
        f0: Fork
        f1: Fork
        p0: Phil(left=f0, right=f1)
        p1: Phil(left=f1, right=f0)
    check:
        deadlock_free
`,
		},
		{
			name:   "safety_bridge_collision",
			wantOK: false,
			src: `machine RedCar:
    state Wait:
        on red_enter -> OnBridge
    state OnBridge:
        on red_exit -> Wait

machine BlueCar:
    state Wait:
        on blue_enter -> OnBridge
    state OnBridge:
        on blue_exit -> Wait

property OneCar:
    state Empty:
        on red_enter -> Red
        on blue_enter -> Blue
    state Red:
        on red_exit -> Empty
    state Blue:
        on blue_exit -> Empty

system UnsafeBridge:
    compose:
        r: RedCar
        b: BlueCar
    check:
        deadlock_free
        satisfies OneCar
`,
		},
		{
			name:   "progress_starvation",
			wantOK: false,
			src: `machine Worker:
    state Idle:
        on work -> Busy
        on spin -> Idle
    state Busy:
        on finish -> Idle

progress MustFinish = {finish}

system StarvingSys:
    compose:
        w: Worker
    priority_low: {work}
    check:
        deadlock_free
        satisfies MustFinish
`,
		},
		{
			name:   "ltl_response_violation",
			wantOK: false,
			src: `machine Client:
    state Idle:
        on req -> Waiting
    state Waiting:
        on resp -> Idle
        on drop -> Idle

system DropSys:
    compose:
        c: Client
    check:
        deadlock_free
        ltl: always (req -> eventually resp)
`,
		},
		{
			name:   "ltl_always_violation",
			wantOK: false,
			src: `machine Toggle:
    state S0:
        on a -> S1
    state S1:
        on b -> S0

system ToggleSys:
    compose:
        t: Toggle
    check:
        deadlock_free
        ltl: always a
`,
		},
		{
			name:   "ltl_never_violation",
			wantOK: false,
			src: `machine Risk:
    state Safe:
        on boom -> Safe
        on ok -> Safe

system RiskSys:
    compose:
        r: Risk
    check:
        deadlock_free
        ltl: never boom
`,
		},
		{
			name:   "ltl_response_vacuous",
			wantOK: false,
			src: `machine Quiet:
    state Idle:
        on tick -> Idle

system QuietSys:
    compose:
        q: Quiet
    check:
        deadlock_free
        ltl: always (req -> eventually resp)
`,
		},
		{
			name:   "ltl_always_and_response_pass",
			wantOK: true,
			src: `machine PingPong:
    state Ready:
        on ping -> Wait
    state Wait:
        on pong -> Ready

system GoodPingPong:
    compose:
        p: PingPong
    check:
        deadlock_free
        ltl: always (ping -> eventually pong)
        ltl: never crash
`,
		},
		{
			name:   "control_var_invariant_violation",
			wantOK: false,
			src: `monitor BadCounter:
    n: control int[0..2] = 0
    state Zero:
        invariant: n == 0
        on inc -> Zero:
            n = n + 1

system BadCounterSys:
    compose:
        c: BadCounter
    check:
        deadlock_free
`,
		},
		{
			name:   "relabel_and_hide_pass",
			wantOK: true,
			src: `machine Worker:
    state Idle:
        on enter -> Busy
    state Busy:
        on internal_step -> Busy
        on exit -> Idle

property OneWorker:
    state Empty:
        on w1_enter -> Active
    state Active:
        on w1_exit -> Empty

system RelabeledSys:
    compose:
        w1: Worker / {enter -> w1_enter, exit -> w1_exit}
    hide: {internal_step}
    check:
        deadlock_free
        satisfies OneWorker
`,
		},
		{
			name:   "implicit_end_pass",
			wantOK: true,
			src: `machine OneShot:
    state Init:
        on work -> END

system OneShotSys:
    compose:
        m: OneShot
    check:
        deadlock_free
`,
		},
		{
			name:   "implicit_error_deadlock",
			wantOK: false,
			src: `machine Faulty:
    state Init:
        on crash -> ERROR

system FaultySys:
    compose:
        m: Faulty
    check:
        deadlock_free
`,
		},
		{
			name:   "elif_and_radix_literals",
			wantOK: false,
			src: `machine RadixElif:
    n: int[0..20] = 0x10
    state S:
        invariant: n >= 0 and n <= 16
        on step -> S:
            if n == 0b101:
                n = 0x7
            elif n == 0x10:
                n = 0x11
            else:
                n = 0

system RadixElifSys:
    compose:
        m: RadixElif
    check:
        deadlock_free
`,
		},
		{
			name:   "wf_choice_after_join_and_merge",
			wantOK: true,
			src: `workflow ForkJoinChoice():
    start -> F
    fork F:
        branch A:
            step a1
        branch B:
            step b1
    join J
    choice after J:
        when True -> Left
        when False -> Right
    step Left:
        x = 1
    step Right:
        x = 2
    merge M after Left, Right -> done

system WfChoiceSys:
    compose:
        w: ForkJoinChoice
    check:
        deadlock_free
`,
		},
		{
			name:   "wf_deep_expression_does_not_return",
			wantOK: true,
			src: `workflow Deep():
    start -> Check
    step Check -> Finish:
        flag = ` + strings.Repeat("not ", 24) + `True
    step Finish -> done:
        x = 1

system DeepSys:
    compose:
        w: Deep
    check:
        deadlock_free
        ltl: always (Check -> eventually Finish)
`,
		},
		{
			name:   "wf_try_exit_and_match_return",
			wantOK: true,
			src: `def helper(x: int) -> Result[int, str]:
    if x > 0:
        return Ok(x)
    return Err("bad")

workflow TryMatchWf(x: int) -> Result[int, str]:
    start -> Check
    step Check -> Finish:
        v = helper(x)?
        match v:
            1 ->
                return Ok(1)
            _ ->
                return Ok(2)
    step Finish -> done:
        return Ok(0)

system TryMatchSys:
    compose:
        w: TryMatchWf
    check:
        deadlock_free
`,
		},
	}
	for _, tc := range ltsCases {
		t.Run("lts_fixture/"+tc.name, func(t *testing.T) {
			p := filepath.Join(tmp, "lts_"+tc.name+".anm")
			if err := os.WriteFile(p, []byte(tc.src), 0o600); err != nil {
				t.Fatalf("write fixture: %v", err)
			}
			checkLTSParity(t, cliBin, tc.name, p, tc.wantOK)
		})
	}

	// Regression: unbound monitor call must be rejected (not run independently).
	t.Run("lts_fixture/unbound_monitor_rejected", func(t *testing.T) {
		p := filepath.Join(tmp, "lts_unbound_monitor.anm")
		src := `machine Caller:
    state Idle:
        on MissingMon.enter -> Done
    state Done:
        on reset -> Idle

system MissingMonSys:
    compose:
        c: Caller
    check:
        deadlock_free
`
		if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
			t.Fatalf("write fixture: %v", err)
		}
		cmd := exec.Command(cliBin, "--lts", p)
		outBytes, err := cmd.CombinedOutput()
		out := string(outBytes)
		if err == nil || !strings.Contains(out, "unbound target MissingMon") {
			t.Fatalf("expected unbound monitor rejection, got err=%v out=\n%s", err, out)
		}
	})

	// Regression: multi-file imports must verify imported workflows and systems.
	t.Run("multi_file/imported_failing_models", func(t *testing.T) {
		subPath := filepath.Join(tmp, "imp_bad.anm")
		mainPath := filepath.Join(tmp, "imp_main.anm")
		subSrc := `workflow BadImportedWf():
    start -> A
    step A -> done:
        x = 1
    step DeadStep -> done:
        x = 2

machine BadImpA:
    state S0:
        on ping -> S1
    state S1:
        on pong -> S0

system BadImpSys:
    compose:
        a: BadImpA
    check:
        deadlock_free
        ltl: never ping
`
		mainSrc := `import "./imp_bad.anm" as b

def main() -> int:
    return 0
`
		if err := os.WriteFile(subPath, []byte(subSrc), 0o600); err != nil {
			t.Fatalf("write sub: %v", err)
		}
		if err := os.WriteFile(mainPath, []byte(mainSrc), 0o600); err != nil {
			t.Fatalf("write main: %v", err)
		}
		pBytes, pErr := exec.Command(cliBin, "--petri", mainPath).CombinedOutput()
		pOut := string(pBytes)
		if pErr == nil || !strings.Contains(pOut, "PETRI_SUMMARY workflows=1 ok=false") {
			t.Fatalf("expected imported failing workflow to fail, got err=%v out=\n%s", pErr, pOut)
		}
		lBytes, lErr := exec.Command(cliBin, "--lts", mainPath).CombinedOutput()
		lOut := string(lBytes)
		if lErr == nil || !strings.Contains(lOut, "LTS_SUMMARY systems=1 ok=false") {
			t.Fatalf("expected imported failing system to fail, got err=%v out=\n%s", lErr, lOut)
		}
	})
}
