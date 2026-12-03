package tests

import (
	"bufio"
	"bytes"
	"context"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

func buildCLI(t *testing.T, tmpDir string) string {
	t.Helper()
	bin := filepath.Join(tmpDir, "anima")
	cmd := exec.Command("go", "build", "-o", bin, "../cmd/anima")
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("failed to build anima CLI: %v\n%s", err, string(out))
	}
	return bin
}

func TestE2EAllExamplesDualBackendParityAndExports(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)

	examples, err := filepath.Glob("../examples/*.anm")
	if err != nil || len(examples) != 16 {
		t.Fatalf("expected 16 flagship examples, got %v (err=%v)", examples, err)
	}

	for _, ex := range examples {
		name := strings.TrimSuffix(filepath.Base(ex), ".anm")
		t.Run(name, func(t *testing.T) {
			// 1. anima check --explain
			chkOut, err := exec.Command(animaBin, "check", "--explain", ex).CombinedOutput()
			if err != nil {
				t.Fatalf("anima check failed on %s: %v\n%s", ex, err, string(chkOut))
			}
			if !strings.Contains(string(chkOut), "FORMAL VERIFICATION KERNELS PASSED") {
				t.Fatalf("missing pass banner on %s:\n%s", ex, string(chkOut))
			}
			if name == "mini_redis_raft" && !strings.Contains(string(chkOut), "Distributed Protocol BMC") {
				t.Fatalf("expected mini_redis_raft to run Distributed Protocol BMC:\n%s", string(chkOut))
			}

			// 2. anima run (Bytecode VM)
			vmOut, err := exec.Command(animaBin, "run", ex).CombinedOutput()
			if err != nil {
				t.Fatalf("anima run failed on %s: %v\n%s", ex, err, string(vmOut))
			}

			// 3. anima build -> native ELF execution
			nativeBin := filepath.Join(tmp, name+"_native")
			bldOut, err := exec.Command(animaBin, "build", "-o", nativeBin, ex).CombinedOutput()
			if err != nil {
				t.Fatalf("anima build failed on %s: %v\n%s", ex, err, string(bldOut))
			}
			natOut, err := exec.Command(nativeBin).CombinedOutput()
			if err != nil {
				t.Fatalf("native binary failed on %s: %v\n%s", ex, err, string(natOut))
			}

			// 4. Verify dual-backend stdout parity
			if strings.TrimSpace(string(vmOut)) != strings.TrimSpace(string(natOut)) {
				t.Fatalf("VM vs Native output mismatch on %s:\nVM:     %q\nNative: %q", name, string(vmOut), string(natOut))
			}

			// 5. Verify disasm, uml, export
			if dOut, err := exec.Command(animaBin, "disasm", ex).CombinedOutput(); err != nil || !strings.Contains(string(dOut), "func ") {
				t.Fatalf("disasm failed on %s: %v\n%s", ex, err, string(dOut))
			}
			if uOut, err := exec.Command(animaBin, "uml", "--format", "mermaid", ex).CombinedOutput(); err != nil || !strings.Contains(string(uOut), "classDiagram") {
				t.Fatalf("uml mermaid failed on %s: %v", ex, err)
			}
		})
	}

	// Verify export --fsp and --pnml on escrow_service.anm
	fspPath := filepath.Join(tmp, "escrow.fsp")
	pnmlPath := filepath.Join(tmp, "escrow.pnml")
	if out, err := exec.Command(animaBin, "export", "--fsp", fspPath, "--pnml", pnmlPath, "../examples/escrow_service.anm").CombinedOutput(); err != nil {
		t.Fatalf("export failed: %v\n%s", err, string(out))
	}
	fspRaw, _ := os.ReadFile(fspPath)
	pnmlRaw, _ := os.ReadFile(pnmlPath)
	if !strings.Contains(string(fspRaw), "VAULTMUTEX") || !strings.Contains(string(pnmlRaw), "<pnml") {
		t.Fatalf("invalid exported FSP/PNML")
	}
}

func TestE2ENegativeBugSuiteAndDeterministicReplay(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)

	cases := []struct {
		file    string
		wantSub string
	}{
		{"../tests/bugs/spark_overflow.anm", "SPARK FAILED"},
		{"../tests/bugs/spark_int64_overflow.anm", "int64_overflow"},
		{"../tests/bugs/spark_divzero.anm", "div_nonzero"},
		{"../tests/bugs/spark_shift_count.anm", "shift_count"},
		{"../tests/bugs/spark_shift_overflow.anm", "int64_overflow"},
		{"../tests/bugs/spark_bits_out_of_range.anm", "return_range"},
		{"../tests/bugs/spark_invariant_divisor.anm", "entity:Rate.div_nonzero"},
		{"../tests/bugs/spark_mut_call_stale_fact.anm", "div_nonzero"},
		{"../tests/bugs/spark_match_assignment_lost.anm", "div_nonzero"},
		{"../tests/bugs/spark_reassigned_entity.anm", "div_nonzero"},
		{"../tests/bugs/spark_entity_invariant_at_call.anm", "entity_a_invariant"},
		{"../tests/bugs/spark_alias_stale_fact.anm", "div_nonzero"},
		{"../tests/bugs/spark_readonly_param_alias.anm", "readonly_c"},
		{"../tests/bugs/spark_mut_argument_alias.anm", "call_g_mut_alias"},
		{"../tests/bugs/spark_list_literal_range.anm", "div_nonzero"},
		{"../tests/bugs/sema_list_element_range.anm", "expects list[int[1..9]], got list[int]"},
		{"../tests/bugs/spark_element_write_stale.anm", "div_nonzero"},
		{"../tests/bugs/spark_element_write_range.anm", "elem_assign_bounds"},
		{"../tests/bugs/spark_match_arm_range.anm", "div_nonzero"},
		{"../tests/bugs/spark_map_value_range.anm", "elem_assign_bounds"},
		{"../tests/bugs/sema_variable_keeps_element_type.anm", "keeps the type of its elements"},
		{"../tests/bugs/spark_variant_field_range.anm", "variant_Circle_range"},
		{"../tests/bugs/spark_map_stage_range.anm", "div_nonzero"},
		{"../tests/bugs/sema_with_field_type.anm", "expects list[int[1..9]], got list[int]"},
		{"../tests/bugs/spark_fold_not_a_sum.anm", "div_nonzero"},
		{"../tests/bugs/spark_timeout_unbounded.anm", "timeout_bounds"},
		{"../tests/bugs/spark_port_out_of_range.anm", "port_bounds"},
		{"../tests/bugs/spark_recv_text_too_many.anm", "max_bytes_bounds"},
		{"../tests/bugs/spark_bytes_value_out_of_range.anm", "value_bounds"},
		{"../tests/bugs/spark_bytes_concat_read_past.anm", "byteview_bounds"},
		{"../tests/bugs/spark_udp_datagram_unchecked.anm", "byteview_bounds"},
		{"../tests/bugs/spark_udp_datagram_too_long.anm", "max_bytes_bounds"},
		{"../tests/bugs/spark_udp_reply_to_port_zero.anm", "port_bounds"},
		{"../tests/bugs/spark_udp_timeout_unbounded.anm", "timeout_bounds"},
		{"../tests/bugs/spark_pool_workers_unbounded.anm", "workers_bounds"},
		{"../tests/bugs/spark_semaphore_no_permit.anm", "permits_bounds"},
		{"../tests/bugs/spark_sleep_unbounded.anm", "ms_bounds"},
		{"../tests/bugs/spark_abs_of_least_int.anm", "def:neg.int64_overflow"},
		{"../tests/bugs/spark_piped_abs_of_least_int.anm", "def:neg.int64_overflow"},
		{"../tests/bugs/spark_piped_lambda_alias.anm", "def:main.div_nonzero"},
		{"../tests/bugs/sema_closure_argument_element_range.anm", "expects list[int[1..9]], got unknown"},
		{"../tests/bugs/sema_variant_fields_out_of_order.anm", "the fields of a variant are given in order"},
		{"../tests/bugs/spark_keyword_literal_range.anm", "list_elem_bounds"},
		{"../tests/bugs/sema_piped_list_element_range.anm", "expects list[int[1..9]], got list[int]"},
		{"../tests/bugs/spark_entity_kept_by_call.anm", "entity_b_invariant"},
		{"../tests/bugs/spark_requires_in_condition.anm", "call_half_requires_1"},
		{"../tests/bugs/spark_mut_call_not_alone.anm", "mut_call_alone"},
		{"../tests/bugs/spark_aliasing.anm", "anti-aliasing"},
		{"../tests/bugs/sema_fork_element_write_race.anm", "writes m in place"},
		{"../tests/bugs/sema_fork_branch_reads_assigned.anm", "which branch \"left\" assigns"},
		{"../tests/bugs/sema_fork_branch_returns.anm", "return in branch"},
		{"../tests/bugs/sema_workflow_variable_on_one_path.anm", "is not assigned on every path"},
		{"../tests/bugs/sema_workflow_choice_after_merge.anm", "\"n\" is not assigned on every path to step fin of workflow Find"},
		{"../tests/bugs/sema_workflow_choice_after_join.anm", "\"n\" is not assigned on every path to step last of workflow Find"},
		{"../tests/bugs/sema_unknown_value_index.anm", "index_bounds"},
		{"../tests/bugs/sema_unknown_value_method.anm", "has no member"},
		{"../tests/bugs/sema_untyped_channel_value.anm", "!= on a value of unknown type"},
		{"../tests/bugs/sema_unknown_value_in_typed_variable.anm", "cannot be given a value of unknown type"},
		{"../tests/bugs/sema_void_value_in_typed_variable.anm", "holds what a function with no return type gives"},
		{"../tests/bugs/sema_void_returns_value.anm", "cannot return value of type int[0..0] from void function"},
		{"../tests/bugs/sema_bare_option_payload.anm", "cannot assign unknown to k (int)"},
		{"../tests/bugs/sema_handle_element_type.anm", "expects conc.Channel[int], got conc.Channel[int[1..9]]"},
		{"../tests/bugs/sema_open_type_assigned_in_branch.anm", "declare the type of o where it is first assigned"},
		{"../tests/bugs/sema_open_type_assigned_in_loop.anm", "declare the type of o where it is first assigned"},
		{"../tests/bugs/sema_open_list_assigned_in_loop.anm", "declare the type of xs where it is first assigned"},
		{"../tests/bugs/sema_open_type_loop_variable.anm", "declare the type of o where it is first assigned"},
		{"../tests/bugs/sema_open_type_pattern_name.anm", "declare the type of o where it is first assigned"},
		{"../tests/bugs/sema_open_future_assigned_in_loop.anm", "declare the type of f where it is first assigned"},
		{"../tests/bugs/sema_open_type_workflow_step.anm", "declare the type of o where it is first assigned"},
		{"../tests/bugs/sema_open_mutex_set.anm", "m would be a conc.Mutex[Option[unknown]], which can be written to and does not say the type of all it holds"},
		{"../tests/bugs/sema_open_list_element_written.anm", "xs would be a list[Option[unknown]], which can be written to and does not say the type of all it holds"},
		{"../tests/bugs/sema_open_map_entry_written.anm", "m would be a map[str, Option[unknown]], which can be written to and does not say the type of all it holds"},
		{"../tests/bugs/sema_open_gathered_list_two_types.anm", "rs would be a list[Result[int, unknown]], which can be written to and does not say the type of all it holds"},
		{"../tests/bugs/sema_fork_branch_writes_field.anm", "writes acc in place"},
		{"../tests/bugs/sema_fork_branches_write_one_entity.anm", "in place"},
		{"../tests/bugs/spark_list_equal_to_itself.anm", "div_nonzero"},
		{"../tests/bugs/spark_bool_equality_stale.anm", "div_nonzero"},
		{"../tests/bugs/sema_compare_unlike.anm", "they are never equal"},
		{"../tests/bugs/sema_lambda_argument_missing.anm", "this function takes 2 arguments, got 1"},
		{"../tests/bugs/sema_stage_function_arity.anm", "the function of map takes 1 parameter, got one with 2"},
		{"../tests/bugs/spark_unwrap_or_default_range.anm", "div_nonzero"},
		{"../tests/bugs/sema_and_then_gives_variant.anm", "the function of and_then gives an Option, got"},
		{"../tests/bugs/sema_unwrap_or_default_elements.anm", "takes a default that is list[int], got list[int[1..9]]"},
		{"../tests/bugs/sema_fold_result_elements.anm", "the function of fold gives list[int[1..9]] as fold starts with, got list[int]"},
		{"../tests/bugs/spark_fold_result_elements.anm", "div_nonzero"},
		{"../tests/bugs/spark_take_result_length.anm", "index_bounds"},
		{"../tests/bugs/spark_sum_then_stage.anm", "div_nonzero"},
		{"../tests/bugs/own_pool_submit_after_shutdown.anm", `invalid call pool.submit() while conc.ThreadPool is in state "Shutdown"`},
		{"../tests/bugs/own_pool_shut_down_by_borrower.anm", "is borrowed"},
		{"../tests/bugs/own_pool_shut_down_on_one_path.anm", "every path must leave it in the same state"},
		{"../tests/bugs/own_workflow_step_uses_pool_after_shutdown.anm", "invalid call pool.submit() while conc.ThreadPool is in state \"Shutdown\""},
		{"../tests/bugs/own_workflow_path_leaves_pool_running.anm", "resource handle leak: conc.ThreadPool \"pool\""},
		{"../tests/bugs/own_workflow_choice_after_merge.anm", "own_workflow_choice_after_merge.anm:23:9 in workflow W): resource handle leak: conc.ThreadPool \"pool\""},
		{"../tests/bugs/own_workflow_choice_after_join.anm", "own_workflow_choice_after_join.anm:29:9 in workflow W): resource handle leak: conc.ThreadPool \"pool\""},
		{"../tests/bugs/own_pool_left_running_in_match.anm", "resource handle leak"},
		{"../tests/bugs/sema_channel_send_out_of_range.anm", "is int[1..9], got int[0..0]"},
		{"../tests/bugs/sema_mutex_holds_its_type.anm", "div_nonzero"},
		{"../tests/bugs/sema_mutex_set_other_type.anm", "is int, got str"},
		{"../tests/bugs/sema_std_call_missing_argument.anm", "std.crypto.sha256 takes 1 argument, got 0"},
		{"../tests/bugs/spark_piped_request_timeout.anm", "timeout_bounds"},
		{"../tests/bugs/spark_byteview_piped_read.anm", "byteview_bounds"},
		{"../tests/bugs/spark_byteview_from_hex_not_hex.anm", "byteview_bounds"},
		{"../tests/bugs/spark_byteview_lambda_parameter.anm", "byteview_bounds"},
		{"../tests/bugs/spark_byteview_slice_outside.anm", "byteview_bounds"},
		{"../tests/bugs/sema_nested_piped_std_call.anm", "argument 1 of set() of a conc.Mutex is int, got str"},
		{"../tests/bugs/sema_variable_changes_sort.anm", "a variable keeps its sort"},
		{"../tests/bugs/sema_loop_variable_changes_elements.anm", "a variable keeps the type of its elements"},
		{"../tests/bugs/sema_pattern_changes_elements.anm", "a variable keeps the type of its elements"},
		{"../tests/bugs/spark_pattern_name_in_loop.anm", "div_nonzero"},
		{"../tests/bugs/spark_match_expression_writes_variable.anm", "div_nonzero"},
		{"../tests/bugs/spark_index_after_forgotten_length.anm", "index_bounds"},
		{"../tests/bugs/spark_declared_range_not_proved.anm", "let_y"},
		{"../tests/bugs/sema_loop_variable_changes_range.anm", "a variable keeps its range"},
		{"../tests/bugs/sema_pattern_changes_range.anm", "a variable keeps its range"},
		{"../tests/bugs/spark_reassigned_loop_variable_range.anm", "let_x"},
		{"../tests/bugs/spark_index_through_field.anm", "index_bounds"},
		{"../tests/bugs/spark_string_index.anm", "index_bounds"},
		{"../tests/bugs/spark_map_missing_key.anm", "key_present"},
		{"../tests/bugs/spark_mut_call_through_alias.anm", "mut_call_alone"},
		{"../tests/bugs/spark_element_write_out_of_range.anm", "index_bounds"},
		{"../tests/bugs/spark_index_of_unnamed_list.anm", "give it a name first"},
		{"../tests/bugs/spark_stale_field_length.anm", "index_bounds"},
		{"../tests/bugs/sema_function_as_value.anm", "function double is not a value"},
		{"../tests/bugs/sema_unknown_method.anm", `has no member "upper"`},
		{"../tests/bugs/sema_call_non_function.anm", "cannot be called"},
		{"../tests/bugs/sema_variant_too_few_fields.anm", "Circle has 2 field(s), got 1"},
		{"../tests/bugs/sema_pattern_wrong_type.anm", "a bool pattern cannot match a value of type str"},
		{"../tests/bugs/spark_match_incomplete.anm", "match_exhaustive"},
		{"../tests/bugs/spark_match_nested_literal.anm", "match_exhaustive_adt"},
		{"../tests/bugs/spark_match_nested_variant_missing.anm", "no arm for Some(Some(_))"},
		{"../tests/bugs/spark_match_str_no_default.anm", "match_exhaustive_default"},
		{"../tests/bugs/spark_choice_nonexclusive.anm", "choice_exclusive"},
		{"../tests/bugs/spark_workflow_ends_without_return.anm", "workflow:W.returns"},
		{"../tests/bugs/spark_workflow_step_sees_other_branch.anm", "workflow:W.div_nonzero"},
		{"../tests/bugs/spark_workflow_choice_after_merge.anm", "spark_workflow_choice_after_merge.anm:24:19: SPARK FAILED [workflow:Find.div_nonzero]"},
		{"../tests/bugs/spark_workflow_choice_after_join.anm", "spark_workflow_choice_after_join.anm:25:19: SPARK FAILED [workflow:Find.div_nonzero]"},
		{"../tests/bugs/sema_function_ends_without_return.anm", "can end without a return"},
		{"../tests/bugs/sema_return_without_value.anm", "return needs a value"},
		{"../tests/bugs/sema_json_decode_field.anm", "Reply.outcome is a Result[int, str], which is not read from JSON"},
		{"../tests/bugs/sema_json_decode_not_entity.anm", "json.decode[int]: only an entity is decoded into"},
		{"../tests/bugs/lts_safety_violation.anm", "ERROR=-1"},
		{"../tests/bugs/dining_philosophers_deadlock.anm", "DEADLOCK"},
		{"../tests/bugs/lts_livelock_progress.anm", "PROGRESS"},
		{"../tests/bugs/socket_leak.anm", "resource handle leak"},
		{"../tests/bugs/socket_use_after_close.anm", "use-after-close"},
		{"../tests/bugs/own_param_never_closed.anm", "resource handle leak"},
		{"../tests/bugs/own_use_after_move.anm", "after it was moved"},
		{"../tests/bugs/own_alias_use_after_close.anm", "after it was moved"},
		{"../tests/bugs/own_try_while_open.anm", "`?` may return early"},
		{"../tests/bugs/own_udp_try_while_open.anm", "`?` may return early while sock.UdpSocket"},
		{"../tests/bugs/own_udp_left_open.anm", "resource handle leak"},
		{"../tests/bugs/own_udp_used_after_close.anm", "use-after-close"},
		{"../tests/bugs/own_branch_mismatch.anm", "every path must leave it in the same state"},
		{"../tests/bugs/own_borrowed_closed.anm", "is borrowed"},
		{"../tests/bugs/own_stream_shared_with_task.anm", "cannot be shared with a task"},
		{"../tests/bugs/own_listener_closed_while_lent.anm", "while a task may still be using"},
		{"../tests/bugs/own_stored_in_entity.anm", "cannot hold"},
		{"../tests/bugs/petri_fork_merge_improper.anm", "IMPROPER COMPLETION"},
		{"../tests/bugs/petri_choice_join_deadlock.anm", "OPTION TO COMPLETE"},
		{"../tests/bugs/petri_pool_leak.anm", "IMPROPER COMPLETION"},
		{"../tests/bugs/petri_choice_after_step_with_target.anm", `DEAD TRANSITION "t_choice_a_1_c"`},
		{"../tests/bugs/petri_fork_after_step_with_choice.anm", `DEAD TRANSITION "t_fork_f"`},
		{"../tests/bugs/petri_step_after_return.anm", `DEAD TRANSITION "t_c"`},
		{"../tests/bugs/petri_merge_nothing_goes_to.anm", `DEAD TRANSITION "t_after_merge_m"`},
		{"../tests/bugs/sema_merge_after_fork.anm", `merge m cannot be after fork "f"`},
		{"../tests/bugs/petri_two_choices_after_one_step.anm", `DEAD TRANSITION "t_choice_a_1_c"`},
		{"../tests/bugs/petri_choice_after_fork.anm", `DEAD TRANSITION "t_choice_split_1_a"`},
		{"../tests/bugs/petri_choice_after_merge_with_target.anm", `DEAD TRANSITION "t_choice_both_1_fin"`},
		{"../tests/bugs/requests_missing_timeout.anm", "timeout_ms"},
		{"../tests/bugs/sema_function_named_like_len.anm", "len is declared as a function, and is already a built-in"},
		{"../tests/bugs/sema_function_named_like_str.anm", "str is declared as a function, and is already a built-in"},
		{"../tests/bugs/sema_two_parameters_one_name.anm", "f has two parameters named a"},
		{"../tests/bugs/sema_two_workflow_parameters_one_name.anm", "W has two parameters named n"},
		{"../tests/bugs/sema_two_steps_one_name.anm", "W has two nodes named a"},
		{"../tests/bugs/lts_two_states_one_name.anm", "OpenOnce has two states named Opened"},
		{"../tests/bugs/lts_action_behind_false_guard.anm", "DEADLOCK at state 0 [car=A, gate=S[n=0]]"},
		{"../tests/bugs/lts_action_in_unreached_state.anm", "DEADLOCK at state 0 [car=A, gate=Shut]"},
		{"../tests/bugs/lts_relabelled_action_still_shared.anm", "PROPERTY NoA VIOLATED"},
		{"../tests/bugs/lts_sync_with_absent_monitor.anm", "does Gate.go with Gate, which is a monitor the system has no part of"},
		{"../tests/bugs/lts_bound_to_absent_part.anm", "p0 of system Sys is bound to f9, which is no other part of the system"},
		{"../tests/bugs/lts_called_part_calls_a_part.anm", "f0 of system Sys does b.put, and other parts do their actions with it"},
		{"../tests/bugs/lts_workflow_sync_relabelled_away.anm", "w of system Sys relabels Gate.go to go: a workflow does with a part what it is written to do with one"},
		{"../tests/bugs/lts_step_before_its_choice.anm", `PROPERTY NeverProbes VIOLATED (ERROR=-1): action "probe"`},
		{"../tests/bugs/lts_choice_after_merge.anm", `PROPERTY NeverEnds VIOLATED (ERROR=-1): action "fin"`},
		{"../tests/bugs/lts_stun_filter_test_after_mapping_test.anm", `PROPERTY FilterFirst VIOLATED (ERROR=-1): action "change_both" illegal in property state "Mapping"`},
		{"../tests/bugs/lts_tftp_sorcerers_apprentice.anm", `PROPERTY NoSorcererApprentice VIOLATED (ERROR=-1): action "send_data" illegal in property state "AfterDupAck"`},
		{"../tests/bugs/dist_2pc_unilateral_commit.anm", "invariant Atomicity violated"},
		{"../tests/bugs/dist_raft_split_brain.anm", "invariant ElectionSafety violated"},
		{"../tests/bugs/rel_filesystem_cycle.anm", "BrokenFileSystem.NoDirContainsSelf"},
		{"../tests/bugs/rel_tree_disconnected.anm", "BrokenTree.ConnectedFromRoot"},
		{"../tests/bugs/rel_rbac_escalation.anm", "BrokenRBAC.OnlyDirectPerms"},
		{"../tests/bugs/rel_vacuous_facts.anm", "vacuous model"},
		{"../tests/bugs/lts_single_lane_bridge_collision.anm", "PROPERTY OneWaySafety VIOLATED"},
		{"../tests/bugs/lts_readers_writers_collision.anm", "PROPERTY ReadWriteSafety VIOLATED"},
		{"../tests/bugs/lts_readers_writers_starvation.anm", "LTL VIOLATED: infinite cycle avoiding"},
		{"../tests/bugs/lts_ltl_always_violation.anm", `LTL VIOLATED: action "tock" occurred`},
		{"../tests/bugs/dist_paxos_agreement_violation.anm", "invariant Agreement violated"},
		{"../tests/bugs/lts_p2p_causal_violation.anm", `PROPERTY CausalOrder VIOLATED (ERROR=-1): action "deliver_m2" illegal in property state "WaitM1"`},
		{"../tests/bugs/lts_join_before_its_choice.anm", `PROPERTY NeverJoins VIOLATED (ERROR=-1): action "join_both"`},
		{"../tests/bugs/lts_part_named_in_action_runs_alone.anm", "DEADLOCK at state 4 [f0=Taken, f1=Taken, a=H, b=H]"},
		{"../tests/bugs/sema_monitor_guard_calls_function.anm", "is not worked out in a model"},
		{"../tests/bugs/sema_monitor_bool_control_variable.anm", "control variable open has type bool"},
		{"../tests/bugs/sema_property_guard.anm", "transition a of property NeverA has a guard or a body"},
		{"../tests/bugs/spark_monitor_invariant_shift.anm", "monitor:Gate.shift_count"},
		{"../tests/bugs/sema_entity_field_not_given.anm", "field P.e is not given"},
		{"../tests/bugs/sema_entity_field_given_twice.anm", "field P.d is given twice"},
		{"../tests/bugs/sema_entity_field_by_position.anm", "field P.s expects str, got int"},
		{"../tests/bugs/spark_entity_list_field_by_position.anm", "def:main.list_elem_bounds"},
		{"../tests/bugs/sema_relation_not_given.anm", "field O.buyer is not given"},
		{"../tests/bugs/sema_relation_given_an_int.anm", "field O.buyer expects A, got int"},
		{"../tests/bugs/spark_entity_invariant_callers_variable.anm", "def:mk.construct_P_inv_1"},
		{"../tests/bugs/sema_with_of_no_entity.anm", "'with' copies an entity with some fields replaced, got int"},
		{"../tests/bugs/sema_lambda_fixed_by_untyped_use.anm", "w takes Option[int] where it is first used, got Option[str]"},
	}

	for _, tc := range cases {
		t.Run(filepath.Base(tc.file), func(t *testing.T) {
			out, err := exec.Command(animaBin, "check", tc.file).CombinedOutput()
			if err == nil {
				t.Fatalf("expected formal verification failure for %s, but check passed!\n%s", tc.file, string(out))
			}
			if !strings.Contains(string(out), tc.wantSub) {
				t.Fatalf("expected diagnostic containing %q for %s, got:\n%s", tc.wantSub, tc.file, string(out))
			}

			// Verify `anima run` refuses to run unverified program
			if _, rerr := exec.Command(animaBin, "run", tc.file).CombinedOutput(); rerr == nil {
				t.Fatalf("expected anima run to refuse unverified program %s", tc.file)
			}
		})
	}

	// Deterministic Counterexample Replay test on Dining Philosophers
	cexPath := filepath.Join(tmp, "deadlock_cex.json")
	_, _ = exec.Command(animaBin, "check", "--save-cex", cexPath, "../tests/bugs/dining_philosophers_deadlock.anm").CombinedOutput()
	repOut, err := exec.Command(animaBin, "run", "--replay", cexPath, "../tests/bugs/dining_philosophers_deadlock.anm").CombinedOutput()
	if err != nil {
		t.Fatalf("anima run --replay failed: %v\n%s", err, string(repOut))
	}
	if !strings.Contains(string(repOut), "[REPRODUCED] DEADLOCK") {
		t.Fatalf("expected deadlock replay output, got:\n%s", string(repOut))
	}
}

func TestE2ERealLoopbackHTTPParityVMVsNative(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/bad" {
			_, _ = w.Write([]byte(`{"provider":"bad","score":90,"weight":15}`)) // invariant violated
			return
		}
		_, _ = w.Write([]byte(`{"provider":"ok","score":85,"weight":10}`))
	}))
	defer srv.Close()

	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	srcPath := filepath.Join(tmp, "http_parity.anm")
	src := fmt.Sprintf(`
import std.requests as req
import std.json as json

entity Quote:
    provider: str
    score: int[0..100]
    weight: int[1..10]
    invariant: score * weight <= 1000

def main() -> int:
    sess = req.Session(4)
    f1 = sess.get_async("%s/ok", timeout_ms=2000)
    f2 = sess.get_async("%s/bad", timeout_ms=2000)
    resps = req.gather([f1, f2])
    sess.close()
    total: int[0..1000] = 0
    for r in resps:
        match r:
            Ok(resp) ->
                match json.decode[Quote](resp.body):
                    Ok(q) ->
                        if total <= 900:
                            total += q.score
                    Err(e) -> total += 0
            Err(e) -> total += 0
    print(f"http_total={total}")
    if total == 85:
        return 0
    return 1
`, srv.URL, srv.URL)
	if err := os.WriteFile(srcPath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}

	vmOut, err := exec.Command(animaBin, "run", srcPath).CombinedOutput()
	if err != nil {
		t.Fatalf("VM HTTP parity failed: %v\n%s", err, string(vmOut))
	}
	natBin := filepath.Join(tmp, "http_parity_elf")
	if bOut, err := exec.Command(animaBin, "build", "-o", natBin, srcPath).CombinedOutput(); err != nil {
		t.Fatalf("Native HTTP build failed: %v\n%s", err, string(bOut))
	}
	natOut, err := exec.Command(natBin).CombinedOutput()
	if err != nil {
		t.Fatalf("Native HTTP ELF execution failed: %v\n%s", err, string(natOut))
	}
	if strings.TrimSpace(string(vmOut)) != "http_total=85" || strings.TrimSpace(string(natOut)) != "http_total=85" {
		t.Fatalf("HTTP parity mismatch: vm=%q native=%q", string(vmOut), string(natOut))
	}
}

// runOnBothBackends verifies src, runs it on the VM and as a native binary,
// and requires both to print want.
func runOnBothBackends(t *testing.T, name, src, want string) {
	t.Helper()
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	path := filepath.Join(tmp, name+".anm")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	vmOut, err := exec.Command(animaBin, "run", path).CombinedOutput()
	if err != nil || string(vmOut) != want {
		t.Fatalf("VM: err=%v, output:\n%s\nwant:\n%s", err, vmOut, want)
	}
	nativeBin := filepath.Join(tmp, name)
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, path).CombinedOutput(); err != nil {
		t.Fatalf("anima build failed: %v\n%s", err, out)
	}
	natOut, err := exec.Command(nativeBin).CombinedOutput()
	if err != nil || string(natOut) != want {
		t.Fatalf("native: err=%v, output:\n%s\nwant:\n%s", err, natOut, want)
	}
}

// Every standard function and handle method that sema accepts does the
// same on both backends. The native backend had no File.read_text,
// File.write_text, fs.write_atomic, conc.parallel_map, Mutex.with_lock or
// ByteView.slice: each gave `()`, and a match on that ran no arm.
func TestE2ENativeStandardLibraryParity(t *testing.T) {
	dir := t.TempDir()
	files := strings.ReplaceAll(`import std.fs as fs

def main() -> int:
    match fs.open("DIR/a.txt", "w"):
        Ok(f) ->
            match f.write_text("hello"):
                Ok(n) -> print(n)
                Err(e) -> print(e)
            match f.read_text():
                Ok(s) -> print("rest", s)
                Err(e) -> print(e)
            f.close()
        Err(e) -> print(e)
    match fs.open("DIR/a.txt", "r"):
        Ok(f) ->
            match f.write_text("zz"):
                Ok(n) -> print(n)
                Err(e) -> print(e)
            match f.read_text():
                Ok(s) -> print("all", s)
                Err(e) -> print(e)
            match f.read_text():
                Ok(s) -> print("rest", s)
                Err(e) -> print(e)
            f.close()
        Err(e) -> print(e)
    match fs.write_atomic("DIR/b.txt", "atom"):
        Ok(n) -> print(n)
        Err(e) -> print(e)
    match fs.read_text("DIR/b.txt"):
        Ok(s) -> print(s)
        Err(e) -> print(e)
    match fs.write_atomic("DIR/none/b.txt", "atom"):
        Ok(n) -> print(n)
        Err(e) -> print("not written")
    match fs.read_text("DIR/missing.txt"):
        Ok(s) -> print(s)
        Err(e) -> print(e)
    match fs.read_text("DIR"):
        Ok(s) -> print(s)
        Err(e) -> print(e)
    match fs.open("DIR/none/a.txt", "r"):
        Ok(f) -> f.close()
        Err(e) -> print(e)
    match fs.open("DIR", "w"):
        Ok(f) -> f.close()
        Err(e) -> print(e)
    return 0
`, "DIR", dir)
	want := strings.ReplaceAll(`5
rest 
write DIR/a.txt: bad file descriptor
all hello
rest 
4
atom
not written
open DIR/missing.txt: no such file or directory
read DIR: is a directory
open DIR/none/a.txt: no such file or directory
open DIR: is a directory
`, "DIR", dir)
	runOnBothBackends(t, "native_files", files, want)

	runOnBothBackends(t, "native_concurrent", `import std.concurrent as conc

def main() -> int:
    xs = [1, 2, 3]
    print(conc.parallel_map(xs, (x) => [x, x]))
    none: list[int] = []
    print(conc.parallel_map(none, (x) => x))
    ch = conc.Channel[int](cap=8)
    oks = conc.parallel_map(xs, (x) => ch.send(x))
    print(len(oks))
    for i in 0..3:
        match ch.recv():
            Some(v) -> print("got")
            None -> print("closed")
    m = conc.Mutex(5)
    m.with_lock((v) => 7)
    print(m.get())
    held = conc.Mutex([1])
    held.with_lock((v) => [2, 3])
    print(held.get())
    return 0
`, "[[1, 1], [2, 2], [3, 3]]\n[]\n3\ngot\ngot\ngot\n7\n[2, 3]\n")

	// A slice shares the bytes of its view. Ends outside the view are no
	// longer a program the kernel lets run (byteview_bounds); both backends
	// still bring them inside.
	runOnBothBackends(t, "native_slice", `import std.bytes as bytes

def main() -> int:
    bv = bytes.from_str("ABCDEF")
    s = bv.slice(1, 3)
    print(s.len(), bv.len(), s.read_u8(0), s.read_u8(1))
    e = bv.slice(6, 6)
    w = bv.slice(2, 6)
    t = w.slice(1, 3)
    print(e.len(), t.len(), t.read_u16_be(0))
    return 0
`, "2 6 66 67\n0 2 17477\n")
}

// A request that gets no answer is an Err on both backends, with the same
// text, and the timeout of a post given by position is the one that is
// used. The native backend gave Ok with status 200 for a request that timed
// out, after 5 s whatever the timeout.
func TestE2ERequestWithoutAnswerParity(t *testing.T) {
	runOnBothBackends(t, "request_no_answer", `import std.socket as sock
import std.requests as req
import std.time as time

def main() -> int:
    match req.get("http://127.0.0.1:1/a", timeout_ms=500):
        Ok(resp) -> print("ok", resp.status)
        Err(e) -> print(e)
    match sock.listen_tcp("127.0.0.1", 0):
        Ok(ln) ->
            url = f"http://127.0.0.1:{ln.port()}/"
            sess = req.Session(1)
            t0 = time.now_ms()
            match sess.post(url, "b", 300):
                Ok(resp) -> print("ok", resp.status)
                Err(e) -> print("post failed")
            match req.post(url, "b", 300):
                Ok(resp) -> print("ok", resp.status)
                Err(e) -> print("post failed")
            match sess.get(url, 300):
                Ok(resp) -> print("ok", resp.status)
                Err(e) -> print("get failed")
            print(time.now_ms() - t0 < 3000)
            sess.close()
            ln.close()
        Err(e) -> print("no listener")
    return 0
`, "Get \"http://127.0.0.1:1/a\": dial tcp 127.0.0.1:1: connect: connection refused\npost failed\npost failed\nget failed\nTrue\n")
}

// An answer that says how long it is (Content-Length) is whole once that
// much has come, on both backends: a server that keeps the connection open
// after it does not turn the answer into a timeout.
func TestE2EAnswerEndsAtItsLength(t *testing.T) {
	runOnBothBackends(t, "answer_then_open", `import std.socket as sock
import std.requests as req
import std.concurrent as conc
import std.time as time

def serve(ln: sock.TcpListener) -> int:
    match ln.accept(timeout_ms=3000):
        Ok(conn) ->
            match conn.recv_text(4096):
                Ok(s) -> print("asked")
                Err(e) -> print("nothing read")
            match conn.send_text("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi"):
                Ok(n) -> print("answered")
                Err(e) -> print("not sent")
            time.sleep_ms(1500)
            conn.close()
        Err(e) -> print("no client")
    return 0

def main() -> int:
    match sock.listen_tcp("127.0.0.1", 0):
        Ok(ln) ->
            url = f"http://127.0.0.1:{ln.port()}/"
            pool = conc.ThreadPool(1, 2)
            _ = pool.submit(() => serve(ln))
            match req.get(url, 500):
                Ok(resp) -> print(resp.status, resp.body)
                Err(e) -> print("failed")
            pool.shutdown()
            ln.close()
        Err(e) -> print("no listener")
    return 0
`, "asked\nanswered\n200 hi\n")
}

// The kernel knows how long a byte view is: what it proves about reads and
// slices is what both backends do.
func TestE2EByteViewLengths(t *testing.T) {
	runOnBothBackends(t, "byteview_lengths", `import std.bytes as bytes

entity Packet:
    kind: int
    body: bytes.ByteView

def peek(bv: bytes.ByteView) -> int:
    if bv.len() > 2:
        return bv.read_u8(2)
    return 0 - 1

def head(bv: bytes.ByteView) -> int:
    requires: bv.len() >= 4
    return bv.read_u32_be(0)

def first(p: Packet) -> int:
    requires: p.body.len() >= 1
    return p.body.read_u8(0)

def at(bv: bytes.ByteView, n: int) -> int:
    if n >= 0 and n <= bv.len() - 4:
        w = bv.slice(n, n + 4)
        return w.read_u32_be(0)
    return 0 - 1

def words(s: str) -> int:
    rest = bytes.from_str(s)
    last = 0
    while rest.len() >= 2:
        last = rest.read_u16_be(0)
        rest = rest.slice(2, rest.len())
    return last

def main() -> int:
    print(peek(bytes.from_str("ABC")), peek(bytes.from_str("A")))
    bv = bytes.from_str("ABCDEF")
    h = bv.slice(0, 4)
    print(head(h), at(bv, 2), at(bv, 3), words("ABCDE"), words(""))
    p = Packet(kind=1, body=bv.slice(1, 3))
    print(first(p), p.body.len(), p.body.read_u8(1))
    hx = bytes.from_hex("0a0b0C")
    print(hx.len(), hx.read_u8(2), 1 |> hx.read_u8())
    bad = bytes.from_hex("zzzz")
    odd = bytes.from_hex("abc")
    print(bad.len(), odd.len())
    cv = bv
    bv = bytes.from_str("A")
    print(cv.read_u8(3), bv.len())
    return 0
`, "67 -1\n1094861636 1128547654 -1 17220 0\n66 2 67\n3 12 11\n0 0\n68 1\n")
}

// A `?` that returns early closes nothing, on either backend. The VM closed
// every channel a local of the returning function held, also one that was
// only another name for a channel of the caller: the caller's next send
// failed and its recv gave None, where the native build went on.
func TestE2EEarlyReturnClosesNothing(t *testing.T) {
	runOnBothBackends(t, "try_keeps_channel", `import std.concurrent as conc

def step(ch: conc.Channel[int], r: Result[int, str]) -> Result[int, str]:
    c = ch
    v = r?
    return Ok(v)

def pick(ch: conc.Channel[int], o: Option[int]) -> Option[int]:
    c = ch
    v = o?
    return Some(v)

def main() -> int:
    ch = conc.Channel[int](cap=2)
    match step(ch, Err("boom")):
        Ok(v) -> print("ok", v)
        Err(e) -> print("failed", e)
    print("sent", ch.send(1))
    match pick(ch, None):
        Some(v) -> print("some", v)
        None -> print("none")
    print("sent", ch.send(2))
    match ch.recv():
        Some(v) -> print("got", v)
        None -> print("closed")
    match ch.recv():
        Some(v) -> print("got", v)
        None -> print("closed")
    return 0
`, "failed boom\nsent True\nnone\nsent True\ngot 1\ngot 2\n")
}

// A connection moved into a worker must stay open when the function that
// moved it later returns early through `?`.
func TestE2EMovedHandleSurvivesEarlyReturn(t *testing.T) {
	runOnBothBackends(t, "moved_then_try", movedThenTrySrc, "dispatch failed: boom\nreply=late\n")
}

// The native backend must evaluate calls and field reads once and in source
// order, skip the right operand of a short-circuit operator, fall through a
// failed match guard, and lower a match expression wherever it appears.
func TestE2EEvaluationOrderParity(t *testing.T) {
	runOnBothBackends(t, "evaluation_order", evaluationOrderSrc, evaluationOrderWant)
}

const evaluationOrderSrc = `import std.concurrent as conc

def a() -> int[1..1]:
    print("a")
    return 1

def b() -> int[2..2]:
    print("b")
    return 2

def add(x: int[0..5], y: int[0..5]) -> int[0..10]:
    return x + y

def yes(tag: str) -> bool:
    print(tag)
    return True

def zero(tag: str) -> int[0..0]:
    print(tag)
    return 0

def fail(tag: str) -> Result[bool, str]:
    print(tag)
    return Err(tag)

def guarded(skip: bool) -> Result[bool, str]:
    ok = skip or fail("or-rhs-try")?
    return Ok(ok)

def pick(n: int[0..9]) -> int[0..9]:
    match n:
        k if k > 5 -> return 1
        _ -> return 0
    return 9

def pick_expr(n: int[0..9]) -> int[0..9]:
    r = match n:
        k if k > 5 -> 1
        _ -> 0
    return r

def ladder(n: int[0..9]) -> str:
    if n > 5 and yes("first"):
        return "big"
    elif n > 2 and yes("second"):
        return "mid"
    elif yes("third"):
        return "small"
    return "none"

entity Box:
    v: int[0..10]

def reset(mut box: Box) -> int[1..1]:
    ensures: box.v == 0
    box.v = 0
    print("reset")
    return 1

def capacity(mut box: Box) -> int[1..4]:
    box.v = 2
    print("capacity")
    return 4

def main() -> int:
    s = add(a(), b())
    d = a() - b()
    m = min(a(), b())
    t = False and yes("and-rhs")
    u = True or yes("or-rhs")
    v = False implies yes("implies-rhs")
    print(f"s={s} d={d} m={m} t={t} u={u} v={v}")
    print(f"pick={pick(3)}{pick(7)} pick_expr={pick_expr(3)}{pick_expr(7)}")
    print(f"ladder={ladder(7)},{ladder(4)},{ladder(1)}")
    match guarded(True):
        Ok(x) -> print(f"guarded skip ok={x}")
        Err(e) -> print(f"guarded skip err={e}")
    match guarded(False):
        Ok(x) -> print(f"guarded ok={x}")
        Err(e) -> print(f"guarded err={e}")
    box = Box(v=0)
    box.v = match s:
        3 -> 7
        _ -> 8
    xs = [0, 0]
    xs[1] = match d:
        0 -> 3
        _ -> 4
    print(f"box={box.v} xs1={xs[1]}")
    one = reset(mut box)
    box.v += one
    print(f"compound={box.v}")
    box.v = 5
    total = 5 + reset(mut box)
    print(f"total={total} after={box.v}")
    ch = conc.Channel[int[0..9]](cap=capacity(mut box))
    ch.close()
    print(f"cap box={box.v}")
    ys: list[int[0..100]] = [5, 6]
    ys[0] += zero("index-rhs")
    print(f"ys0={ys[0]}")
    return 0
`

const evaluationOrderWant = `a
b
a
b
a
b
s=3 d=-1 m=1 t=False u=True v=True
pick=01 pick_expr=01
first
second
third
ladder=big,mid,small
guarded skip ok=True
or-rhs-try
guarded err=or-rhs-try
box=7 xs1=4
reset
compound=1
reset
total=6 after=0
capacity
cap box=2
index-rhs
ys0=5
`

// Element reads and writes behave the same for lists and maps on both backends.
func TestE2EElementAccessParity(t *testing.T) {
	runOnBothBackends(t, "element_access", elementAccessSrc, "a=1 b=7 xs=3,9\n")
}

const elementAccessSrc = `def zero() -> int[0..0]:
    return 0

def main() -> int:
    m: map[str, int[0..9]] = {"a": 1, "b": 2}
    m["a"] += zero()
    m["b"] = 7
    xs: list[int[0..9]] = [3, 4]
    xs[1] = 9
    a = m["a"]
    b = m["b"]
    print(f"a={a} b={b} xs={xs[0]},{xs[1]}")
    return 0
`

// Built-in functions and pipeline stages, named with or without std.fp and
// called in a pipeline or directly, do the same on both backends; a failed
// assert reports its message.
func TestE2EBuiltinsAndStagesParity(t *testing.T) {
	runOnBothBackends(t, "builtins_and_stages", builtinsAndStagesSrc, builtinsAndStagesWant)
}

// A lambda that is given a name takes the types of its first use; what a
// task, parallel_map and with_lock are given is called with what they have
// for it, and what they give has its type. Both backends do the same.
func TestE2ENamedLambdasParity(t *testing.T) {
	runOnBothBackends(t, "named_lambdas", namedLambdasSrc, "True False [2, 3] True Some(2) True [7]\n7 [1, 2, 3] 25 3\n")
}

// A lambda copies every variable its body names, wherever in the body the
// name is: in a pipe, an f-string, a map literal or a lambda inside it. The
// native build left those out or wrote the inner lambda inside the outer
// one, and did not compile.
func TestE2ELambdaCapturesParity(t *testing.T) {
	runOnBothBackends(t, "lambda_captures", lambdaCapturesSrc, "[2, 2] [1-3, 2-3] [{\"k\": 3}, {\"k\": 3}]\n[[4, 5], [6]] [[], [3]]\n[2, 2] [2, 2] 3-2 0\nTrue [2, 6]\n")
}

const lambdaCapturesSrc = `import std.concurrent as conc

def main() -> int:
    n: int[0..9] = 3
    xs: list[int[0..9]] = [1, 2]
    xss: list[list[int[0..9]]] = [[1, 2], [3]]
    o: Option[int[0..9]] = Some(2)
    a = xs |> map((q) => ([q, n] |> len()))
    b = xs |> map((q) => f"{q}-{n}")
    c = xs |> map((q) => {"k": n})
    print(a, b, c)
    e = xss |> map((ys) => (ys |> map((q) => q + n)))
    f = xss |> map((ys) => (ys |> filter((q) => q > len(ys))))
    print(e, f)
    u = xs |> map((q) => (o |> unwrap_or(n)))
    rs = conc.parallel_map(xs, (x) => ([x, n] |> len()))
    pool = conc.ThreadPool(1, 2)
    fut = pool.submit(() => f"{n}-{len(xs)}")
    r = fut.await()
    pool.shutdown()
    m = conc.Mutex(5)
    m.with_lock((v) => (xs |> filter((q) => q > n) |> len()))
    print(u, rs, r, m.get())
    k: int[0..9] = 1
    g = (v) => v > k
    k = 5
    zs: list[int[0..9]] = [1, 2, 6]
    print(g(2), zs |> filter(g))
    return 0
`

// A lambda held in a workflow variable is called in the step that makes it
// and in a later one. The native build gave () for the call.
func TestE2EWorkflowLambdaParity(t *testing.T) {
	runOnBothBackends(t, "workflow_lambda", workflowLambdaSrc, "True True\n[3] [2, 1, 0] True [3]\n1\n")
}

const workflowLambdaSrc = `workflow W(n: int[0..9]) -> int:
    verify: sound

    start -> b:
        k: int[0..9] = 2
        xs: list[int[0..9]] = [1, 2, 3]
        g = (v) => v > k
        print(g(n), g(5))

    step b -> done:
        ys = xs |> filter((q) => q > k)
        zs = xs |> map((q) => (xs |> filter((r) => r > q) |> len()))
        print(ys, zs, g(n), xs |> filter(g))
        return len(ys)

def main() -> int:
    print(run_workflow W(3))
    return 0
`

// A list, a map, an entity and a variant are references, so one can hold
// itself. Its text and its JSON have an end: where it is met again inside
// itself it is written `...`, and null in JSON. Both backends walked it
// until the stack ran out.
func TestE2ESelfHoldingValuesParity(t *testing.T) {
	runOnBothBackends(t, "self_holding", selfHoldingSrc, "N(by={}, kids=[..., N(by={}, kids=[...], next=Some(...), v=2)], next=None, v=1)\nN(by={}, kids=[], next=Some(N(by={}, kids=[...], next=Some(...), v=2)), v=1)\nN(by={\"me\": ...}, kids=[], next=None, v=1)\n[Node(...)] [[Node(...)], [Node(...)]]\n{\"kids\":[null]}\n")
}

const selfHoldingSrc = `import std.json as json

type T = Node(kids: list[T]) | Leaf

entity N:
    v: int
    kids: list[N]
    next: Option[N]
    by: map[str, N]

entity M:
    kids: list[M]

def main() -> int:
    a = N(v=1, kids=[], next=None, by={})
    b = N(v=2, kids=[a], next=Some(a), by={})
    a.kids = [a, b]
    print(a)
    a.kids = []
    a.next = Some(b)
    print(str(a))
    a.next = None
    a.by["me"] = a
    print(f"{a}")
    ks = [Leaf]
    ks[0] = Node(ks)
    print(ks, [ks, ks])
    m = M(kids=[])
    m.kids = [m]
    print(json.encode(m))
    return 0
`

// json.encode writes the same text on both backends: keys sorted, strings
// escaped as Go's encoding/json escapes them, a variant as its text. The
// native runtime wrote the fields of an entity in the order they are
// declared, control characters as they are, and null for a variant.
func TestE2EJsonEncodeParity(t *testing.T) {
	runOnBothBackends(t, "json_encode", jsonEncodeSrc, "{\"age\":-5,\"name\":\"a\\\"b\\\\c\\u003cd\\u003e\\u0026e\\n\\tf\",\"ok\":true,\"tags\":[\"x\",\"\xc3\xa9\"]}\n{\"a\":1,\"b\":2}\n[\"Circle(3)\",\"Dot\"]\nnull\n4\n\"s\" 7 false []\n\"c:\\u0001\\b\\f\x7f\\u001f|\"\n\"u:\\u2028\\u2029\xe2\x82\xac\xf0\x9f\x98\x80|\"\n\"bad:\\ufffd\\ufffd\\ufffd|\\ufffd\\ufffd|\\ufffd\\ufffd\\ufffd|\\ufffd\\ufffd\\ufffd\\ufffd|\\ufffd\"\n{\"a\\n\":[],\"q\\\"k\\u003c\":[{\"k\":\"v\"}]}\n[\"Word(say \\\"hi\\\" \\u0026 \\u003cgo\\u003e)\",\"Blank\"]\n[\"Node(...)\"]\n[[1,2],[]] {\"n\":null}\n")
}

const jsonEncodeSrc = "import std.json as json\n" +
	"\n" +
	"type Shape = Circle(r: int) | Dot\n" +
	"type T = Node(kids: list[T]) | Leaf\n" +
	"type W = Word(s: str) | Blank\n" +
	"\n" +
	"entity P:\n" +
	"    name: str\n" +
	"    age: int\n" +
	"    tags: list[str]\n" +
	"    ok: bool\n" +
	"\n" +
	"entity In:\n" +
	"    k: str\n" +
	"\n" +
	"def main() -> int:\n" +
	"    p = P(name=\"a\\\"b\\\\c<d>&e\\n\\tf\", age=-5, tags=[\"x\", \"\xc3\xa9\"], ok=True)\n" +
	"    print(json.encode(p))\n" +
	"    m: map[str, int] = {\"b\": 2, \"a\": 1}\n" +
	"    print(json.encode(m))\n" +
	"    print(json.encode([Circle(3), Dot]))\n" +
	"    o: Option[int] = None\n" +
	"    print(json.encode(o))\n" +
	"    print(json.encode(Some(4)))\n" +
	"    print(json.encode(\"s\"), json.encode(7), json.encode(False), json.encode([]))\n" +
	"    print(json.encode(\"c:\x01\x08\x0c\x7f\x1f|\"))\n" +
	"    print(json.encode(\"u:\xe2\x80\xa8\xe2\x80\xa9\xe2\x82\xac\xf0\x9f\x98\x80|\"))\n" +
	"    print(json.encode(\"bad:\xff\xe2\x80|\xc0\x80|\xed\xa0\x80|\xf4\x90\x80\x80|\xe2\"))\n" +
	"    mm: map[str, list[In]] = {\"q\\\"k<\": [In(k=\"v\")], \"a\\n\": []}\n" +
	"    print(json.encode(mm))\n" +
	"    print(json.encode([Word(\"say \\\"hi\\\" & <go>\"), Blank]))\n" +
	"    ks = [Leaf]\n" +
	"    ks[0] = Node(ks)\n" +
	"    print(json.encode(ks))\n" +
	"    print(json.encode([[1, 2], []]), json.encode({\"n\": None}))\n" +
	"    return 0\n"

// What json.encode writes, json.decode reads back on both backends: the
// native parser took the u of a \u escape for a letter. A handle and a
// lambda have the same text on both, in print and inside an encoded variant.
func TestE2EJsonRoundTripParity(t *testing.T) {
	runOnBothBackends(t, "json_round_trip", jsonRoundTripSrc, "True\n\"\xc3\xa9 \xf0\x9f\x98\x80 \xef\xbf\xbdx \xef\xbf\xbd \xef\xbf\xbdA / \\b\\f \xe2\x82\xac\"\n<handle:9> Some(<handle:9>) <handle:4> <fn>\nnull [null]\n")
}

const jsonRoundTripSrc = "import std.json as json\n" +
	"import std.bytes as bytes\n" +
	"import std.concurrent as conc\n" +
	"\n" +
	"entity Msg:\n" +
	"    text: str\n" +
	"\n" +
	"def show(t: str):\n" +
	"    match json.decode[Msg](t):\n" +
	"        Ok(back) ->\n" +
	"            print(json.encode(back.text))\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"\n" +
	"def main() -> int:\n" +
	"    m = Msg(text=\"a&b<c>d\\n\\te \\\"q\\\" \\\\ \xc3\xa9\")\n" +
	"    s = json.encode(m)\n" +
	"    match json.decode[Msg](s):\n" +
	"        Ok(back) ->\n" +
	"            print(back.text == m.text)\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"    show(\"{\\\"text\\\":\\\"\\\\u00e9 \\\\ud83d\\\\ude00 \\\\ud800x \\\\udc00 \\\\ud83d\\\\u0041 \\\\/ \\\\b\\\\f \\\\u20AC\\\"}\")\n" +
	"    bv = bytes.from_str(\"A\")\n" +
	"    ch = conc.Channel[int](cap=1)\n" +
	"    g = () => 1\n" +
	"    print(bv, Some(bv), ch, g)\n" +
	"    print(json.encode(Some(bv)), json.encode([bv]))\n" +
	"    return 0\n"

// json.decode[E] gives a value typed as E, so it checks all of E. It checked
// the int, bool and str fields of E itself and took every other field as the
// JSON gave it: a 0 in a list[int[1..9]], in a map, in an Option or in an
// entity inside E was an Ok, and the division the kernel had proved safe
// divided by zero on both backends; a number where a list[str] was declared
// was an Ok too. Each of these is an Err with the same words on both, an
// Option field that is absent or null is None, and what json.encode writes
// of an entity is read back.
func TestE2EJsonDecodeTypedParity(t *testing.T) {
	runOnBothBackends(t, "json_decode_typed", jsonDecodeTypedSrc, jsonDecodeTypedWant)
}

// Only a JSON object is an entity. A null was read by the VM as an object
// with no members, which gave an entity whose fields are all Options.
func TestE2EJsonDecodeTypedRootParity(t *testing.T) {
	runOnBothBackends(t, "json_decode_typed_root", `import std.json as json

entity E:
    o: Option[int[1..9]]

def show(raw: str) -> int:
    match json.decode[E](raw):
        Ok(e) ->
            print(e)
        Err(m) ->
            print("err")
    return 0

def main() -> int:
    show("{}")
    show("{\"o\":null}")
    show("{\"o\":4}")
    show("null")
    show(" null ")
    show("[]")
    show("5")
    show("\"s\"")
    show("true")
    return 0
`, "E(o=None)\nE(o=None)\nE(o=Some(4))\nerr\nerr\nerr\nerr\nerr\nerr\n")
}

const jsonDecodeTypedSrc = `import std.json as json

entity In:
    d: int[1..9]
    tag: str

entity Pair:
    lo: int
    hi: int
    invariant: lo <= hi

entity E:
    n: int[0..100]
    ok: bool
    s: str
    xs: list[int[1..9]]
    m: map[str, int[1..9]]
    o: Option[int[1..9]]
    inner: In
    ins: list[In]
    p: Option[Pair]
    mm: map[str, list[str]]

entity Node:
    v: int[1..9]
    kids: list[Node]

entity Opts:
    o: Option[Option[int[1..9]]]
    os: list[Option[int[1..9]]]

def show(raw: str) -> int:
    match json.decode[E](raw):
        Ok(e) ->
            for x in e.xs:
                print(10 / x)
            for q in e.ins:
                print(10 / q.d, q.tag + "!")
            match e.o:
                Some(v) ->
                    print(10 / v)
                None ->
                    print("none")
            if "a" in e.m:
                print(10 / e.m["a"])
            print(10 / e.inner.d, e)
            text = json.encode(e)
            print(text)
            match json.decode[E](text):
                Ok(again) ->
                    print(json.encode(again) == text)
                Err(m2) ->
                    print("round trip", m2)
        Err(m) ->
            print(m)
    return 0

def node(raw: str) -> int:
    match json.decode[Node](raw):
        Ok(e) ->
            print(e, json.encode(e))
        Err(m) ->
            print(m)
    return 0

def opts(raw: str) -> int:
    match json.decode[Opts](raw):
        Ok(e) ->
            print(e, json.encode(e))
        Err(m) ->
            print(m)
    return 0

def main() -> int:
    base = "\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[1,2],\"m\":{\"b\":2,\"a\":1},\"inner\":{\"d\":3,\"tag\":\"t\"},\"ins\":[{\"d\":4,\"tag\":\"u\"}],\"mm\":{\"k\":[\"x\"]}"
    show("{" + base + "}")
    show("{" + base + ",\"o\":5,\"p\":{\"lo\":1,\"hi\":2}}")
    show("{" + base + ",\"o\":null,\"p\":null}")
    show("{" + base + ",\"o\":0}")
    show("{" + base + ",\"o\":10}")
    show("{" + base + ",\"o\":\"x\"}")
    show("{" + base + ",\"p\":{\"lo\":3,\"hi\":2}}")
    show("{" + base + ",\"p\":{\"lo\":3}}")
    show("{" + base + ",\"p\":5}")
    show("{\"n\":101,\"ok\":true}")
    show("{\"n\":-1,\"ok\":true}")
    show("{\"n\":\"1\",\"ok\":true}")
    show("{\"n\":1,\"ok\":1}")
    show("{\"n\":1,\"ok\":true,\"s\":5}")
    show("{\"n\":1,\"ok\":true,\"s\":null}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\"}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":5}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":null}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[1,0]}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[1,\"q\"]}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[1,[2],null]}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":[]}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{\"z\":0,\"a\\\"b\":0}}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{\"a\":true}}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":[]}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":{\"d\":0,\"tag\":\"t\"}}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":{\"d\":1}}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":{\"d\":1,\"tag\":\"t\"},\"ins\":[{\"d\":1,\"tag\":\"t\"},{\"d\":1,\"tag\":2}]}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":{\"d\":1,\"tag\":\"t\"},\"ins\":[{\"d\":10,\"tag\":\"t\"}]}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":{\"d\":1,\"tag\":\"t\"},\"ins\":[],\"mm\":{\"k\":[\"x\",1]}}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":{\"d\":1,\"tag\":\"t\"},\"ins\":[],\"mm\":{\"k\":\"x\"}}")
    show("{\"n\":1,\"ok\":true,\"s\":\"a\",\"xs\":[],\"m\":{},\"inner\":{\"d\":1,\"tag\":\"t\",\"extra\":[1]},\"ins\":[],\"mm\":{},\"zzz\":1}")
    node("{\"v\":1,\"kids\":[{\"v\":2,\"kids\":[]},{\"v\":3,\"kids\":[{\"v\":4,\"kids\":[]}]}]}")
    node("{\"v\":1,\"kids\":[{\"v\":2,\"kids\":[]},{\"v\":3,\"kids\":[{\"v\":0,\"kids\":[]}]}]}")
    node("{\"v\":1,\"kids\":[{\"v\":2}]}")
    opts("{\"os\":[1,null,9]}")
    opts("{\"o\":3,\"os\":[]}")
    opts("{\"o\":0,\"os\":[]}")
    opts("{\"os\":[1,null,10]}")
    opts("{}")
    return 0
`

const jsonDecodeTypedWant = `10
5
2 u!
none
10
3 E(inner=In(d=3, tag=t), ins=[In(d=4, tag=u)], m={"a": 1, "b": 2}, mm={"k": [x]}, n=1, o=None, ok=True, p=None, s=a, xs=[1, 2])
{"inner":{"d":3,"tag":"t"},"ins":[{"d":4,"tag":"u"}],"m":{"a":1,"b":2},"mm":{"k":["x"]},"n":1,"o":null,"ok":true,"p":null,"s":"a","xs":[1,2]}
True
10
5
2 u!
2
10
3 E(inner=In(d=3, tag=t), ins=[In(d=4, tag=u)], m={"a": 1, "b": 2}, mm={"k": [x]}, n=1, o=Some(5), ok=True, p=Some(Pair(hi=2, lo=1)), s=a, xs=[1, 2])
{"inner":{"d":3,"tag":"t"},"ins":[{"d":4,"tag":"u"}],"m":{"a":1,"b":2},"mm":{"k":["x"]},"n":1,"o":5,"ok":true,"p":{"hi":2,"lo":1},"s":"a","xs":[1,2]}
True
10
5
2 u!
none
10
3 E(inner=In(d=3, tag=t), ins=[In(d=4, tag=u)], m={"a": 1, "b": 2}, mm={"k": [x]}, n=1, o=None, ok=True, p=None, s=a, xs=[1, 2])
{"inner":{"d":3,"tag":"t"},"ins":[{"d":4,"tag":"u"}],"m":{"a":1,"b":2},"mm":{"k":["x"]},"n":1,"o":null,"ok":true,"p":null,"s":"a","xs":[1,2]}
True
schema violation: E.o=0 below minimum 1
schema violation: E.o=10 exceeds maximum 9
schema error: field E.o must be integer
entity invariant violated for Pair on JSON input
schema error: missing field E.p.hi
schema error: field E.p must be Pair
schema violation: E.n=101 exceeds maximum 100
schema violation: E.n=-1 below minimum 0
schema error: field E.n must be integer
schema error: field E.ok must be bool
schema error: field E.s must be str
schema error: field E.s must be str
schema error: missing field E.xs
schema error: field E.xs must be list
schema error: field E.xs must be list
schema violation: E.xs[1]=0 below minimum 1
schema error: field E.xs[1] must be integer
schema error: field E.xs[1] must be integer
schema error: field E.m must be map
schema violation: E.m["a\"b"]=0 below minimum 1
schema error: field E.m["a"] must be integer
schema error: field E.inner must be In
schema violation: E.inner.d=0 below minimum 1
schema error: missing field E.inner.tag
schema error: field E.ins[1].tag must be str
schema violation: E.ins[0].d=10 exceeds maximum 9
schema error: field E.mm["k"][1] must be str
schema error: field E.mm["k"] must be list
none
10 E(inner=In(d=1, tag=t), ins=[], m={}, mm={}, n=1, o=None, ok=True, p=None, s=a, xs=[])
{"inner":{"d":1,"tag":"t"},"ins":[],"m":{},"mm":{},"n":1,"o":null,"ok":true,"p":null,"s":"a","xs":[]}
True
Node(kids=[Node(kids=[], v=2), Node(kids=[Node(kids=[], v=4)], v=3)], v=1) {"kids":[{"kids":[],"v":2},{"kids":[{"kids":[],"v":4}],"v":3}],"v":1}
schema violation: Node.kids[1].kids[0].v=0 below minimum 1
schema error: missing field Node.kids[0].kids
Opts(o=None, os=[Some(1), None, Some(9)]) {"o":null,"os":[1,null,9]}
Opts(o=Some(Some(3)), os=[]) {"o":3,"os":[]}
schema violation: Opts.o=0 below minimum 1
schema violation: Opts.os[2]=10 exceeds maximum 9
schema error: missing field Opts.os
`

// A JSON text is read as one value, or refused with one message, by both
// backends: each has the same parser of RFC 8259. The native one took 01,
// +1, a text with more after its value, an escape that is none and a
// control character in a string, and read a number with strtoll to where
// its digits ended, while the VM read numbers as float64 and so gave
// 9007199254740993 as 9007199254740992; an untyped null was {} on the VM.
// Every text is in a file, so that it holds the bytes a source text cannot.
func TestE2EJsonDecodeParserParity(t *testing.T) {
	dir := t.TempDir()
	var paths, want strings.Builder
	for i, c := range jsonParserCases {
		path := filepath.Join(dir, fmt.Sprintf("%03d.json", i))
		if err := os.WriteFile(path, []byte(c.text), 0o644); err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&paths, "        %q,\n", path)
		want.WriteString(c.untyped + "\n" + c.typed + "\n")
	}
	src := strings.ReplaceAll(jsonParserSrc, "PATHS\n", paths.String())
	runOnBothBackends(t, "json_decode_parser", src, want.String())
}

const jsonParserSrc = `import std.json as json
import std.fs as fs

entity E:
    n: int
    s: Option[str]
    xs: Option[list[int[0..9]]]

def show(t: str) -> int:
    match json.decode(t):
        Ok(v) ->
            print("ok", json.encode(v))
        Err(m) ->
            print(m)
    match json.decode[E](t):
        Ok(e) ->
            print("ok", json.encode(e))
        Err(m) ->
            print(m)
    return 0

def main() -> int:
    paths: list[str] = [
PATHS
    ]
    for p in paths:
        match fs.read_text(p):
            Ok(t) ->
                show(t)
            Err(m) ->
                print("io", m)
    return 0
`

var jsonParserCases = []struct{ text, untyped, typed string }{
	{"null",
		"ok null",
		"schema error: E must be object"},
	{" true ",
		"ok true",
		"schema error: E must be object"},
	{"false",
		"ok false",
		"schema error: E must be object"},
	{"0",
		"ok 0",
		"schema error: E must be object"},
	{"-0",
		"ok 0",
		"schema error: E must be object"},
	{"\"s\"",
		"ok \"s\"",
		"schema error: E must be object"},
	{"[]",
		"ok []",
		"schema error: E must be object"},
	{"{}",
		"ok {}",
		"schema error: missing field E.n"},
	{"\t\r\n {\"n\":1} \n",
		"ok {\"n\":1}",
		"ok {\"n\":1,\"s\":null,\"xs\":null}"},
	{"{\"n\":01}",
		"invalid JSON at offset 6: unexpected character",
		"invalid JSON at offset 6: unexpected character"},
	{"{\"n\":+1}",
		"invalid JSON at offset 5: unexpected character",
		"invalid JSON at offset 5: unexpected character"},
	{"{\"n\":-}",
		"invalid JSON at offset 6: unexpected character",
		"invalid JSON at offset 6: unexpected character"},
	{"{\"n\":1.0}",
		"invalid JSON at offset 5: number is not an int",
		"schema error: field E.n must be integer"},
	{"{\"n\":1e2}",
		"invalid JSON at offset 5: number is not an int",
		"schema error: field E.n must be integer"},
	{"{\"n\":1.}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"{\"n\":.5}",
		"invalid JSON at offset 5: unexpected character",
		"invalid JSON at offset 5: unexpected character"},
	{"{\"n\":1e}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"{\"n\":0x10}",
		"invalid JSON at offset 6: unexpected character",
		"invalid JSON at offset 6: unexpected character"},
	{"{\"n\":9007199254740993}",
		"ok {\"n\":9007199254740993}",
		"ok {\"n\":9007199254740993,\"s\":null,\"xs\":null}"},
	{"{\"n\":9223372036854775807}",
		"ok {\"n\":9223372036854775807}",
		"ok {\"n\":9223372036854775807,\"s\":null,\"xs\":null}"},
	{"{\"n\":-9223372036854775808}",
		"ok {\"n\":-9223372036854775808}",
		"ok {\"n\":-9223372036854775808,\"s\":null,\"xs\":null}"},
	{"{\"n\":9223372036854775808}",
		"invalid JSON at offset 5: number is not an int",
		"schema error: field E.n must be integer"},
	{"{\"n\":-9223372036854775809}",
		"invalid JSON at offset 5: number is not an int",
		"schema error: field E.n must be integer"},
	{"092233720368547758081",
		"invalid JSON at offset 1: unexpected character",
		"invalid JSON at offset 1: unexpected character"},
	{"{\"n\":1,\"x\":1.5,\"y\":[1e9,{\"z\":-0.0}],\"w\":99999999999999999999}",
		"invalid JSON at offset 11: number is not an int",
		"ok {\"n\":1,\"s\":null,\"xs\":null}"},
	{"{\"n\":1,\"xs\":[1,2.0]}",
		"invalid JSON at offset 15: number is not an int",
		"schema error: field E.xs[1] must be integer"},
	{"{\"n\":1} x",
		"invalid JSON at offset 8: unexpected character",
		"invalid JSON at offset 8: unexpected character"},
	{"{\"n\":1}}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"{\"n\":1}{\"n\":2}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"[1] 2",
		"invalid JSON at offset 4: unexpected character",
		"invalid JSON at offset 4: unexpected character"},
	{"",
		"invalid JSON at offset 0: unexpected end of text",
		"invalid JSON at offset 0: unexpected end of text"},
	{"   ",
		"invalid JSON at offset 3: unexpected end of text",
		"invalid JSON at offset 3: unexpected end of text"},
	{"{\"n\":1,}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"{,\"n\":1}",
		"invalid JSON at offset 1: unexpected character",
		"invalid JSON at offset 1: unexpected character"},
	{"{\"n\" 1}",
		"invalid JSON at offset 5: unexpected character",
		"invalid JSON at offset 5: unexpected character"},
	{"{\"n\":1 \"s\":\"a\"}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"{n:1}",
		"invalid JSON at offset 1: unexpected character",
		"invalid JSON at offset 1: unexpected character"},
	{"{'n':1}",
		"invalid JSON at offset 1: unexpected character",
		"invalid JSON at offset 1: unexpected character"},
	{"{\"n\":1",
		"invalid JSON at offset 6: unexpected end of text",
		"invalid JSON at offset 6: unexpected end of text"},
	{"{\"n\":",
		"invalid JSON at offset 5: unexpected end of text",
		"invalid JSON at offset 5: unexpected end of text"},
	{"[1,]",
		"invalid JSON at offset 3: unexpected character",
		"invalid JSON at offset 3: unexpected character"},
	{"[1 2]",
		"invalid JSON at offset 3: unexpected character",
		"invalid JSON at offset 3: unexpected character"},
	{"[",
		"invalid JSON at offset 1: unexpected end of text",
		"invalid JSON at offset 1: unexpected end of text"},
	{"{\"n\":[1,2}",
		"invalid JSON at offset 9: unexpected character",
		"invalid JSON at offset 9: unexpected character"},
	{"nul",
		"invalid JSON at offset 0: unexpected character",
		"invalid JSON at offset 0: unexpected character"},
	{"nulll",
		"invalid JSON at offset 4: unexpected character",
		"invalid JSON at offset 4: unexpected character"},
	{"True",
		"invalid JSON at offset 0: unexpected character",
		"invalid JSON at offset 0: unexpected character"},
	{"{\"n\":1,\"s\":nul}",
		"invalid JSON at offset 11: unexpected character",
		"invalid JSON at offset 11: unexpected character"},
	{"{\"n\":1,\"s\":\"a\\\"b\\\\c\\/d\\b\\f\\n\\r\\t\"}",
		"ok {\"n\":1,\"s\":\"a\\\"b\\\\c/d\\b\\f\\n\\r\\t\"}",
		"ok {\"n\":1,\"s\":\"a\\\"b\\\\c/d\\b\\f\\n\\r\\t\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\\q\"}",
		"invalid JSON at offset 12: invalid escape",
		"invalid JSON at offset 12: invalid escape"},
	{"{\"n\":1,\"s\":\"\\u12\"}",
		"invalid JSON at offset 12: invalid escape",
		"invalid JSON at offset 12: invalid escape"},
	{"{\"n\":1,\"s\":\"\\u12g4\"}",
		"invalid JSON at offset 12: invalid escape",
		"invalid JSON at offset 12: invalid escape"},
	{"{\"n\":1,\"s\":\"\\U0041\"}",
		"invalid JSON at offset 12: invalid escape",
		"invalid JSON at offset 12: invalid escape"},
	{"{\"n\":1,\"s\":\"\\u0041\\u00e9\\u4e2d\"}",
		"ok {\"n\":1,\"s\":\"A\xc3\xa9\xe4\xb8\xad\"}",
		"ok {\"n\":1,\"s\":\"A\xc3\xa9\xe4\xb8\xad\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\\ud83d\\ude00\"}",
		"ok {\"n\":1,\"s\":\"\xf0\x9f\x98\x80\"}",
		"ok {\"n\":1,\"s\":\"\xf0\x9f\x98\x80\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\\ud83d\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\\ude00x\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbdx\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbdx\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\\ud83d\\u0041\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbdA\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbdA\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\\ud83d\\ud83d\\ude00\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xf0\x9f\x98\x80\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xf0\x9f\x98\x80\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"a\tb\"}",
		"invalid JSON at offset 13: control character in string",
		"invalid JSON at offset 13: control character in string"},
	{"{\"n\":1,\"s\":\"a\nb\"}",
		"invalid JSON at offset 13: control character in string",
		"invalid JSON at offset 13: control character in string"},
	{"{\"n\":1,\"s\":\"a\x01b\"}",
		"invalid JSON at offset 13: control character in string",
		"invalid JSON at offset 13: control character in string"},
	{"{\"n\":1,\"s\":\"a\x7fb\"}",
		"ok {\"n\":1,\"s\":\"a\x7fb\"}",
		"ok {\"n\":1,\"s\":\"a\x7fb\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"abc",
		"invalid JSON at offset 15: unexpected end of text",
		"invalid JSON at offset 15: unexpected end of text"},
	{"{\"n\":1,\"s\":\"abc\\\"}",
		"invalid JSON at offset 18: unexpected end of text",
		"invalid JSON at offset 18: unexpected end of text"},
	{"{\"n\":1,\"s\":\"\\",
		"invalid JSON at offset 13: unexpected end of text",
		"invalid JSON at offset 13: unexpected end of text"},
	{"{\"n\":1,\"s\":\"\xc3\xa9 \xe4\xb8\xad \xf0\x9f\x98\x80\"}",
		"ok {\"n\":1,\"s\":\"\xc3\xa9 \xe4\xb8\xad \xf0\x9f\x98\x80\"}",
		"ok {\"n\":1,\"s\":\"\xc3\xa9 \xe4\xb8\xad \xf0\x9f\x98\x80\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\xff\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\xc3\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"a\xed\xa0\x80b\"}",
		"ok {\"n\":1,\"s\":\"a\xef\xbf\xbd\xef\xbf\xbd\xef\xbf\xbdb\"}",
		"ok {\"n\":1,\"s\":\"a\xef\xbf\xbd\xef\xbf\xbd\xef\xbf\xbdb\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\xc0\xaf\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xef\xbf\xbd\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xef\xbf\xbd\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\xf4\x90\x80\x80\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xef\xbf\xbd\xef\xbf\xbd\xef\xbf\xbd\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xef\xbf\xbd\xef\xbf\xbd\xef\xbf\xbd\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\xe4\xb8\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xef\xbf\xbd\"}",
		"ok {\"n\":1,\"s\":\"\xef\xbf\xbd\xef\xbf\xbd\",\"xs\":null}"},
	{"{\"n\":1,\"s\":\"\\u0000\"}",
		"invalid JSON at offset 12: NUL in string",
		"invalid JSON at offset 12: NUL in string"},
	{"{\"n\":1,\"zz\\u0000\":2}",
		"invalid JSON at offset 10: NUL in string",
		"invalid JSON at offset 10: NUL in string"},
	{"{\"n\":1,\"s\":\"\\\\u0000\"}",
		"ok {\"n\":1,\"s\":\"\\\\u0000\"}",
		"ok {\"n\":1,\"s\":\"\\\\u0000\",\"xs\":null}"},
	{"{\"n\":1,\x0b\"s\":\"a\"}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"{\"n\":1,\x0c\"s\":\"a\"}",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"\xc2\xa0{\"n\":1}",
		"invalid JSON at offset 0: unexpected character",
		"invalid JSON at offset 0: unexpected character"},
	{"\xef\xbb\xbf{\"n\":1}",
		"invalid JSON at offset 0: unexpected character",
		"invalid JSON at offset 0: unexpected character"},
	{"{\"n\":1}\x1f",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"{\"n\":1,\"n\":2}",
		"ok {\"n\":2}",
		"ok {\"n\":2,\"s\":null,\"xs\":null}"},
	{"{\"n\":\"x\",\"n\":3}",
		"ok {\"n\":3}",
		"ok {\"n\":3,\"s\":null,\"xs\":null}"},
	{"{\"n\":3,\"n\":\"x\"}",
		"ok {\"n\":\"x\"}",
		"schema error: field E.n must be integer"},
	{"{\"\xff\":1,\"\xfe\":2,\"n\":4}",
		"ok {\"n\":4,\"\xef\xbf\xbd\":2}",
		"ok {\"n\":4,\"s\":null,\"xs\":null}"},
	{"{\"n\":1,\"\\u006e\":5}",
		"ok {\"n\":5}",
		"ok {\"n\":5,\"s\":null,\"xs\":null}"},
	{"[{\"n\":1}]",
		"ok [{\"n\":1}]",
		"schema error: E must be object"},
	{"\"{\\\"n\\\":1}\"",
		"ok \"{\\\"n\\\":1}\"",
		"schema error: E must be object"},
	{"7",
		"ok 7",
		"schema error: E must be object"},
	{"{\"n\":1}//c",
		"invalid JSON at offset 7: unexpected character",
		"invalid JSON at offset 7: unexpected character"},
	{"/*c*/{\"n\":1}",
		"invalid JSON at offset 0: unexpected character",
		"invalid JSON at offset 0: unexpected character"},
	{"{\"n\":1,\"s\":NaN}",
		"invalid JSON at offset 11: unexpected character",
		"invalid JSON at offset 11: unexpected character"},
	{"{\"n\":Infinity}",
		"invalid JSON at offset 5: unexpected character",
		"invalid JSON at offset 5: unexpected character"},
	{"{\"n\":1,\"xs\":[1,,2]}",
		"invalid JSON at offset 15: unexpected character",
		"invalid JSON at offset 15: unexpected character"},
	{"{\"n\":1,\"xs\":[9],\"s\":null}",
		"ok {\"n\":1,\"s\":null,\"xs\":[9]}",
		"ok {\"n\":1,\"s\":null,\"xs\":[9]}"},
	{strings.Repeat("[", 1000) + strings.Repeat("]", 1000),
		"ok " + strings.Repeat("[", 1000) + strings.Repeat("]", 1000),
		"schema error: E must be object"},
	{strings.Repeat("[", 1001) + strings.Repeat("]", 1001),
		"invalid JSON at offset 1000: nested too deep",
		"invalid JSON at offset 1000: nested too deep"},
	{"{\"n\":1,\"k\":" + strings.Repeat("[", 999) + strings.Repeat("]", 999) + "}",
		"ok {\"k\":" + strings.Repeat("[", 999) + strings.Repeat("]", 999) + ",\"n\":1}",
		"ok {\"n\":1,\"s\":null,\"xs\":null}"},
	{"{\"n\":1,\"k\":" + strings.Repeat("[", 1000) + strings.Repeat("]", 1000) + "}",
		"invalid JSON at offset 1010: nested too deep",
		"invalid JSON at offset 1010: nested too deep"},
	{strings.Repeat("[", 5000),
		"invalid JSON at offset 1000: nested too deep",
		"invalid JSON at offset 1000: nested too deep"},
}

// A JSON text with \u0000 in a string or a key is an Err on both backends:
// a native string ends at a NUL, so it read "ab\u0000cd" as "ab" where the
// VM read five characters. An escaped backslash before u0000 is no NUL, and
// a NUL in a member that a later one with the same key replaces is one.
func TestE2EJsonDecodeNULParity(t *testing.T) {
	runOnBothBackends(t, "json_decode_nul", jsonDecodeNULSrc, "err\nerr\nok 8 \"a\\\\u0000b\"\nerr\nerr\nok 15 \"q\\\\\\\\u0000 \\\"u0000\"\n")
}

const jsonDecodeNULSrc = "import std.json as json\n" +
	"\n" +
	"entity Msg:\n" +
	"    text: str\n" +
	"\n" +
	"def main() -> int:\n" +
	"    match json.decode[Msg](\"{\\\"text\\\":\\\"ab\\\\u0000cd\\\"}\"):\n" +
	"        Ok(back) ->\n" +
	"            print(\"ok\", len(back.text), json.encode(back.text))\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"    match json.decode[Msg](\"{\\\"te\\\\u0000xt\\\":\\\"q\\\", \\\"text\\\":\\\"z\\\"}\"):\n" +
	"        Ok(back) ->\n" +
	"            print(\"ok\", len(back.text), json.encode(back.text))\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"    match json.decode[Msg](\"{\\\"text\\\":\\\"a\\\\\\\\u0000b\\\"}\"):\n" +
	"        Ok(back) ->\n" +
	"            print(\"ok\", len(back.text), json.encode(back.text))\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"    match json.decode[Msg](\"{\\\"text\\\":\\\"z\\\", \\\"more\\\":[{\\\"k\\\":\\\"\\\\u0000\\\"}]}\"):\n" +
	"        Ok(back) ->\n" +
	"            print(\"ok\", len(back.text), json.encode(back.text))\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"    match json.decode[Msg](\"{\\\"text\\\":\\\"a\\\\u0000\\\", \\\"text\\\":\\\"z\\\"}\"):\n" +
	"        Ok(back) ->\n" +
	"            print(\"ok\", len(back.text), json.encode(back.text))\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"    match json.decode[Msg](\"{\\\"text\\\":\\\"q\\\\\\\\\\\\\\\\u0000 \\\\\\\"u0000\\\"}\"):\n" +
	"        Ok(back) ->\n" +
	"            print(\"ok\", len(back.text), json.encode(back.text))\n" +
	"        Err(e) ->\n" +
	"            print(\"err\")\n" +
	"    return 0\n"

// A lambda in a fork branch is a function of its own. The native build wrote
// it inside the function of the branch and did not compile.
func TestE2EForkBranchLambdaParity(t *testing.T) {
	runOnBothBackends(t, "fork_branch_lambda", forkBranchLambdaSrc, "1 3\n1\n")
}

const forkBranchLambdaSrc = `workflow W(n: int[0..9]) -> int:
    verify: sound

    start -> split:
        k: int[0..9] = 2
        xs: list[int[0..9]] = [1, 2, 3]
        a = 0
        b = 0

    fork split:
        branch left:
            a = xs |> filter((q) => q > k) |> len()
        branch right:
            b = xs |> map((q) => (xs |> filter((r) => r > q) |> len())) |> len()
    join both

    step fin after both -> done:
        print(a, b)
        return a

def main() -> int:
    print(run_workflow W(3))
    return 0
`

// What `None`, `[]`, `{}` and `Ok(1)` leave open is said by the declared type
// of the variable, and both backends run the program alike.
func TestE2EDeclaredOpenTypesParity(t *testing.T) {
	runOnBothBackends(t, "declared_open_types", declaredOpenTypesSrc, "Some(3) [Some(4)] {\"a\": 5} [Ok(1), Ok(2)] Some(6) [1]\n")
}

const declaredOpenTypesSrc = `import std.concurrent as conc
import std.requests as req

def main() -> int:
    m: conc.Mutex[Option[int]] = conc.Mutex(None)
    m.set(Some(3))
    xs: list[Option[int]] = [None]
    xs[0] = Some(4)
    d: map[str, int] = {}
    d["a"] = 5
    pool = conc.ThreadPool(2, 2)
    f1 = pool.submit(() => Ok(1))
    f2 = pool.submit(() => Ok(2))
    rs: list[Result[int, str]] = req.gather([f1, f2])
    pool.shutdown()
    o: Option[int] = None
    o = Some(6)
    ys: list[int] = []
    ys = [1]
    print(m.get(), xs, d, rs, o, ys)
    return 0
`

const namedLambdasSrc = `import std.concurrent as conc

def work(x: int[0..100]) -> int[0..100]:
    return x

def main() -> int:
    g = (v) => v > 1
    k = (v) => [v]
    h = (w) => g(w)
    xs: list[int[0..9]] = [1, 2, 3]
    print(g(2), h(0), xs |> filter(g), xs |> any(g), xs |> find(g), 5 |> g(), k(7))
    m = conc.Mutex(5)
    m.with_lock((v) => 7)
    rs = conc.parallel_map(xs, (x) => work(x))
    pool = conc.ThreadPool(1, 2)
    f = pool.submit(() => work(4))
    r = f.await()
    pool.shutdown()
    if r > 0 and len(rs) > 2:
        print(m.get(), rs, 100 / r, rs[2])
    return 0
`

// A failed assert reports its message and exits with 1 on both backends,
// whatever the message is: one of a type sema does not know is still a value.
func TestE2EFailedAssertParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	for name, tc := range map[string]struct{ args, want string }{
		"message":    {`x == 2, "boom"`, "runtime error: boom\n"},
		"no_message": {`x == 2`, "runtime error: assertion failed\n"},
	} {
		src := "def main() -> int:\n    x = 1\n    print(\"before\")\n    assert(" + tc.args + ")\n    return 0\n"
		path := filepath.Join(tmp, name+".anm")
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		want := "before\n" + tc.want
		vmOut, err := exec.Command(animaBin, "run", path).CombinedOutput()
		if err == nil || string(vmOut) != want {
			t.Errorf("%s: VM: err=%v, output:\n%s\nwant:\n%s", name, err, vmOut, want)
		}
		nativeBin := filepath.Join(tmp, name)
		if out, err := exec.Command(animaBin, "build", "-o", nativeBin, path).CombinedOutput(); err != nil {
			t.Fatalf("%s: anima build failed: %v\n%s", name, err, out)
		}
		natOut, err := exec.Command(nativeBin).CombinedOutput()
		if exit, ok := err.(*exec.ExitError); !ok || exit.ExitCode() != 1 || string(natOut) != want {
			t.Errorf("%s: native: err=%v, output:\n%s\nwant:\n%s", name, err, natOut, want)
		}
	}
}

const builtinsAndStagesSrc = `import std.fp as fp

def main() -> int:
    xs: list[int[1..9]] = [1, 2, 3]
    o: Option[int] = Some(1)
    print(xs |> fp.map(x => x) |> fp.take(2), xs |> fp.sum(), xs |> drop(1))
    print(o |> fp.unwrap_or(0), o |> and_then(v => Some(v)))
    g = (v) => v > 1
    print(xs |> filter(g) |> fold(0, (a, x) => x), xs |> any(g), xs |> all(g), xs |> find(g))
    print(fp.map(xs, x => x), fp.take(xs, 2), fp.sum(xs), fp.unwrap_or(o, 0), fp.fold(xs, 0, (a, x) => x))
    print(fp.filter(xs, g), fp.any(xs, g), fp.find(xs, x => x > 5), fp.drop(xs, 2))
    h = (a, b) => b
    k = () => 7
    k2 = (v) => v
    print(h(1, 2), k(), abs(0 - 3), min(1, 2), max(1, 2), str(5), len("ab"))
    print(1 |> h(2), 1 |> k2(), 1 |> k2, 0 - 3 |> abs(), 5 |> str(), 2 |> min(1), "ab" |> len(), xs |> len)
    assert(len(xs) == 3, "three")
    assert(True)
    return 0
`

const builtinsAndStagesWant = `[1, 2] 6 [2, 3]
1 Some(1)
3 True False Some(2)
[1, 2, 3] [1, 2] 6 1 3
[2, 3] True None [3]
2 7 3 1 2 5 2
2 1 1 3 5 1 2 3
`

// A literal or range nested in a variant pattern must be compared, on both
// backends, instead of matching every value of the variant.
func TestE2ENestedPatternParity(t *testing.T) {
	runOnBothBackends(t, "nested_patterns", nestedPatternSrc,
		"zero small other 5 too big\nempty circle circle 2 flat rect 2x3 dot\nfive some 6 none\n")
}

const nestedPatternSrc = `type Shape = Circle(r: int[0..9]) | Rect(w: int[0..9], h: int[0..9]) | Dot

def get(n: int[0..9]) -> Result[int, str]:
    if n > 7:
        return Err("big")
    return Ok(n)

def classify(n: int[0..9]) -> str:
    match get(n):
        Ok(0) -> return "zero"
        Ok(1..3) -> return "small"
        Ok(k) -> return f"other {k}"
        Err("big") -> return "too big"
        Err(e) -> return e
    return "?"

def area(s: Shape) -> str:
    return match s:
        Circle(0) -> "empty circle"
        Circle(r) -> f"circle {r}"
        Rect(w, 0) -> "flat"
        Rect(w, h) -> f"rect {w}x{h}"
        Dot -> "dot"

def opt(o: Option[int]) -> str:
    match o:
        Some(5) -> return "five"
        Some(x) -> return f"some {x}"
        None -> return "none"
    return "?"

def main() -> int:
    print(f"{classify(0)} {classify(2)} {classify(5)} {classify(9)}")
    print(f"{area(Circle(r=0))} {area(Circle(r=2))} {area(Rect(w=2, h=0))} {area(Rect(w=2, h=3))} {area(Dot)}")
    print(f"{opt(Some(5))} {opt(Some(6))} {opt(None)}")
    return 0
`

// An arm that is not taken binds nothing: neither a pattern that fails
// after one of its names was reached, nor one whose guard fails.
// ==, <, in, and, or mean the same on both backends: lists, maps and
// variants are equal by what they hold (a value that holds itself included),
// an entity is equal to itself only, strings are ordered byte by byte.
func TestE2EComparisonsParity(t *testing.T) {
	runOnBothBackends(t, "comparisons", comparisonsSrc, "True False False True\nTrue False\nTrue False True\nFalse True True True\nTrue False True True\nTrue False True\nTrue False\nTrue False True True False True\nTrue False True False True False True\nTrue False True True\nFalse True True False False True\n")
}

const comparisonsSrc = `type P = Pair(a: int, b: str) | Zed
type T = Node(kids: list[T]) | Leaf

entity Box:
    n: int[0..9]

def main() -> int:
    xs = [1, 2, 3]
    ys = [1, 2, 3]
    print(xs == ys, xs != ys, xs == [1, 2], xs == xs)
    print([[1], [2, 3]] == [[1], [2, 3]], [[1], [2, 3]] == [[1], [2, 4]])
    m1: map[str, int] = {"a": 1, "b": 2}
    m2: map[str, int] = {"b": 2, "a": 1}
    m3: map[str, int] = {"a": 1}
    print(m1 == m2, m1 == m3, m1 != m3)
    b1 = Box(n=1)
    b2 = Box(n=1)
    b3 = b1
    print(b1 == b2, b1 == b1, b3 == b1, b1 != b2)
    print(Pair(1, "x") == Pair(1, "x"), Pair(1, "x") == Pair(1, "y"), Zed == Zed, Zed != Pair(1, "x"))
    print(Some([1]) == Some([1]), Some([b1]) == Some([b2]), Some([b1]) == Some([b3]))
    ks = [Leaf]
    ks[0] = Node(ks)
    js = [Leaf]
    js[0] = Node(js)
    print(ks == js, ks == [Leaf])
    print("a" < "b", "b" < "a", "ab" <= "ab", "abc" > "ab", "B" >= "a", "" < "a")
    print(2 in xs, 5 in xs, "a" in m1, "z" in m1, "bc" in "abcd", "cb" in "abcd", "" in "")
    print([1] in [[2], [1]], b2 in [b1], b3 in [b1], Zed in [Pair(1, "x"), Zed])
    t = True
    f = False
    print(t and f, t or f, f implies t, t implies f, not t, t and t)
    return 0
`

// A variable that a fork branch gives another list or map holds it after the
// join on both backends: also when the new list holds what the old one held,
// and when a later branch did not touch the variable.
func TestE2EForkJoinKeepsReboundContainersParity(t *testing.T) {
	runOnBothBackends(t, "fork_equal_list", forkEqualListSrc, "[7] [1] 5\n5\n")
	runOnBothBackends(t, "fork_other_list", forkOtherListSrc, "[2, 3] {\"b\": 2} 5\n5\n")
}

const forkEqualListSrc = `workflow Tally(n: int) -> int:
    verify: sound
    start -> work:
        xs = [1]
        ys = xs
        k = 0
    fork work:
        branch a:
            xs = [1]
        branch b:
            k = 5
    join j
    step finish after j -> done:
        xs[0] = 7
        print(xs, ys, k)
        return k

def main() -> int:
    r = run_workflow Tally(1)
    print(r)
    return 0
`

const forkOtherListSrc = `workflow Tally(n: int) -> int:
    verify: sound
    start -> work:
        xs = [1]
        m: map[str, int] = {"a": 1}
        k = 0
    fork work:
        branch a:
            xs = [2, 3]
            m = {"b": 2}
        branch b:
            k = 5
    join j
    step finish after j -> done:
        print(xs, m, k)
        return k

def main() -> int:
    r = run_workflow Tally(1)
    print(r)
    return 0
`

// Both backends write a value the same way, with map entries and entity
// fields in the order of their keys, and have the same pipeline stages.
func TestE2EPrintedValuesParity(t *testing.T) {
	runOnBothBackends(t, "printed_values", printedValuesSrc, "[1, 2, 3]\n[True, False]\n[a, b]\n{\"a\": 1, \"b\": 2}\nSome(1)\nNone\nOk(x)\nCircle(2)\nDot\nBox(n=1, tag=t)\n[Some(1), None]\n[[1], [2, 3]]\n[1, 2, 3] {\"a\": 1, \"b\": 2} Box(n=1, tag=t)\n[1, 2, 3]\nTrue\nFalse\nSome(2)\n[2, 3]\n[2, 4, 6]\n[1, 2]\n[3]\n6\n3\n[1, 1, 2, 2, 3, 3]\n3 2\n1 a True\n-5\n\n")
	runOnBothBackends(t, "printed_edges", printedEdgesSrc, "\nPair(1, x) Zed\n[] [1, 2, 3] []\n[1, 2, 3] [] [1, 2, 3]\nNone False True\n[] False True None\n{}\n{\"Z\": 3, \"a\\nb\": 2, \"b\\\"q\": 1}\n{\"10\": x, \"9\": y}\nOuter(a=[1], z=Inner(k=1))\nOuter(a=[1], z=Inner(k=1)) Pair(2, y)\nTrue [2, 3]\nh o\n")
}

const printedValuesSrc = `type Shape = Circle(r: int) | Dot

entity Box:
    n: int[0..9]
    tag: str

def main() -> int:
    xs = [1, 2, 3]
    print(xs)
    print([True, False])
    print(["a", "b"])
    m: map[str, int] = {"a": 1, "b": 2}
    print(m)
    print(Some(1))
    print(None)
    print(Ok("x"))
    print(Circle(2))
    print(Dot)
    b = Box(n=1, tag="t")
    print(b)
    print([Some(1), None])
    print([[1], [2, 3]])
    print(f"{xs} {m} {b}")
    print(str(xs))
    print(xs |> any((v) => v > 1))
    print(xs |> all((v) => v > 1))
    print(xs |> find((v) => v > 1))
    print(xs |> filter((v) => v > 1))
    print(xs |> map((v) => v * 2))
    print(xs |> take(2))
    print(xs |> drop(2))
    print(xs |> sum)
    print(xs |> fold(0, (a, v) => v))
    print(xs |> flat_map((v) => [v, v]))
    print(len(xs), len(m))
    print(1, "a", True)
    print(-5)
    print("")
    return 0
`

const printedEdgesSrc = `type P = Pair(a: int, b: str) | Zed

entity Inner:
    k: int[0..9]

entity Outer:
    z: Inner
    a: list[int]

def main() -> int:
    xs = [1, 2, 3]
    print()
    print(Pair(1, "x"), Zed)
    print(xs |> take(0), xs |> take(9), xs |> take(-1))
    print(xs |> drop(0), xs |> drop(9), xs |> drop(-1))
    print(xs |> find((v) => v > 5), xs |> any((v) => v > 5), xs |> all((v) => v > 0))
    es: list[int] = []
    print(es, es |> any((v) => v > 0), es |> all((v) => v > 0), es |> find((v) => v > 0))
    m: map[str, int] = {}
    print(m)
    m["b\"q"] = 1
    m["a\nb"] = 2
    m["Z"] = 3
    print(m)
    mi: map[int, str] = {10: "x", 9: "y"}
    print(mi)
    o = Outer(z=Inner(k=1), a=[1])
    print(o)
    p = Pair(2, "y")
    print(f"{o} {p}")
    g = (v) => v > 1
    print(xs |> any(g), xs |> filter(g))
    s = "hello"
    print(s[0], s[4])
    return 0
`

func TestE2EUntakenArmBindsNothing(t *testing.T) {
	runOnBothBackends(t, "untaken_arm", untakenArmSrc, "2 2 2\n7\n5\n300\n7 5 300\n")
}

const untakenArmSrc = `type P = Pair(a: int, b: int) | Zed

def later_field(p: P) -> int:
    x = 5
    match p:
        Pair(x, 0) -> return 1
        _ -> return 10 / x

def later_field_expr(p: P) -> int:
    x = 5
    y = match p:
        Pair(x, 0) -> 1
        _ -> 10 / x
    return y

def guard(n: int) -> int:
    x = 5
    match n:
        x if x > 100 -> return 1
        _ -> return 10 / x

def taken(p: P) -> int:
    x = 5
    match p:
        Pair(x, _) -> print(x)
        Zed -> print(2)
    return x

def guarded(n: int) -> int:
    x = 5
    match n:
        x if x > 100 -> print(x)
        _ -> print(x)
    return x

def main() -> int:
    print(f"{later_field(Pair(0, 1))} {later_field_expr(Pair(0, 1))} {guard(0)}")
    print(f"{taken(Pair(7, 1))} {guarded(3)} {guarded(300)}")
    return 0
`

// Reading from a connection the peer has closed is an error on both backends.
func TestE2ERecvAtEOFParity(t *testing.T) {
	runOnBothBackends(t, "recv_eof", recvEOFSrc, "bye / error: EOF\n")
}

const recvEOFSrc = `import std.socket as sock

def read_all(conn: sock.TcpStream) -> str:
    first = match conn.recv_text(16):
        Ok(text) -> text
        Err(e) -> "error: " + e
    second = match conn.recv_text(16):
        Ok(text) -> "data: " + text
        Err(e) -> "error: " + e
    return first + " / " + second

def main() -> int:
    match sock.listen_tcp("127.0.0.1", 0):
        Ok(ln) ->
            match sock.connect_tcp("127.0.0.1", ln.port()):
                Ok(client) ->
                    match ln.accept(timeout_ms=3000):
                        Ok(server) ->
                            sent = server.send_text("bye")
                            server.close()
                            print(read_all(client))
                        Err(e) -> print(f"accept failed: {e}")
                    client.close()
                Err(e) -> print(f"connect failed: {e}")
            ln.close()
            return 0
        Err(e) -> print(f"listen failed: {e}")
    return 1
`

const movedThenTrySrc = `import std.socket as sock
import std.concurrent as conc
import std.time as time

def late_reply(own conn: sock.TcpStream) -> bool:
    time.sleep_ms(300)
    sent = conn.send_text("late")
    conn.close()
    match sent:
        Ok(n) -> return True
        Err(e) -> return False
    return False

def fail() -> Result[int, str]:
    return Err("boom")

def dispatch(ln: sock.TcpListener, pool: conc.ThreadPool) -> Result[int, str]:
    conn = ln.accept(timeout_ms=3000)?
    fut = pool.submit(() => late_reply(own conn))
    n = fail()?
    _ = fut.await()
    return Ok(n)

def read_reply(conn: sock.TcpStream) -> str:
    match conn.recv_text(16):
        Ok(text) -> return text
        Err(e) -> return "error: " + e
    return ""

def main() -> int:
    match sock.listen_tcp("127.0.0.1", 0):
        Ok(ln) ->
            pool = conc.ThreadPool(1, 2)
            match sock.connect_tcp("127.0.0.1", ln.port()):
                Ok(client) ->
                    match dispatch(ln, pool):
                        Ok(n) -> print("dispatch ok")
                        Err(e) -> print(f"dispatch failed: {e}")
                    reply = read_reply(client)
                    client.close()
                    print(f"reply={reply}")
                Err(e) -> print(f"connect failed: {e}")
            pool.shutdown()
            ln.close()
            return 0
        Err(e) -> print(f"listen failed: {e}")
    return 1
`

// A pool that is made by one function, lent to another and given to a third
// to shut down runs the same on both backends; so do tasks left to the
// shutdown of their pool and a pool made and shut down in each pass of a loop.
func TestE2EThreadPoolOwnershipParity(t *testing.T) {
	const src = `import std.concurrent as conc

def make() -> conc.ThreadPool:
    return conc.ThreadPool(1, 4)

def run(pool: conc.ThreadPool) -> int:
    fut = pool.submit(() => 41)
    print(fut.await())
    return 1

def stop(own pool: conc.ThreadPool) -> int:
    pool.shutdown()
    return 0

def main() -> int:
    pool = make()
    print(run(pool))
    for i in 0..3:
        _ = pool.submit(() => print(i))
    print(stop(own pool))
    c = 0
    while c < 2:
        inner = conc.ThreadPool(1, 1)
        fut = inner.submit(() => c + 10)
        match c:
            0 -> print(f"first {fut.await()}")
            _ -> print(f"then {fut.await()}")
        inner.shutdown()
        c += 1
    return 0
`
	runOnBothBackends(t, "thread_pool_ownership", src, "41\n1\n0\n1\n2\n0\nfirst 10\nthen 11\n")
}

// Standard calls that are given what they take run the same on both
// backends: a channel and a mutex give back what they were given.
func TestE2EStandardCallsParity(t *testing.T) {
	const src = `import std.concurrent as conc
import std.crypto as crypto
import std.bytes as bytes
import std.time as time
import std.json as json
import std.requests as req

def main() -> int:
    ch = conc.Channel[int[1..9]](cap=2)
    small: int[1..9] = 4
    ok = ch.send(5)
    ok2 = ch.send(small)
    match ch.recv():
        Some(v) -> print(10 / v)
        None -> print(0)
    m = conc.Mutex(5)
    m.set(2)
    k = m.get()
    if k != 0:
        print(10 / k)
    sem = conc.Semaphore(1)
    sem.acquire()
    sem.release()
    bv = bytes.from_str("AB")
    print(bv.len(), bv.read_u8(1))
    print(crypto.constant_time_eq("a", "a"), json.encode([1, 2]))
    time.sleep_ms(ms=1)
    ok3 = 7 |> ch.send()
    match ch.recv():
        Some(v) -> print(v, 1 |> bv.read_u8())
        None -> print(0)
    pool = conc.ThreadPool(workers=1, queue_cap=2)
    f = pool.submit(() => 1)
    g = pool.submit(() => 2)
    print(req.gather([f, g]))
    pool.shutdown()
    return 0
`
	runOnBothBackends(t, "standard_calls", src, "2\n5\n2 66\nTrue [1,2]\n4 66\n[1, 2]\n")
}

// rawHTTPServer answers each request with the bytes its path names, so a
// test decides the framing of the answer. keepOpen paths are answered and
// the connection is then held open for a second.
func rawHTTPServer(t *testing.T, answers map[string]string, keepOpen map[string]bool) string {
	t.Helper()
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { ln.Close() })
	serve := func(c net.Conn) {
		defer c.Close()
		_ = c.SetDeadline(time.Now().Add(5 * time.Second))
		r := bufio.NewReader(c)
		line, err := r.ReadString('\n')
		parts := strings.Split(line, " ")
		if err != nil || len(parts) < 2 {
			return
		}
		path, length := parts[1], 0
		for {
			h, err := r.ReadString('\n')
			if err != nil {
				return
			}
			if h == "\r\n" {
				break
			}
			if k, v, ok := strings.Cut(h, ":"); ok && strings.EqualFold(k, "Content-Length") {
				length, _ = strconv.Atoi(strings.TrimSpace(v))
			}
		}
		body := make([]byte, length)
		got, _ := io.ReadFull(r, body)
		switch path {
		case "/echo-len":
			// What arrived: the length announced, the bytes read, and
			// whether they are the x's that were posted.
			msg := fmt.Sprintf("%d %d %t", length, got, strings.Trim(string(body[:got]), "x") == "")
			fmt.Fprintf(c, "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: %d\r\n\r\n%s", len(msg), msg)
		case "/dribble":
			_, _ = c.Write([]byte("HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 100\r\n\r\n"))
			for i := 0; i < 30; i++ {
				if _, err := c.Write([]byte("a")); err != nil {
					return
				}
				time.Sleep(100 * time.Millisecond)
			}
		default:
			_, _ = c.Write([]byte(answers[path]))
			if keepOpen[path] {
				time.Sleep(time.Second)
			}
		}
	}
	go func() {
		for {
			c, err := ln.Accept()
			if err != nil {
				return
			}
			go serve(c)
		}
	}()
	return strconv.Itoa(ln.Addr().(*net.TCPAddr).Port)
}

// The native HTTP client reads an answer as the VM's does: a chunked body
// is decoded, a body is as long as its Content-Length says or the request
// fails, 204 has no body, and the time limit is for the whole request. It
// read the chunk framing as the body, took a body cut short for the whole
// of it, and gave each read the full time: a server sending a byte now and
// then was waited on for as long as it went on.
func TestE2ENativeHTTPClientFraming(t *testing.T) {
	const head = "HTTP/1.1 200 OK\r\nConnection: close\r\n"
	port := rawHTTPServer(t, map[string]string{
		"/chunked":       head + "Transfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n7\r\n, world\r\n0\r\n\r\n",
		"/chunked-ext":   head + "Content-Length: 3\r\ntransfer-encoding: Chunked\r\n\r\n5;x=1\r\nhello\r\nA\r\n0123456789\r\n0\r\nTrailer: 1\r\n\r\n",
		"/chunked-short": head + "Transfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n7\r\n, wo",
		// A length may be padded to 16 digits; one more is too large.
		"/chunked-padded": head + "Transfer-Encoding: chunked\r\n\r\n0000000000000005\r\nhello\r\n0\r\n\r\n",
		"/chunked-17":     head + "Transfer-Encoding: chunked\r\n\r\n00000000000000005\r\nhello\r\n0\r\n\r\n",
		// Many small chunks are read in the time a body of that length takes.
		"/chunked-many": head + "Transfer-Encoding: chunked\r\n\r\n" + strings.Repeat("1\r\nx\r\n", 1000000) + "0\r\n\r\n",
		"/chunked-bad":  head + "Transfer-Encoding: chunked\r\n\r\nzz\r\nhello\r\n0\r\n\r\n",
		"/short":        head + "Content-Length: 100\r\n\r\nonly this",
		"/long":         head + "Content-Length: 4\r\n\r\nfour and more",
		"/until-close":  head + "\r\nuntil close",
		"/204":          "HTTP/1.1 204 No Content\r\nConnection: close\r\n\r\n",
	}, map[string]bool{"/chunked": true, "/204": true})
	src := strings.ReplaceAll(`import std.requests as req
import std.time as time

def show(tag: str, r: Result[req.HttpResponse, str]) -> int:
    match r:
        Ok(resp) -> print(tag, resp.status, resp.ok, len(resp.body), resp.body)
        Err(e) -> print(tag, "ERR", e)
    return 0

def main() -> int:
    a = show("chunked", req.get("http://127.0.0.1:PORT/chunked", 3000))
    b = show("chunked-ext", req.get("http://127.0.0.1:PORT/chunked-ext", 3000))
    c = show("chunked-short", req.get("http://127.0.0.1:PORT/chunked-short", 3000))
    d = show("chunked-bad", req.get("http://127.0.0.1:PORT/chunked-bad", 3000))
    p = show("chunked-padded", req.get("http://127.0.0.1:PORT/chunked-padded", 3000))
    q = show("chunked-17", req.get("http://127.0.0.1:PORT/chunked-17", 3000))
    match req.get("http://127.0.0.1:PORT/chunked-many", 3000):
        Ok(resp) -> print("chunked-many", resp.status, len(resp.body))
        Err(e) -> print("chunked-many ERR", e)
    e = show("short", req.get("http://127.0.0.1:PORT/short", 3000))
    f = show("long", req.get("http://127.0.0.1:PORT/long", 3000))
    g = show("until-close", req.get("http://127.0.0.1:PORT/until-close", 3000))
    h = show("204", req.get("http://127.0.0.1:PORT/204", 3000))
    t0 = time.now_ms()
    i = show("dribble", req.get("http://127.0.0.1:PORT/dribble", 300))
    if time.now_ms() - t0 < 1500:
        print("in time")
    else:
        print("late")
    return 0
`, "PORT", port)
	runOnBothBackends(t, "http_framing", src, `chunked 200 True 12 hello, world
chunked-ext 200 True 15 hello0123456789
chunked-short ERR unexpected EOF
chunked-bad ERR invalid byte in chunk length
chunked-padded 200 True 5 hello
chunked-17 ERR http chunk length too large
chunked-many 200 1000000
short ERR unexpected EOF
long 200 True 4 four
until-close 200 True 11 until close
204 204 True 0 
dribble ERR context deadline exceeded (Client.Timeout or context cancellation while reading body)
in time
`)
}

// A request is sent whole, whatever its length. The native client built it
// in 4096 bytes and sent as many bytes as it should have had: a body over
// that was cut, and what followed it on the stack went to the server.
func TestE2ENativeHTTPClientSendsALongBody(t *testing.T) {
	port := rawHTTPServer(t, nil, nil)
	src := strings.ReplaceAll(`import std.requests as req

def grow(n: int[0..20]) -> str:
    s = "x"
    for i in 0..n:
        s = s + s
    return s

def main() -> int:
    for n in [4, 13, 17]:
        body = grow(n)
        match req.post("http://127.0.0.1:PORT/echo-len", body, 3000):
            Ok(resp) -> print(len(body), resp.status, resp.body)
            Err(e) -> print(len(body), "ERR", e)
    return 0
`, "PORT", port)
	runOnBothBackends(t, "http_long_body", src, "16 200 16 16 true\n8192 200 8192 8192 true\n131072 200 131072 131072 true\n")
}

// A send to a peer that has gone is an Err on both backends. The native
// program was ended by SIGPIPE: one client that left took a server down.
func TestE2ESendToAPeerThatLeft(t *testing.T) {
	runOnBothBackends(t, "send_after_close", `import std.socket as sock
import std.concurrent as conc
import std.time as time

def knock(port: int[1..65535]) -> int:
    match sock.connect_tcp("127.0.0.1", port):
        Ok(c) -> c.close()
        Err(e) -> print("no connect")
    return 0

def main() -> int:
    match sock.listen_tcp("127.0.0.1", 0):
        Ok(ln) ->
            port = ln.port()
            pool = conc.ThreadPool(1, 2)
            _ = pool.submit(() => knock(port))
            match ln.accept(timeout_ms=3000):
                Ok(conn) ->
                    time.sleep_ms(300)
                    match conn.send_text("one"):
                        Ok(n) -> print("first sent")
                        Err(e) -> print("first failed")
                    time.sleep_ms(300)
                    match conn.send_text("two"):
                        Ok(n) -> print("second sent")
                        Err(e) -> print("second failed")
                    conn.close()
                Err(e) -> print("no client")
            pool.shutdown()
            ln.close()
        Err(e) -> print("no listener")
    print("done")
    return 0
`, "first sent\nsecond failed\ndone\n")
}

// Standard output is the exception, as it is in Go: a program whose output
// nobody reads any more is ended by SIGPIPE on both backends.
func TestE2EPrintToAClosedPipe(t *testing.T) {
	printToAClosedPipe(t, false)
	printToAClosedPipe(t, true)
}

func printToAClosedPipe(t *testing.T, long bool) {
	t.Helper()
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	path := filepath.Join(tmp, "prints.anm")
	// Many short lines, then one longer than the buffer of standard output.
	src := "def main() -> int:\n    for i in 0..200000:\n        print(\"line\")\n    return 0\n"
	if long {
		src = "def grow(n: int[0..20]) -> str:\n    s = \"x\"\n    for i in 0..n:\n        s = s + s\n    return s\n\n" +
			"def main() -> int:\n    print(grow(17))\n    return 0\n"
	}
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	nativeBin := filepath.Join(tmp, "prints")
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, path).CombinedOutput(); err != nil {
		t.Fatalf("anima build failed: %v\n%s", err, out)
	}
	for name, cmd := range map[string]*exec.Cmd{"VM": exec.Command(animaBin, "run", path), "native": exec.Command(nativeBin)} {
		r, w, err := os.Pipe()
		if err != nil {
			t.Fatal(err)
		}
		r.Close()
		cmd.Stdout = w
		err = cmd.Run()
		w.Close()
		ee, ok := err.(*exec.ExitError)
		if !ok || !strings.Contains(ee.String(), "broken pipe") {
			t.Errorf("%s (one long line: %t): want the program ended by SIGPIPE, got %v", name, long, err)
		}
	}
}

// Branches of a fork that only assign variables of their own give the same
// on both backends: what each assigned is there after the join, a variable
// first bound in a branch included, and what they only read is unchanged.
func TestE2EForkBranchesAssignTheirOwnParity(t *testing.T) {
	runOnBothBackends(t, "fork_own_writes", forkOwnWritesSrc, "5 [5, 6] 4 [7, 5] 14 8\n0\n")
}

const forkOwnWritesSrc = `entity Acc:
    bal: int

def more(a: Acc, by: int[0..100]) -> int:
    if a.bal < 1000 and a.bal > 0 - 1000:
        return a.bal + by
    return 0

workflow W(n: int[0..100]) -> int:
    verify: sound

    start -> split:
        acc = Acc(bal=5)
        xs = [5, 6]
        a = 0
        late = 1

    fork split:
        branch left:
            a = n + 1
            late = more(acc, n)
        branch right:
            fresh = [n + 4, xs[0]]
        branch third:
            seen = n * 2 + len("abcdefgh")
    join both

    step fin after both -> done:
        print(acc.bal, xs, a, fresh, seen, late)
        return 0

def main() -> int:
    print(run_workflow W(3))
    return 0
`

// A merge node is where the branches of a choice come together. The VM
// stopped there and gave (), the native backend did not build.
func TestE2EWorkflowMergeParity(t *testing.T) {
	runOnBothBackends(t, "workflow_merge", workflowMergeSrc, "no\nyes\n3 16\nno\nyes\nend\n")
}

// `merge m after a, b` wires a and b into m when they have no target of
// their own, and works after joins and other merges too.
func TestE2EWorkflowMergeAfterWiresParity(t *testing.T) {
	src := `workflow W(k: int[0..9]) -> int:
    verify: sound, 1_safe

    start -> pick:
        r = 0

    choice after pick:
        when k < 3 -> low
        when k >= 3 and k < 6 -> mid
        else -> split

    step low:
        r = 10
    step mid:
        r = 20
    merge low_mid after low, mid

    fork split:
        branch a:
            x = 30
        branch b:
            y = 1
    join joined

    step from_join after joined:
        r = x + y

    merge all after low_mid, from_join -> fin

    step fin -> done:
        return r

def main() -> int:
    print(run_workflow W(1), run_workflow W(4), run_workflow W(8))
    return 0
`
	runOnBothBackends(t, "workflow_merge_after_wires", src, "10 20 31\n")
}

const workflowMergeSrc = `workflow W(n: int) -> int:
    verify: sound

    start -> a:
        ok = n > 0
        d = 1

    choice after a:
        when ok -> yes
        when not ok -> no

    step no -> m:
        d = 2
        print("no")
    step yes -> m:
        d = 5
        print("yes")

    merge m after yes, no

    step fin after m:
        d = d + 1
    choice after fin:
        when d > 3 -> big
        else -> small

    step big -> done:
        return 100 / d
    step small -> done:
        return 10 / d

workflow V(n: int):
    verify: sound

    start -> a:
        ok = n > 0

    choice after a:
        when ok -> yes
        when not ok -> no

    step no -> m:
        print("no")
    step yes -> m:
        print("yes")

    merge m after yes, no -> done

def main() -> int:
    print(run_workflow W(0), run_workflow W(5))
    run_workflow V(0)
    run_workflow V(5)
    print("end")
    return 0
`

// A workflow goes the same way on both backends. On the VM the guards of
// every choice with a name were compiled under one name, so the last such
// choice decided for all of them, and a `return` with no value in a step
// ended the step and not the workflow. A choice after a join was refused as
// never taken.
func TestE2EWorkflowChoicesAndReturnsParity(t *testing.T) {
	runOnBothBackends(t, "workflow_choices_returns", workflowChoicesReturnsSrc,
		"low\nmid\nhigh\nstart\nstart\na\na\na\nd\nx\ny\nz\n"+
			"left\nmany\nleft\nfew\np\nmany\nq\nfew\n")
}

const workflowChoicesReturnsSrc = `workflow W(k: int[0..9]):
    verify: sound
    start -> c1
    choice c1:
        when k < 5 -> low
        else -> c2
    choice c2:
        when k < 8 -> mid
        else -> high
    step low -> done:
        print("low")
    step mid -> done:
        print("mid")
    step high -> done:
        print("high")

workflow V(b: bool):
    verify: sound
    start -> a:
        print("start")
        if b:
            return
    step a -> c:
        print("a")
        if not b:
            return
    step c -> done:
        print("c")

workflow U(b: bool):
    verify: sound
    start -> a
    step a:
        print("a")
        if b:
            return
    choice after a:
        when b -> c
        else -> d
    step c -> done:
        print("c")
    step d -> done:
        print("d")

workflow T():
    verify: sound
    start -> x
    step x:
        print("x")
    step y after x:
        print("y")
    step z after y -> done:
        print("z")

def left() -> int:
    print("left")
    return 1

workflow S(k: int[0..9]):
    verify: sound
    start -> split
    fork split:
        branch only:
            call left()
    join both
    choice after both:
        when k > 4 -> many
        else -> few
    step many -> done:
        print("many")
    step few -> done:
        print("few")

workflow R(k: int[0..9]):
    verify: sound
    start -> one
    choice one:
        when k > 4 -> p
        else -> q
    step p -> both:
        print("p")
    step q -> both:
        print("q")
    merge both after p, q
    choice after both:
        when k > 4 -> many
        else -> few
    step many -> done:
        print("many")
    step few -> done:
        print("few")

def main() -> int:
    run_workflow W(1)
    run_workflow W(6)
    run_workflow W(9)
    run_workflow V(True)
    run_workflow V(False)
    run_workflow U(True)
    run_workflow U(False)
    run_workflow T()
    run_workflow S(7)
    run_workflow S(2)
    run_workflow R(7)
    run_workflow R(2)
    return 0
`

// Two paths of a workflow that each use a pool and shut it down: the
// ownership checker read the steps down the page and refused the second
// as a use after the first's shutdown.
func TestE2EWorkflowPathsEachShutDownParity(t *testing.T) {
	runOnBothBackends(t, "workflow_pool_paths", workflowPoolPathsSrc, "2 1\n")
}

const workflowPoolPathsSrc = `import std.concurrent as conc

def work(x: int[0..100]) -> int:
    return x + 1

workflow W(n: int) -> int:
    verify: sound

    start -> a:
        ok = n > 0
        pool = conc.ThreadPool(1, 2)

    choice after a:
        when ok -> yes
        when not ok -> no

    step yes -> done:
        pool.shutdown()
        return 1
    step no -> done:
        f = pool.submit(() => work(1))
        r = f.await()
        pool.shutdown()
        return r

def main() -> int:
    print(run_workflow W(0), run_workflow W(5))
    return 0
`

// The step that shuts the pool down is written first and runs last, after
// the paths that use the pool have come together.
func TestE2EWorkflowShutsDownAfterMergeParity(t *testing.T) {
	runOnBothBackends(t, "workflow_pool_merge", workflowPoolMergeSrc, "7 3\n")
}

const workflowPoolMergeSrc = `import std.concurrent as conc

def work(x: int[0..100]) -> int:
    return x + 1

workflow V(n: int) -> int:
    verify: sound

    start -> a:
        ok = n > 0
        r = 0
        pool = conc.ThreadPool(1, 2)

    choice after a:
        when ok -> yes
        when not ok -> no

    step close -> done:
        pool.shutdown()
        return r
    step yes -> m:
        f = pool.submit(() => work(6))
        r = f.await()
    step no -> m:
        r = 3

    merge m after yes, no -> close

def main() -> int:
    print(run_workflow V(5), run_workflow V(0))
    return 0
`

// run_workflow runs the workflow it names. The VM compiled functions before
// a workflow had its index, so every run_workflow in a function, or in a
// workflow declared above the one it names, ran the first workflow declared.
func TestE2ERunWorkflowRunsTheOneNamedParity(t *testing.T) {
	runOnBothBackends(t, "run_workflow_named", runWorkflowNamedSrc, "103 20 3 20 3 6\n")
}

const runWorkflowNamedSrc = `workflow A(n: int) -> int:
    verify: sound

    start -> s:
        x = run_workflow C(n)

    step s -> done:
        return x + 100

workflow B(n: int) -> int:
    verify: sound

    start -> s:
        d = 20

    step s -> done:
        return d

workflow C(n: int) -> int[3..3]:
    verify: sound

    start -> s:
        d = 3

    step s -> done:
        return d

def pick(k: int) -> int:
    if k > 0:
        return run_workflow B(k)
    return run_workflow C(k)

def main() -> int:
    c = run_workflow C(1)
    print(run_workflow A(1), run_workflow B(1), c, pick(1), pick(0), 12 / (c - 1))
    return 0
`

// An entity is made with a value for each field, by name or by position,
// and a relation is a field: one entity, one or none, or a list of them.
func TestEntityFieldsAndRelationsOnBothBackends(t *testing.T) {
	runOnBothBackends(t, "entity_relations", `import std.json as json

entity A:
    b: int[1..9]

entity O:
    amount: int
    rel buyer -> 1 A
    rel backup -> 0..1 A
    rel others -> * A

def main() -> int:
    a = A(b=2)
    c = A(5)
    o = O(amount=1, buyer=a, backup=None, others=[])
    p = O(3, c, Some(a), [a, c])
    print(o)
    print(p)
    print(10 / p.buyer.b)
    match p.backup:
        Some(x) -> print(10 / x.b)
        None -> print("none")
    for x in p.others:
        print(10 / x.b)
    o.buyer = c
    o.others = [c]
    print(o.buyer.b + len(o.others))
    s = json.encode(p)
    print(s)
    match json.decode[O](s):
        Ok(q) -> print(q)
        Err(e) -> print(e)
    match json.decode[O]("{\"amount\":1,\"others\":[]}"):
        Ok(q) -> print(q)
        Err(e) -> print(e)
    match json.decode[O]("{\"amount\":1,\"buyer\":{\"b\":0},\"others\":[]}"):
        Ok(q) -> print(q)
        Err(e) -> print(e)
    return 0
`, `O(amount=1, backup=None, buyer=A(b=2), others=[])
O(amount=3, backup=Some(A(b=2)), buyer=A(b=5), others=[A(b=2), A(b=5)])
2
5
5
2
6
{"amount":3,"backup":{"b":2},"buyer":{"b":5},"others":[{"b":2},{"b":5}]}
O(amount=3, backup=Some(A(b=2)), buyer=A(b=5), others=[A(b=2), A(b=5)])
schema error: missing field O.buyer
schema violation: O.buyer.b=0 below minimum 1
`)
}

// The operators on the bits of an int give on both backends what they give
// on a two's-complement int64: >> brings the sign in, ~x is -x - 1, and a
// << the kernel lets run loses no bit.
func TestE2EBitOperatorsOnBothBackends(t *testing.T) {
	runOnBothBackends(t, "bits", `import std.bytes as bytes

type Byte = int[0..255]

def be16(hi: Byte, lo: Byte) -> int[0..65535]:
    return hi << 8 | lo

def be32(a: Byte, b: Byte, c: Byte, d: Byte) -> int[0..4294967295]:
    return a << 24 | b << 16 | c << 8 | d

def byte_of(x: int, i: int[0..7]) -> Byte:
    return x >> (i * 8) & 0xFF

def ones(x: int) -> int[0..64]:
    n: int[0..64] = 0
    i: int[0..64] = 0
    while i < 64:
        invariant: n <= i
        decreases: 64 - i
        n = n + (x >> i & 1)
        i = i + 1
    return n

def shifts(x: int, n: int[0..63]) -> int:
    return x >> n

def scaled(x: int[-8..7], n: int[0..60]) -> int:
    return x << n

def main() -> int:
    print(be16(0x12, 0x34), be32(0xDE, 0xAD, 0xBE, 0xEF), byte_of(0x1122334455667788, 0), byte_of(0x1122334455667788, 7))
    print(byte_of(-1, 7), byte_of(-256, 0), byte_of(-9223372036854775807 - 1, 7))
    print(ones(0), ones(255), ones(-1), ones(9223372036854775807), ones(-9223372036854775807 - 1))
    print(shifts(-1, 63), shifts(-9223372036854775807 - 1, 63), shifts(-9223372036854775807 - 1, 62), shifts(9223372036854775807, 62), shifts(-5, 1), shifts(5, 1), shifts(-1, 0))
    print(scaled(7, 60), scaled(-8, 60), scaled(1, 60), scaled(-1, 0), scaled(0, 60), -1 << 63, 1 << 62)
    print(~0, ~-1, ~9223372036854775807, ~(-9223372036854775807 - 1), -~7, ~~7)
    print(6 & 3, 6 | 3, 6 ^ 3, -6 & 3, -6 | 3, -6 ^ 3, -6 & -3, -6 | -3, -6 ^ -3)
    print(1 | 2 ^ 3 & 4 << 1 + 2, 1 < 2 << 1, 5 & 4 == 4, not 5 & 2 == 0)
    xs = [1, 2, 3, 250] |> map((q) => q << 4 & 0xFF) |> filter((q) => q & 0x10 != 0)
    print(xs, f"{0xF0 >> 4} {1 << 10}")
    bv = bytes.from_hex("2112a442")
    cookie = be32(bv.read_u8(0), bv.read_u8(1), bv.read_u8(2), bv.read_u8(3))
    print(cookie == bv.read_u32_be(0), cookie ^ 0x2112A442, bv.read_u16_be(0) ^ (cookie >> 16))
    return 0
`, `4660 3735928559 136 17
255 0 128
0 8 64 63 1
-1 -1 -2 1 -3 2 -1
8070450532247928832 -9223372036854775808 1152921504606846976 -1 0 -9223372036854775808 4611686018427387904
-1 0 -9223372036854775808 9223372036854775807 8 7
2 7 5 2 -5 -7 -8 -1 7
3 True True False
[16, 48] 15 1024
True 0 0
`)
}

func TestE2EMapDeleteAndKeysParity(t *testing.T) {
	runOnBothBackends(t, "map_delete_keys", `
def main() -> int:
    m: map[str, int] = {}
    d0 = m.delete("a")
    print(m.keys(), d0, len(m))
    m["c"] = 3
    m["a"] = 1
    m["b"] = 2
    snap = m.keys()
    print(snap, len(m))
    r1 = m.delete("b")
    r2 = m.delete("b")
    print(r1, r2, "b" in m, m.keys(), snap, len(m))
    m["b"] = 20
    print(m.keys(), m["b"])
    mi: map[int, int] = {10: 100, 20: 200}
    di1 = mi.delete(10)
    di2 = mi.delete(99)
    print(di1, di2, 10 in mi, 20 in mi, len(mi))
    return 0
`, `[] False 0
[a, b, c] 3
True False False [a, c] [a, b, c] 2
[a, b, c] 20
True False False True 1
`)
}

func TestE2EListAppendAndByteViewToStrParity(t *testing.T) {
	runOnBothBackends(t, "list_append_bv_tostr", `import std.bytes as bytes

def main() -> int:
    xs: list[int] = []
    ys = xs.append(10)
    zs = ys.append(20).append(30)
    ws = 40 |> zs.append()
    print(xs, len(xs))
    print(ys, len(ys))
    print(zs, len(zs))
    print(ws, len(ws))
    acc: list[str] = []
    i = 0
    while i < 3:
        decreases: 3 - i
        acc = acc.append(f"k{i}")
        i += 1
    print(acc, len(acc))
    bv = bytes.from_str("hello world")
    match bv.slice(0, 5).to_str():
        Ok(s) -> print("ok", s, len(s))
        Err(e) -> print("err", e)
    match bytes.from_str("").to_str():
        Ok(s) -> print("empty", len(s))
        Err(e) -> print("err", e)
    bad = bytes.from_str("ab").concat(bytes.u8(0)).concat(bytes.from_str("cd"))
    match bad.to_str():
        Ok(s) -> print("ok", s)
        Err(e) -> print("nul", e)
    return 0
`, `[] 0
[10] 1
[10, 20, 30] 3
[10, 20, 30, 40] 4
[k0, k1, k2] 3
ok hello 5
empty 0
nul text holds a NUL
`)
}

func TestE2ENativeDiscardInSiblingBranches(t *testing.T) {
	runOnBothBackends(t, "discard_sibling_branches", `def f(flag: bool) -> int:
    if flag:
        _ = 1
    else:
        _ = 2
    return 0

def main() -> int:
    print(f(True), f(False))
    return 0
`, "0 0\n")
}

func TestE2EMiniRedisServerProtocol(t *testing.T) {
	tmpDir := t.TempDir()
	animaBin := buildCLI(t, tmpDir)
	nativeBin := filepath.Join(tmpDir, "mini_redis_native")
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, "../examples/mini_redis.anm").CombinedOutput(); err != nil {
		t.Fatalf("native build failed: %v\n%s", err, out)
	}

	pickPort := func() int {
		ln, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("pickPort: %v", err)
		}
		p := ln.Addr().(*net.TCPAddr).Port
		ln.Close()
		return p
	}

	runAgainst := func(t *testing.T, name string, cmd *exec.Cmd, port int) {
		t.Helper()
		var out strings.Builder
		cmd.Stdout = &out
		cmd.Stderr = &out
		if err := cmd.Start(); err != nil {
			t.Fatalf("%s start: %v", name, err)
		}
		defer func() {
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
		}()

		addr := fmt.Sprintf("127.0.0.1:%d", port)
		var conn net.Conn
		var err error
		deadline := time.Now().Add(5 * time.Second)
		for time.Now().Before(deadline) {
			conn, err = net.DialTimeout("tcp", addr, 200*time.Millisecond)
			if err == nil {
				break
			}
			time.Sleep(25 * time.Millisecond)
		}
		if err != nil {
			t.Fatalf("%s dial %s failed: %v\nserver output:\n%s", name, addr, err, out.String())
		}
		defer conn.Close()
		_ = conn.SetDeadline(time.Now().Add(5 * time.Second))

		readExact := func(want string) {
			t.Helper()
			buf := make([]byte, len(want))
			if _, err := io.ReadFull(conn, buf); err != nil {
				t.Fatalf("%s read %q: %v", name, want, err)
			}
			if string(buf) != want {
				t.Fatalf("%s got %q, want %q", name, string(buf), want)
			}
		}

		// 1. Split-packet RESP2 command delivered in 3 fragments.
		frag := []string{"*2\r\n$4\r\n", "ECHO\r\n$5\r\n", "anima\r\n"}
		for _, f := range frag {
			if _, err := conn.Write([]byte(f)); err != nil {
				t.Fatalf("%s write fragment: %v", name, err)
			}
			time.Sleep(10 * time.Millisecond)
		}
		readExact("$5\r\nanima\r\n")

		// 2. Pipelined batch covering SET, strict arity (SET NX rejected without overwrite),
		// multi-key EXISTS/DEL, DECR, DBSIZE, KEYS, INCR error, FLUSHDB, __STOP__, unknown cmd.
		pipeline := "" +
			"*3\r\n$3\r\nSET\r\n$1\r\na\r\n$2\r\nhi\r\n" +
			"*4\r\n$3\r\nSET\r\n$1\r\na\r\n$3\r\nbad\r\n$2\r\nNX\r\n" +
			"*2\r\n$3\r\nGET\r\n$1\r\na\r\n" +
			"*2\r\n$4\r\nDECR\r\n$1\r\nc\r\n" +
			"*2\r\n$4\r\nDECR\r\n$1\r\nc\r\n" +
			"*4\r\n$6\r\nEXISTS\r\n$1\r\na\r\n$1\r\nc\r\n$7\r\nmissing\r\n" +
			"*1\r\n$6\r\nDBSIZE\r\n" +
			"*1\r\n$4\r\nKEYS\r\n" +
			"*2\r\n$4\r\nINCR\r\n$1\r\na\r\n" +
			"*4\r\n$3\r\nDEL\r\n$1\r\na\r\n$7\r\nmissing\r\n$1\r\nc\r\n" +
			"*1\r\n$6\r\nDBSIZE\r\n" +
			"*3\r\n$3\r\nSET\r\n$1\r\nz\r\n$1\r\n1\r\n" +
			"*2\r\n$7\r\nFLUSHDB\r\n$4\r\nsync\r\n" +
			"*1\r\n$6\r\nDBSIZE\r\n" +
			"*2\r\n$7\r\nFLUSHDB\r\n$5\r\nASYNC\r\n" +
			"*1\r\n$8\r\n__STOP__\r\n" +
			"*1\r\n$4\r\nPING\r\n" +
			"*1\r\n$4\r\nNOPE\r\n"
		if _, err := conn.Write([]byte(pipeline)); err != nil {
			t.Fatalf("%s write pipeline: %v", name, err)
		}
		want := "" +
			"+OK\r\n" +
			"-ERR wrong number of arguments for 'set'\r\n" +
			"$2\r\nhi\r\n" +
			":-1\r\n" +
			":-2\r\n" +
			":2\r\n" +
			":2\r\n" +
			"*2\r\n$1\r\na\r\n$1\r\nc\r\n" +
			"-ERR value is not an integer or out of range\r\n" +
			":2\r\n" +
			":0\r\n" +
			"+OK\r\n" +
			"+OK\r\n" +
			":0\r\n" +
			"-ERR wrong number of arguments for 'flushdb'\r\n" +
			"-ERR unknown command '__STOP__'\r\n" +
			"+PONG\r\n" +
			"-ERR unknown command 'NOPE'\r\n"
		readExact(want)

		// 3. redis-cli / redis-py compatibility: inline commands + escapes, blank line, binary ECHO with NUL,
		// INCRBY, DECRBY, MSET, MGET, CLIENT, HELLO, COMMAND, QUIT.
		compat := "\r\n" +
			"PING\r\n" +
			"MSET k1 10 k2 \"hello world\" esc \"a\\\"b\\nc\\x3a1\"\r\n" +
			"*2\r\n$4\r\nECHO\r\n$5\r\na\x00b\xffc\r\n" +
			"*3\r\n$6\r\nINCRBY\r\n$2\r\nk1\r\n$1\r\n5\r\n" +
			"*3\r\n$6\r\nDECRBY\r\n$2\r\nk1\r\n$1\r\n3\r\n" +
			"*5\r\n$4\r\nMGET\r\n$2\r\nk1\r\n$2\r\nk2\r\n$3\r\nesc\r\n$4\r\nmiss\r\n" +
			"*4\r\n$6\r\nCLIENT\r\n$7\r\nSETINFO\r\n$8\r\nLIB-NAME\r\n$8\r\nredis-py\r\n" +
			"*2\r\n$5\r\nHELLO\r\n$1\r\n2\r\n" +
			"*2\r\n$5\r\nHELLO\r\n$1\r\n3\r\n" +
			"*1\r\n$7\r\nCOMMAND\r\n" +
			"QUIT\r\n"
		if _, err := conn.Write([]byte(compat)); err != nil {
			t.Fatalf("%s write compat: %v", name, err)
		}
		wantCompat := "+PONG\r\n" +
			"+OK\r\n" +
			"$5\r\na\x00b\xffc\r\n" +
			":15\r\n" +
			":12\r\n" +
			"*4\r\n$2\r\n12\r\n$11\r\nhello world\r\n$7\r\na\"b\nc:1\r\n$-1\r\n" +
			"+OK\r\n" +
			"*6\r\n$6\r\nserver\r\n$11\r\nanima-redis\r\n$7\r\nversion\r\n$5\r\n1.0.0\r\n$5\r\nproto\r\n:2\r\n" +
			"-NOPROTO unsupported protocol version\r\n" +
			"*0\r\n" +
			"+OK\r\n"
		readExact(wantCompat)

		// 4. Cross-protocol HTTP POST/Host: must be rejected and close the connection before body executes.
		c2, err := net.DialTimeout("tcp", addr, 2*time.Second)
		if err != nil {
			t.Fatalf("%s dial c2: %v", name, err)
		}
		defer c2.Close()
		_ = c2.SetDeadline(time.Now().Add(3 * time.Second))
		_, _ = c2.Write([]byte("POST / HTTP/1.1\r\nHost: localhost\r\n\r\nSET pwned 1\r\n"))
		httpResp := make([]byte, 128)
		hn, _ := c2.Read(httpResp)
		if !strings.Contains(string(httpResp[:hn]), "cross-protocol") {
			t.Fatalf("%s expected cross-protocol error, got %q", name, string(httpResp[:hn]))
		}
		// Verify pwned was NOT set on a fresh connection.
		c3, err := net.DialTimeout("tcp", addr, 2*time.Second)
		if err != nil {
			t.Fatalf("%s dial c3: %v", name, err)
		}
		defer c3.Close()
		_ = c3.SetDeadline(time.Now().Add(3 * time.Second))
		_, _ = c3.Write([]byte("*2\r\n$3\r\nGET\r\n$5\r\npwned\r\n"))
		buf3 := make([]byte, 32)
		n3, _ := c3.Read(buf3)
		if string(buf3[:n3]) != "$-1\r\n" {
			t.Fatalf("%s pwned should not exist, got %q", name, string(buf3[:n3]))
		}
	}

	t.Run("vm", func(t *testing.T) {
		p := pickPort()
		runAgainst(t, "vm", exec.Command(animaBin, "run", "../examples/mini_redis.anm", "--", "server", "127.0.0.1", fmt.Sprintf("%d", p)), p)
	})
	t.Run("native", func(t *testing.T) {
		p := pickPort()
		runAgainst(t, "native", exec.Command(nativeBin, "server", "127.0.0.1", fmt.Sprintf("%d", p)), p)
	})
}

func TestE2EMiniRedisRaftCluster(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	nativeBin := filepath.Join(tmp, "mini_redis_raft_native")
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, "../examples/mini_redis_raft.anm").CombinedOutput(); err != nil {
		t.Fatalf("native build failed: %v\n%s", err, string(out))
	}

	pickTCPPort := func() int {
		t.Helper()
		ln, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("pick tcp port: %v", err)
		}
		p := ln.Addr().(*net.TCPAddr).Port
		_ = ln.Close()
		return p
	}
	pickUDPPort := func() int {
		t.Helper()
		pc, err := net.ListenPacket("udp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("pick udp port: %v", err)
		}
		p := pc.LocalAddr().(*net.UDPAddr).Port
		_ = pc.Close()
		return p
	}

	respEncode := func(args ...string) string {
		var sb strings.Builder
		fmt.Fprintf(&sb, "*%d\r\n", len(args))
		for _, a := range args {
			fmt.Fprintf(&sb, "$%d\r\n%s\r\n", len(a), a)
		}
		return sb.String()
	}

	respCall := func(port int, args ...string) (string, error) {
		conn, err := net.DialTimeout("tcp", fmt.Sprintf("127.0.0.1:%d", port), 300*time.Millisecond)
		if err != nil {
			return "", err
		}
		defer conn.Close()
		_ = conn.SetDeadline(time.Now().Add(4 * time.Second))
		if _, err := conn.Write([]byte(respEncode(args...))); err != nil {
			return "", err
		}
		buf := make([]byte, 4096)
		n, err := conn.Read(buf)
		if err != nil {
			return "", err
		}
		return string(buf[:n]), nil
	}

	runCluster := func(t *testing.T, backend string, makeCmd func(id, tp, rp0, rp1, rp2 int) *exec.Cmd) {
		t.Helper()
		tp := [3]int{pickTCPPort(), pickTCPPort(), pickTCPPort()}
		rp := [3]int{pickUDPPort(), pickUDPPort(), pickUDPPort()}

		var procs [3]*exec.Cmd
		var outs [3]bytes.Buffer
		startNode := func(id int) {
			cmd := makeCmd(id, tp[id], rp[0], rp[1], rp[2])
			cmd.Stdout = &outs[id]
			cmd.Stderr = &outs[id]
			if err := cmd.Start(); err != nil {
				t.Fatalf("%s start node %d: %v", backend, id, err)
			}
			procs[id] = cmd
		}
		stopAll := func() {
			for i := 0; i < 3; i++ {
				if procs[i] != nil && procs[i].Process != nil {
					_ = procs[i].Process.Kill()
					_ = procs[i].Wait()
					procs[i] = nil
				}
			}
		}
		defer stopAll()

		for i := 0; i < 3; i++ {
			startNode(i)
		}

		findLeader := func(skip int) (int, string) {
			deadline := time.Now().Add(8 * time.Second)
			for time.Now().Before(deadline) {
				for i := 0; i < 3; i++ {
					if i == skip {
						continue
					}
					r, err := respCall(tp[i], "ROLE")
					if err == nil && strings.HasPrefix(r, "+LEADER ") {
						return i, r
					}
				}
				time.Sleep(50 * time.Millisecond)
			}
			return -1, ""
		}

		waitGet := func(id int, key, want string) {
			t.Helper()
			deadline := time.Now().Add(5 * time.Second)
			var last string
			for time.Now().Before(deadline) {
				r, err := respCall(tp[id], "GET", key)
				if err == nil {
					last = r
					if r == want {
						return
					}
				}
				time.Sleep(50 * time.Millisecond)
			}
			t.Fatalf("%s node %d GET %s got %q, want %q", backend, id, key, last, want)
		}

		// 1. Initial leader election
		lead1, role1 := findLeader(-1)
		if lead1 < 0 {
			stopAll()
			t.Fatalf("%s initial leader election timed out\nn0:%s\nn1:%s\nn2:%s", backend, outs[0].String(), outs[1].String(), outs[2].String())
		}
		f1, f2 := (lead1+1)%3, (lead1+2)%3

		// 2. Follower rejects writes
		if r, err := respCall(tp[f1], "SET", "k1", "nope"); err != nil || !strings.HasPrefix(r, "-ERR not leader") {
			t.Fatalf("%s follower write got (%q, %v), want -ERR not leader", backend, r, err)
		}

		// 2b. Forged UDP peer message with wrong cluster token must be ignored
		if uconn, err := net.Dial("udp", fmt.Sprintf("127.0.0.1:%d", rp[lead1])); err == nil {
			forged := `{"kind":"RV","from_id":0,"term":999999,"last_log_index":999999,"last_log_term":999999,"vote_granted":false,"prev_log_index":0,"prev_log_term":0,"leader_commit":0,"entries":[],"success":false,"match_index":0,"token":"wrong-token","op":"","args":[]}`
			_, _ = uconn.Write([]byte(forged))
			_ = uconn.Close()
		}
		time.Sleep(100 * time.Millisecond)
		if r, err := respCall(tp[lead1], "ROLE"); err != nil || !strings.HasPrefix(r, "+LEADER ") || strings.Contains(r, "term=999999") {
			t.Fatalf("%s forged RV disrupted leader: %q (err=%v)", backend, r, err)
		}

		// 3. Leader commits writes and replicates to both followers
		for _, tc := range []struct {
			args []string
			want string
		}{
			{[]string{"SET", "k1", "v1"}, "+OK\r\n"},
			{[]string{"INCR", "c"}, ":1\r\n"},
			{[]string{"INCR", "c"}, ":2\r\n"},
			{[]string{"SET", "k2", "v2"}, "+OK\r\n"},
			{[]string{"DEL", "k2"}, ":1\r\n"},
		} {
			if r, err := respCall(tp[lead1], tc.args...); err != nil || r != tc.want {
				t.Fatalf("%s leader %v got (%q, %v), want %q", backend, tc.args, r, err, tc.want)
			}
		}
		waitGet(f1, "k1", "$2\r\nv1\r\n")
		waitGet(f2, "k1", "$2\r\nv1\r\n")
		waitGet(f1, "c", "$1\r\n2\r\n")
		waitGet(f2, "c", "$1\r\n2\r\n")
		waitGet(f1, "k2", "$-1\r\n")
		waitGet(f2, "k2", "$-1\r\n")

		// 3b. Oversized write (>32KB) must be rejected cleanly without stalling the cluster
		bigVal := strings.Repeat("x", 40000)
		if r, err := respCall(tp[lead1], "SET", "big", bigVal); err != nil || !strings.HasPrefix(r, "-ERR ") {
			t.Fatalf("%s oversized SET got (%q, %v), want -ERR", backend, r, err)
		}
		if r, err := respCall(tp[lead1], "SET", "after_big", "ok"); err != nil || r != "+OK\r\n" {
			t.Fatalf("%s SET after oversized write stalled: (%q, %v)", backend, r, err)
		}
		waitGet(f1, "after_big", "$2\r\nok\r\n")

		// 4. Crash the leader process (OS kill) and verify failover election
		_ = procs[lead1].Process.Kill()
		_ = procs[lead1].Wait()
		procs[lead1] = nil

		lead2, role2 := findLeader(lead1)
		if lead2 < 0 || lead2 == lead1 {
			t.Fatalf("%s failover election failed (lead1=%d role1=%q lead2=%d role2=%q)", backend, lead1, role1, lead2, role2)
		}
		survivor := 3 - lead1 - lead2

		// 5. Commit >16 new writes on the new leader so restarting node needs multi-batch catch-up
		if r, err := respCall(tp[lead2], "SET", "after", "yes"); err != nil || r != "+OK\r\n" {
			t.Fatalf("%s post-failover SET got (%q, %v)", backend, r, err)
		}
		for i := 0; i < 20; i++ {
			if r, err := respCall(tp[lead2], "SET", fmt.Sprintf("b%d", i), fmt.Sprintf("v%d", i)); err != nil || r != "+OK\r\n" {
				t.Fatalf("%s post-failover batch SET %d got (%q, %v)", backend, i, r, err)
			}
		}
		if r, err := respCall(tp[lead2], "INCR", "c"); err != nil || r != ":3\r\n" {
			t.Fatalf("%s post-failover INCR got (%q, %v)", backend, r, err)
		}
		waitGet(survivor, "after", "$3\r\nyes\r\n")
		waitGet(survivor, "b19", "$3\r\nv19\r\n")
		waitGet(survivor, "c", "$1\r\n3\r\n")

		// 6. Restart killed node with fresh empty state and verify multi-batch full log catch-up
		startNode(lead1)
		waitGet(lead1, "k1", "$2\r\nv1\r\n")
		waitGet(lead1, "after", "$3\r\nyes\r\n")
		waitGet(lead1, "b19", "$3\r\nv19\r\n")
		waitGet(lead1, "c", "$1\r\n3\r\n")
	}

	t.Run("vm", func(t *testing.T) {
		runCluster(t, "vm", func(id, tp, rp0, rp1, rp2 int) *exec.Cmd {
			return exec.Command(animaBin, "run", "../examples/mini_redis_raft.anm", "--",
				"node", fmt.Sprintf("%d", id), fmt.Sprintf("%d", tp),
				fmt.Sprintf("%d", rp0), fmt.Sprintf("%d", rp1), fmt.Sprintf("%d", rp2))
		})
	})
	t.Run("native", func(t *testing.T) {
		runCluster(t, "native", func(id, tp, rp0, rp1, rp2 int) *exec.Cmd {
			return exec.Command(nativeBin,
				"node", fmt.Sprintf("%d", id), fmt.Sprintf("%d", tp),
				fmt.Sprintf("%d", rp0), fmt.Sprintf("%d", rp1), fmt.Sprintf("%d", rp2))
		})
	})
}

func TestE2EDnsServer(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	nativeBin := filepath.Join(tmp, "dns_server_native")
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, "../examples/dns_server.anm").CombinedOutput(); err != nil {
		t.Fatalf("native build failed: %v\n%s", err, string(out))
	}

	pickUDPPort := func() int {
		t.Helper()
		pc, err := net.ListenPacket("udp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("pick udp port: %v", err)
		}
		p := pc.LocalAddr().(*net.UDPAddr).Port
		_ = pc.Close()
		return p
	}

	rawQuery := func(port int, pkt []byte) ([]byte, error) {
		conn, err := net.DialTimeout("udp", fmt.Sprintf("127.0.0.1:%d", port), 500*time.Millisecond)
		if err != nil {
			return nil, err
		}
		defer conn.Close()
		_ = conn.SetDeadline(time.Now().Add(2 * time.Second))
		if _, err := conn.Write(pkt); err != nil {
			return nil, err
		}
		buf := make([]byte, 2048)
		n, err := conn.Read(buf)
		if err != nil {
			return nil, err
		}
		return buf[:n], nil
	}

	makeHdr := func(id, flags, qd uint16) []byte {
		b := make([]byte, 12)
		binary.BigEndian.PutUint16(b[0:2], id)
		binary.BigEndian.PutUint16(b[2:4], flags)
		binary.BigEndian.PutUint16(b[4:6], qd)
		return b
	}

	runAgainst := func(t *testing.T, backend string, cmd *exec.Cmd, port int) {
		t.Helper()
		var out bytes.Buffer
		cmd.Stdout = &out
		cmd.Stderr = &out
		if err := cmd.Start(); err != nil {
			t.Fatalf("%s start dns_server: %v", backend, err)
		}
		defer func() {
			if cmd.Process != nil {
				_ = cmd.Process.Kill()
				_ = cmd.Wait()
			}
		}()

		// Wait for server to bind UDP port
		addr := fmt.Sprintf("127.0.0.1:%d", port)
		resolver := &net.Resolver{
			PreferGo: true,
			Dial: func(ctx context.Context, network, _ string) (net.Conn, error) {
				var d net.Dialer
				return d.DialContext(ctx, "udp", addr)
			},
		}

		var addrs []string
		deadline := time.Now().Add(5 * time.Second)
		for time.Now().Before(deadline) {
			ctx, cancel := context.WithTimeout(context.Background(), 300*time.Millisecond)
			got, err := resolver.LookupHost(ctx, "example.anima")
			cancel()
			if err == nil && len(got) > 0 {
				addrs = got
				break
			}
			time.Sleep(50 * time.Millisecond)
		}
		if len(addrs) == 0 {
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
			t.Fatalf("%s LookupHost(example.anima) timed out:\n%s", backend, out.String())
		}
		foundV4, foundV6 := false, false
		for _, a := range addrs {
			if a == "93.184.216.34" {
				foundV4 = true
			}
			if a == "2606:2800:220:1:248:1893:25c8:1946" {
				foundV6 = true
			}
		}
		if !foundV4 || !foundV6 {
			t.Fatalf("%s LookupHost(example.anima) = %v, want IPv4+IPv6", backend, addrs)
		}

		// Go stdlib LookupCNAME / LookupTXT / LookupNS
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		defer cancel()
		cname, err := resolver.LookupCNAME(ctx, "www.example.anima")
		if err != nil || cname != "example.anima." {
			t.Fatalf("%s LookupCNAME = (%q, %v), want example.anima.", backend, cname, err)
		}
		txts, err := resolver.LookupTXT(ctx, "example.anima")
		if err != nil || len(txts) != 1 || txts[0] != "v=anima1 verified=spark,lts,petri" {
			t.Fatalf("%s LookupTXT = (%v, %v)", backend, txts, err)
		}
		nss, err := resolver.LookupNS(ctx, "example.anima")
		if err != nil || len(nss) != 1 || nss[0].Host != "ns1.example.anima." {
			t.Fatalf("%s LookupNS = (%v, %v)", backend, nss, err)
		}

		// Malicious compression pointer attacks must return FORMERR (RCODE=1) without hanging
		attacks := []struct {
			name string
			pkt  []byte
		}{
			{"self_loop", append(makeHdr(0x4101, 0x0100, 1), 0xC0, 0x0C, 0, 1, 0, 1)},
			{"two_cycle", append(makeHdr(0x4102, 0x0100, 1), 0xC0, 0x0E, 0xC0, 0x0C, 0, 1, 0, 1)},
			{"ptr_into_hdr", append(makeHdr(0x4103, 0x0100, 1), 0xC0, 0x00, 0, 1, 0, 1)},
			{"trunc_label", append(makeHdr(0x4104, 0x0100, 1), 0x20, 'a', 'b')},
		}
		for _, tc := range attacks {
			resp, err := rawQuery(port, tc.pkt)
			if err != nil || len(resp) < 12 {
				t.Fatalf("%s attack %s failed: len=%d err=%v", backend, tc.name, len(resp), err)
			}
			rcode := binary.BigEndian.Uint16(resp[2:4]) & 0x0F
			if rcode != 1 {
				t.Fatalf("%s attack %s got rcode=%d, want 1 (FORMERR)", backend, tc.name, rcode)
			}
		}

		// NOTIMP for non-zero OPCODE must preserve OPCODE (1) and set AA=0, RCODE=4
		notimpPkt := append(makeHdr(0x4105, 0x0900, 1), 0, 0, 1, 0, 1)
		resp, err := rawQuery(port, notimpPkt)
		if err != nil || len(resp) < 12 {
			t.Fatalf("%s NOTIMP got (%x, %v)", backend, resp, err)
		}
		nf := binary.BigEndian.Uint16(resp[2:4])
		if (nf&0x0F) != 4 || ((nf>>11)&0x0F) != 1 || (nf&0x0400) != 0 {
			t.Fatalf("%s NOTIMP flags=0x%04x, want RCODE=4 OPCODE=1 AA=0", backend, nf)
		}

		// Out-of-zone query must return REFUSED (RCODE=5) with AA=0
		oozPkt := append(makeHdr(0x4106, 0x0100, 1), 5, 'o', 't', 'h', 'e', 'r', 3, 'o', 'r', 'g', 0, 0, 1, 0, 1)
		oozResp, err := rawQuery(port, oozPkt)
		if err != nil || len(oozResp) < 12 {
			t.Fatalf("%s out-of-zone got (%x, %v)", backend, oozResp, err)
		}
		of := binary.BigEndian.Uint16(oozResp[2:4])
		if (of&0x0F) != 5 || (of&0x0400) != 0 {
			t.Fatalf("%s out-of-zone flags=0x%04x, want RCODE=5 (REFUSED) AA=0", backend, of)
		}

		// SOA query for zone apex must return ANCOUNT=1; in-zone NXDOMAIN/NODATA must include SOA in authority (NSCOUNT=1)
		soaPkt := append(makeHdr(0x4107, 0x0100, 1), 7, 'e', 'x', 'a', 'm', 'p', 'l', 'e', 5, 'a', 'n', 'i', 'm', 'a', 0, 0, 6, 0, 1)
		soaResp, err := rawQuery(port, soaPkt)
		if err != nil || len(soaResp) < 12 || (binary.BigEndian.Uint16(soaResp[2:4])&0x0F) != 0 || binary.BigEndian.Uint16(soaResp[6:8]) != 1 {
			t.Fatalf("%s SOA query got (%x, %v), want NOERROR ANCOUNT=1", backend, soaResp, err)
		}
		nxPkt := append(makeHdr(0x4108, 0x0100, 1), 4, 'n', 'o', 'p', 'e', 7, 'e', 'x', 'a', 'm', 'p', 'l', 'e', 5, 'a', 'n', 'i', 'm', 'a', 0, 0, 1, 0, 1)
		nxResp, err := rawQuery(port, nxPkt)
		if err != nil || len(nxResp) < 12 || (binary.BigEndian.Uint16(nxResp[2:4])&0x0F) != 3 || binary.BigEndian.Uint16(nxResp[8:10]) != 1 {
			t.Fatalf("%s NXDOMAIN got (%x, %v), want RCODE=3 NSCOUNT=1", backend, nxResp, err)
		}

		// Single label containing literal dot ("example.anima") must NOT collide with two-label example.anima
		dotLabel := append([]byte{13}, []byte("example.anima")...)
		dotPkt := append(makeHdr(0x4109, 0x0100, 1), append(dotLabel, 0, 0, 1, 0, 1)...)
		dotResp, err := rawQuery(port, dotPkt)
		if err != nil || len(dotResp) < 12+len(dotLabel)+5 {
			t.Fatalf("%s literal-dot label got (%x, %v)", backend, dotResp, err)
		}
		if (binary.BigEndian.Uint16(dotResp[2:4]) & 0x0F) != 5 {
			t.Fatalf("%s literal-dot label got rcode=%d, want 5 (REFUSED)", backend, binary.BigEndian.Uint16(dotResp[2:4])&0x0F)
		}
		if !bytes.Equal(dotResp[12:12+len(dotLabel)], dotLabel) {
			t.Fatalf("%s literal-dot label echoed %x, want %x", backend, dotResp[12:12+len(dotLabel)], dotLabel)
		}

		// Server must remain responsive after attack packets
		if got, err := resolver.LookupHost(ctx, "db.example.anima"); err != nil || len(got) != 1 || got[0] != "198.51.100.10" {
			t.Fatalf("%s post-attack LookupHost(db.example.anima) = (%v, %v)", backend, got, err)
		}
	}

	t.Run("vm", func(t *testing.T) {
		p := pickUDPPort()
		runAgainst(t, "vm", exec.Command(animaBin, "run", "../examples/dns_server.anm", "--", "server", "127.0.0.1", fmt.Sprintf("%d", p)), p)
	})
	t.Run("native", func(t *testing.T) {
		p := pickUDPPort()
		runAgainst(t, "native", exec.Command(nativeBin, "server", "127.0.0.1", fmt.Sprintf("%d", p)), p)
	})
}

func TestE2ETftpServer(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	nativeBin := filepath.Join(tmp, "tftp_server_native")

	buildCmd := exec.Command(animaBin, "build", "-o", nativeBin, "../examples/tftp_server.anm")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("native build tftp_server failed: %v\n%s", err, string(out))
	}

	pickUDPPort := func() int {
		pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("listen udp: %v", err)
		}
		port := pc.LocalAddr().(*net.UDPAddr).Port
		pc.Close()
		return port
	}

	makeReq := func(op uint16, name, mode string) []byte {
		var buf bytes.Buffer
		_ = binary.Write(&buf, binary.BigEndian, op)
		buf.WriteString(name)
		buf.WriteByte(0)
		buf.WriteString(mode)
		buf.WriteByte(0)
		return buf.Bytes()
	}
	makeAck := func(blk uint16) []byte {
		b := make([]byte, 4)
		binary.BigEndian.PutUint16(b[0:2], 4)
		binary.BigEndian.PutUint16(b[2:4], blk)
		return b
	}
	makeData := func(blk uint16, payload []byte) []byte {
		b := make([]byte, 4+len(payload))
		binary.BigEndian.PutUint16(b[0:2], 3)
		binary.BigEndian.PutUint16(b[2:4], blk)
		copy(b[4:], payload)
		return b
	}
	pattern := func(n int) []byte {
		out := make([]byte, n)
		for i := 0; i < n; i++ {
			out[i] = byte(i & 0xFF)
		}
		return out
	}

	tftpRRQ := func(port int, name, mode string) ([]byte, uint16, int, error) {
		conn, err := net.ListenPacket("udp4", "127.0.0.1:0")
		if err != nil {
			return nil, 0, 0, err
		}
		defer conn.Close()
		srvAddr := &net.UDPAddr{IP: net.ParseIP("127.0.0.1"), Port: port}
		if _, err := conn.WriteTo(makeReq(1, name, mode), srvAddr); err != nil {
			return nil, 0, 0, err
		}
		var out bytes.Buffer
		expected := uint16(1)
		blocks := 0
		buf := make([]byte, 2048)
		for {
			_ = conn.SetReadDeadline(time.Now().Add(3 * time.Second))
			n, from, err := conn.ReadFrom(buf)
			if err != nil {
				return nil, 0, blocks, err
			}
			if n < 4 {
				return nil, 0, blocks, fmt.Errorf("short packet len=%d", n)
			}
			op := binary.BigEndian.Uint16(buf[0:2])
			if op == 5 {
				return nil, binary.BigEndian.Uint16(buf[2:4]), blocks, nil
			}
			if op != 3 {
				return nil, 0, blocks, fmt.Errorf("unexpected opcode %d", op)
			}
			blk := binary.BigEndian.Uint16(buf[2:4])
			if blk != expected {
				return nil, 0, blocks, fmt.Errorf("got block %d want %d", blk, expected)
			}
			payload := buf[4:n]
			out.Write(payload)
			blocks++
			if _, err := conn.WriteTo(makeAck(blk), from); err != nil {
				return nil, 0, blocks, err
			}
			if len(payload) < 512 {
				return out.Bytes(), 0, blocks, nil
			}
			expected++
		}
	}

	tftpWRQ := func(port int, name, mode string, data []byte, dupBlock1 bool) (uint16, error) {
		conn, err := net.ListenPacket("udp4", "127.0.0.1:0")
		if err != nil {
			return 0, err
		}
		defer conn.Close()
		srvAddr := &net.UDPAddr{IP: net.ParseIP("127.0.0.1"), Port: port}
		if _, err := conn.WriteTo(makeReq(2, name, mode), srvAddr); err != nil {
			return 0, err
		}
		buf := make([]byte, 2048)
		_ = conn.SetReadDeadline(time.Now().Add(3 * time.Second))
		n, tidAddr, err := conn.ReadFrom(buf)
		if err != nil {
			return 0, err
		}
		if n < 4 {
			return 0, fmt.Errorf("short ack0 len=%d", n)
		}
		op := binary.BigEndian.Uint16(buf[0:2])
		if op == 5 {
			return binary.BigEndian.Uint16(buf[2:4]), nil
		}
		if op != 4 || binary.BigEndian.Uint16(buf[2:4]) != 0 {
			return 0, fmt.Errorf("expected ACK(0), got op=%d blk=%d", op, binary.BigEndian.Uint16(buf[2:4]))
		}
		block := uint16(1)
		offset := 0
		for {
			end := offset + 512
			if end > len(data) {
				end = len(data)
			}
			chunk := data[offset:end]
			if _, err := conn.WriteTo(makeData(block, chunk), tidAddr); err != nil {
				return 0, err
			}
			_ = conn.SetReadDeadline(time.Now().Add(3 * time.Second))
			n, _, err := conn.ReadFrom(buf)
			if err != nil {
				return 0, err
			}
			if n < 4 {
				return 0, fmt.Errorf("short ack len=%d", n)
			}
			op := binary.BigEndian.Uint16(buf[0:2])
			if op == 5 {
				return binary.BigEndian.Uint16(buf[2:4]), nil
			}
			if op != 4 || binary.BigEndian.Uint16(buf[2:4]) != block {
				return 0, fmt.Errorf("expected ACK(%d), got op=%d blk=%d", block, op, binary.BigEndian.Uint16(buf[2:4]))
			}
			// Optionally resend duplicate DATA(1) and verify server re-ACKs ACK(1)
			if dupBlock1 && block == 1 {
				if _, err := conn.WriteTo(makeData(1, chunk), tidAddr); err != nil {
					return 0, err
				}
				_ = conn.SetReadDeadline(time.Now().Add(3 * time.Second))
				n2, _, err := conn.ReadFrom(buf)
				if err != nil {
					return 0, fmt.Errorf("duplicate DATA(1) re-ACK failed: %w", err)
				}
				if n2 < 4 || binary.BigEndian.Uint16(buf[0:2]) != 4 || binary.BigEndian.Uint16(buf[2:4]) != 1 {
					return 0, fmt.Errorf("duplicate DATA(1) expected ACK(1), got %x", buf[:n2])
				}
			}
			if len(chunk) < 512 {
				return 0, nil
			}
			offset = end
			block++
		}
	}

	runAgainst := func(t *testing.T, backend string, cmd *exec.Cmd, port int) {
		stdout, err := cmd.StdoutPipe()
		if err != nil {
			t.Fatalf("%s stdout pipe: %v", backend, err)
		}
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		if err := cmd.Start(); err != nil {
			t.Fatalf("%s start failed: %v", backend, err)
		}
		defer func() {
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
		}()

		ready := make(chan string, 1)
		go func() {
			sc := bufio.NewScanner(stdout)
			if sc.Scan() {
				ready <- sc.Text()
			}
		}()
		select {
		case line := <-ready:
			if !strings.Contains(line, "tftp_server listening") {
				_ = cmd.Process.Kill()
				_ = cmd.Wait()
				t.Fatalf("%s unexpected banner: %q (stderr=%s)", backend, line, stderr.String())
			}
		case <-time.After(30 * time.Second):
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
			t.Fatalf("%s server did not start in time (stderr=%s)", backend, stderr.String())
		}

		// 1. RRQ hello.txt (octet & netascii)
		got, errCode, blocks, err := tftpRRQ(port, "hello.txt", "octet")
		if err != nil || errCode != 0 || blocks != 1 || string(got) != "hello from anima tftp\nsecond line\n" {
			t.Fatalf("%s RRQ hello.txt octet = (%q, errCode=%d, blocks=%d, err=%v)", backend, string(got), errCode, blocks, err)
		}
		got, errCode, blocks, err = tftpRRQ(port, "hello.txt", "netascii")
		if err != nil || errCode != 0 || blocks != 1 || string(got) != "hello from anima tftp\r\nsecond line\r\n" {
			t.Fatalf("%s RRQ hello.txt netascii = (%q, errCode=%d, blocks=%d, err=%v)", backend, string(got), errCode, blocks, err)
		}

		// 2. RRQ empty.bin (0B -> 1 block), exact512.bin (512B -> 2 blocks with 0B terminator), multi.bin (1300B -> 3 blocks)
		got, errCode, blocks, err = tftpRRQ(port, "empty.bin", "octet")
		if err != nil || errCode != 0 || blocks != 1 || len(got) != 0 {
			t.Fatalf("%s RRQ empty.bin = (len=%d, errCode=%d, blocks=%d, err=%v)", backend, len(got), errCode, blocks, err)
		}
		got, errCode, blocks, err = tftpRRQ(port, "exact512.bin", "octet")
		if err != nil || errCode != 0 || blocks != 2 || !bytes.Equal(got, pattern(512)) {
			t.Fatalf("%s RRQ exact512.bin = (len=%d, errCode=%d, blocks=%d, err=%v)", backend, len(got), errCode, blocks, err)
		}
		got, errCode, blocks, err = tftpRRQ(port, "multi.bin", "octet")
		if err != nil || errCode != 0 || blocks != 3 || !bytes.Equal(got, pattern(1300)) {
			t.Fatalf("%s RRQ multi.bin = (len=%d, errCode=%d, blocks=%d, err=%v)", backend, len(got), errCode, blocks, err)
		}

		// 3. Sorcerer's Apprentice duplicate-ACK + unknown TID + timeout retransmit test
		func() {
			conn, err := net.ListenPacket("udp4", "127.0.0.1:0")
			if err != nil {
				t.Fatalf("%s dup-ack socket: %v", backend, err)
			}
			defer conn.Close()
			srvAddr := &net.UDPAddr{IP: net.ParseIP("127.0.0.1"), Port: port}
			_, _ = conn.WriteTo(makeReq(1, "multi.bin", "octet"), srvAddr)
			buf := make([]byte, 2048)
			_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
			n, tidAddr, err := conn.ReadFrom(buf)
			if err != nil || n != 516 || binary.BigEndian.Uint16(buf[2:4]) != 1 {
				t.Fatalf("%s dup-ack DATA(1): n=%d err=%v", backend, n, err)
			}
			_, _ = conn.WriteTo(makeAck(1), tidAddr)
			_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
			n, _, err = conn.ReadFrom(buf)
			if err != nil || n != 516 || binary.BigEndian.Uint16(buf[2:4]) != 2 {
				t.Fatalf("%s dup-ack DATA(2): n=%d err=%v", backend, n, err)
			}
			// Send 3 duplicate ACK(1) packets: server MUST NOT retransmit DATA(2)
			for i := 0; i < 3; i++ {
				_, _ = conn.WriteTo(makeAck(1), tidAddr)
			}
			_ = conn.SetReadDeadline(time.Now().Add(80 * time.Millisecond))
			if nExtra, _, err := conn.ReadFrom(buf); err == nil {
				t.Fatalf("%s Sorcerer's Apprentice violation: got unprompted packet (len=%d, op=%d, blk=%d) after dup ACK(1)",
					backend, nExtra, binary.BigEndian.Uint16(buf[0:2]), binary.BigEndian.Uint16(buf[2:4]))
			}
			// Intruder from wrong TID must get ERROR(5) without killing transfer
			bad, err := net.ListenPacket("udp4", "127.0.0.1:0")
			if err != nil {
				t.Fatalf("%s intruder socket: %v", backend, err)
			}
			defer bad.Close()
			_, _ = bad.WriteTo(makeAck(2), tidAddr)
			_ = bad.SetReadDeadline(time.Now().Add(2 * time.Second))
			nErr, _, err := bad.ReadFrom(buf)
			if err != nil || nErr < 5 || binary.BigEndian.Uint16(buf[0:2]) != 5 || binary.BigEndian.Uint16(buf[2:4]) != 5 {
				t.Fatalf("%s unknown TID expected ERROR(5), got (n=%d, err=%v)", backend, nErr, err)
			}
			// Wait for timeout retransmission of DATA(2)
			_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
			n, _, err = conn.ReadFrom(buf)
			if err != nil || n != 516 || binary.BigEndian.Uint16(buf[0:2]) != 3 || binary.BigEndian.Uint16(buf[2:4]) != 2 {
				t.Fatalf("%s expected timeout retransmit DATA(2), got (n=%d, err=%v)", backend, n, err)
			}
			// ACK(2) -> DATA(3) -> ACK(3)
			_, _ = conn.WriteTo(makeAck(2), tidAddr)
			_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
			n, _, err = conn.ReadFrom(buf)
			if err != nil || n != 4+276 || binary.BigEndian.Uint16(buf[2:4]) != 3 {
				t.Fatalf("%s expected DATA(3) len 280, got (n=%d, err=%v)", backend, n, err)
			}
			_, _ = conn.WriteTo(makeAck(3), tidAddr)
		}()

		// 4. WRQ exact 1024B (2 full blocks + 0B terminator) with duplicate DATA(1) + RRQ read-back
		up1024 := pattern(1024)
		if ec, err := tftpWRQ(port, "go_upload.bin", "octet", up1024, true); err != nil || ec != 0 {
			t.Fatalf("%s WRQ go_upload.bin = (errCode=%d, err=%v)", backend, ec, err)
		}
		got, errCode, blocks, err = tftpRRQ(port, "go_upload.bin", "octet")
		if err != nil || errCode != 0 || blocks != 3 || !bytes.Equal(got, up1024) {
			t.Fatalf("%s RRQ go_upload.bin = (len=%d, errCode=%d, blocks=%d, err=%v)", backend, len(got), errCode, blocks, err)
		}

		// 5. WRQ netascii (CRLF -> LF) + RRQ octet read-back
		if ec, err := tftpWRQ(port, "go_netascii.txt", "netascii", []byte("alpha\r\nbeta\r\n"), false); err != nil || ec != 0 {
			t.Fatalf("%s WRQ go_netascii.txt = (errCode=%d, err=%v)", backend, ec, err)
		}
		got, errCode, _, err = tftpRRQ(port, "go_netascii.txt", "octet")
		if err != nil || errCode != 0 || string(got) != "alpha\nbeta\n" {
			t.Fatalf("%s RRQ go_netascii.txt = (%q, errCode=%d, err=%v)", backend, string(got), errCode, err)
		}

		// 6. Error codes: 1 (not found), 2 (access violation), 4 (illegal mode), 6 (file exists)
		if _, ec, _, err := tftpRRQ(port, "missing.txt", "octet"); err != nil || ec != 1 {
			t.Fatalf("%s missing file want ERROR 1, got (%d, %v)", backend, ec, err)
		}
		if _, ec, _, err := tftpRRQ(port, "../etc/passwd", "octet"); err != nil || ec != 2 {
			t.Fatalf("%s traversal want ERROR 2, got (%d, %v)", backend, ec, err)
		}
		if _, ec, _, err := tftpRRQ(port, "/etc/passwd", "octet"); err != nil || ec != 2 {
			t.Fatalf("%s abs path want ERROR 2, got (%d, %v)", backend, ec, err)
		}
		if _, ec, _, err := tftpRRQ(port, "hello.txt", "mail"); err != nil || ec != 4 {
			t.Fatalf("%s mail mode want ERROR 4, got (%d, %v)", backend, ec, err)
		}
		if ec, err := tftpWRQ(port, "hello.txt", "octet", []byte("overwrite"), false); err != nil || ec != 6 {
			t.Fatalf("%s existing WRQ want ERROR 6, got (%d, %v)", backend, ec, err)
		}

		// 7. Concurrent RRQs from 4 goroutines
		var wg sync.WaitGroup
		errCh := make(chan error, 4)
		for i := 0; i < 4; i++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				b, ec, _, e := tftpRRQ(port, "multi.bin", "octet")
				if e != nil || ec != 0 || !bytes.Equal(b, pattern(1300)) {
					errCh <- fmt.Errorf("concurrent RRQ failed: len=%d ec=%d err=%v", len(b), ec, e)
				}
			}()
		}
		wg.Wait()
		close(errCh)
		for e := range errCh {
			t.Fatalf("%s %v", backend, e)
		}

		// 8. Lost final ACK dally test: client ignores first final ACK, waits 220ms (>200ms), retransmits final DATA, must get re-ACK
		func() {
			conn, err := net.ListenPacket("udp4", "127.0.0.1:0")
			if err != nil {
				t.Fatalf("%s dally socket: %v", backend, err)
			}
			defer conn.Close()
			srvAddr := &net.UDPAddr{IP: net.ParseIP("127.0.0.1"), Port: port}
			_, _ = conn.WriteTo(makeReq(2, "dally_test.bin", "octet"), srvAddr)
			buf := make([]byte, 2048)
			_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
			n, tidAddr, err := conn.ReadFrom(buf)
			if err != nil || n < 4 || binary.BigEndian.Uint16(buf[0:2]) != 4 || binary.BigEndian.Uint16(buf[2:4]) != 0 {
				t.Fatalf("%s dally expected ACK(0), got (n=%d, err=%v)", backend, n, err)
			}
			finalData := makeData(1, []byte("final-ack-dally"))
			_, _ = conn.WriteTo(finalData, tidAddr)
			// Read and discard first ACK(1) to simulate network drop
			_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
			n, _, err = conn.ReadFrom(buf)
			if err != nil || n < 4 || binary.BigEndian.Uint16(buf[0:2]) != 4 || binary.BigEndian.Uint16(buf[2:4]) != 1 {
				t.Fatalf("%s dally expected first ACK(1), got (n=%d, err=%v)", backend, n, err)
			}
			// Wait past client's 200ms retransmit timer, then retransmit final DATA(1)
			time.Sleep(220 * time.Millisecond)
			_, _ = conn.WriteTo(finalData, tidAddr)
			_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
			n, _, err = conn.ReadFrom(buf)
			if err != nil || n < 4 || binary.BigEndian.Uint16(buf[0:2]) != 4 || binary.BigEndian.Uint16(buf[2:4]) != 1 {
				t.Fatalf("%s dally expected retransmitted ACK(1) after 220ms, got (n=%d, err=%v)", backend, n, err)
			}
		}()

		// 9. Total store capacity quota: initial 4 + 3 uploaded = 7 files; fill remaining 25 slots, then 33rd must fail with ERROR 3
		for i := 0; i < 25; i++ {
			if ec, err := tftpWRQ(port, fmt.Sprintf("quota_%02d.bin", i), "octet", []byte("ok"), false); err != nil || ec != 0 {
				t.Fatalf("%s WRQ quota_%02d.bin = (errCode=%d, err=%v)", backend, i, ec, err)
			}
		}
		if ec, err := tftpWRQ(port, "quota_overflow.bin", "octet", []byte("x"), false); err != nil || ec != 3 {
			t.Fatalf("%s WRQ beyond store quota want ERROR 3, got (errCode=%d, err=%v)", backend, ec, err)
		}
	}

	t.Run("vm", func(t *testing.T) {
		p := pickUDPPort()
		runAgainst(t, "vm", exec.Command(animaBin, "run", "../examples/tftp_server.anm", "--", "server", "127.0.0.1", fmt.Sprintf("%d", p)), p)
	})
	t.Run("native", func(t *testing.T) {
		p := pickUDPPort()
		runAgainst(t, "native", exec.Command(nativeBin, "server", "127.0.0.1", fmt.Sprintf("%d", p)), p)
	})
}

func TestE2ETcpStreamBytesDualBackendParity(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)
	src := filepath.Join(tmp, "tcp_bytes.anm")
	prog := `import std.bytes as bytes
import std.concurrent as conc
import std.socket as sock
import std.time as time

def echo_one(own ln: sock.TcpListener) -> int:
    match ln.accept(timeout_ms=2000):
        Ok(c) ->
            match c.recv_bytes(4096, timeout_ms=2000):
                Ok(bv) ->
                    _ = c.send_bytes(bv)
                    match c.recv_bytes(16, timeout_ms=200):
                        Ok(_) -> print("unexpected")
                        Err(_) -> print("server_timeout_ok")
                Err(e) -> print(f"recv_err:{e}")
            c.close()
        Err(e) -> print(f"accept_err:{e}")
    ln.close()
    return 0

def main() -> int:
    match sock.listen_tcp("127.0.0.1", 0):
        Ok(ln) ->
            p = ln.port()
            pool = conc.ThreadPool(1, 4)
            f = pool.submit(() => echo_one(own ln))
            match sock.connect_tcp("127.0.0.1", p):
                Ok(c) ->
                    payload = bytes.u8(0).concat(bytes.u8(129)).concat(bytes.u8(0)).concat(bytes.u8(255)).concat(bytes.from_str("ws"))
                    match c.send_bytes(payload):
                        Ok(n) ->
                            time.sleep_ms(30)
                            match c.recv_bytes(1048576, timeout_ms=1):
                                Ok(got) ->
                                    print(f"sent={n} match={got == payload} hex={got.to_hex()}")
                                Err(e) -> print(f"client_recv_err:{e}")
                        Err(e) -> print(f"client_send_err:{e}")
                    c.close()
                Err(e) -> print(f"dial_err:{e}")
            _ = f.await()
            pool.shutdown()
            return 0
        Err(e) ->
            print(f"listen_err:{e}")
            return 1
`
	if err := os.WriteFile(src, []byte(prog), 0644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(animaBin, "check", src).CombinedOutput(); err != nil {
		t.Fatalf("anima check failed: %v\n%s", err, string(out))
	}
	vmOut, err := exec.Command(animaBin, "run", src).CombinedOutput()
	if err != nil {
		t.Fatalf("vm run failed: %v\n%s", err, string(vmOut))
	}
	natBin := filepath.Join(tmp, "tcp_bytes_native")
	if out, err := exec.Command(animaBin, "build", "-o", natBin, src).CombinedOutput(); err != nil {
		t.Fatalf("native build failed: %v\n%s", err, string(out))
	}
	natOut, err := exec.Command(natBin).CombinedOutput()
	if err != nil {
		t.Fatalf("native run failed: %v\n%s", err, string(natOut))
	}
	want := "sent=6 match=True hex=008100ff7773"
	if !strings.Contains(string(vmOut), want) || strings.TrimSpace(string(vmOut)) != strings.TrimSpace(string(natOut)) {
		t.Fatalf("VM vs Native mismatch:\nVM:     %q\nNative: %q", string(vmOut), string(natOut))
	}

	// Verify SPARK rejects unbounded max_bytes and out-of-range timeout_ms on recv_bytes
	badSrc := filepath.Join(tmp, "tcp_bytes_bad.anm")
	badProg := `import std.socket as sock
def bad(own c: sock.TcpStream, n: int) -> int:
    _ = c.recv_bytes(n, timeout_ms=100)
    c.close()
    return 0
def main() -> int:
    return 0
`
	_ = os.WriteFile(badSrc, []byte(badProg), 0644)
	if out, err := exec.Command(animaBin, "check", badSrc).CombinedOutput(); err == nil || !strings.Contains(string(out), "max_bytes_bounds") {
		t.Fatalf("expected max_bytes_bounds failure, got err=%v out=%s", err, string(out))
	}
}

func TestE2EP2PChatCluster(t *testing.T) {
	tmp := t.TempDir()
	animaBin := buildCLI(t, tmp)

	// 1. Verify all 3 formal kernels and built-in self-test on VM and Native
	if out, err := exec.Command(animaBin, "check", "../examples/p2p_chat.anm").CombinedOutput(); err != nil {
		t.Fatalf("p2p_chat check failed: %v\n%s", err, string(out))
	}
	if out, err := exec.Command(animaBin, "run", "../examples/p2p_chat.anm").CombinedOutput(); err != nil || !strings.Contains(string(out), "p2p_chat self_test PASS") {
		t.Fatalf("p2p_chat VM self_test failed: %v\n%s", err, string(out))
	}
	nativeBin := filepath.Join(tmp, "p2p_chat_native")
	if out, err := exec.Command(animaBin, "build", "-o", nativeBin, "../examples/p2p_chat.anm").CombinedOutput(); err != nil {
		t.Fatalf("p2p_chat native build failed: %v\n%s", err, string(out))
	}
	if out, err := exec.Command(nativeBin).CombinedOutput(); err != nil || !strings.Contains(string(out), "p2p_chat self_test PASS") {
		t.Fatalf("p2p_chat native self_test failed: %v\n%s", err, string(out))
	}

	freeTCPPort := func(t *testing.T) int {
		t.Helper()
		ln, err := net.Listen("tcp4", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		p := ln.Addr().(*net.TCPAddr).Port
		_ = ln.Close()
		return p
	}
	freeUDPPort := func(t *testing.T) int {
		t.Helper()
		pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		p := pc.LocalAddr().(*net.UDPAddr).Port
		_ = pc.Close()
		return p
	}

	type p2pState struct {
		Node    string         `json:"node"`
		Addr    string         `json:"addr"`
		Version int            `json:"version"`
		VC      map[string]int `json:"vc"`
		Peers   []struct {
			Name string `json:"name"`
			Addr string `json:"addr"`
		} `json:"peers"`
		Messages []struct {
			ID     string         `json:"id"`
			Sender string         `json:"sender"`
			Text   string         `json:"text"`
			VC     map[string]int `json:"vc"`
		} `json:"messages"`
		HoldbackCount int `json:"holdback_count"`
	}

	getState := func(httpPort int) (p2pState, error) {
		var st p2pState
		resp, err := http.Get(fmt.Sprintf("http://127.0.0.1:%d/api/state", httpPort))
		if err != nil {
			return st, err
		}
		defer resp.Body.Close()
		b, err := io.ReadAll(resp.Body)
		if err != nil {
			return st, err
		}
		if resp.StatusCode != 200 {
			return st, fmt.Errorf("status %d: %s", resp.StatusCode, string(b))
		}
		err = json.Unmarshal(b, &st)
		return st, err
	}

	waitState := func(t *testing.T, httpPort int, timeout time.Duration, pred func(p2pState) bool, desc string) p2pState {
		t.Helper()
		deadline := time.Now().Add(timeout)
		var last p2pState
		var lastErr error
		for time.Now().Before(deadline) {
			st, err := getState(httpPort)
			if err == nil && pred(st) {
				return st
			}
			last, lastErr = st, err
			time.Sleep(50 * time.Millisecond)
		}
		t.Fatalf("timed out waiting for %s on port %d (last=%+v err=%v)", desc, httpPort, last, lastErr)
		return last
	}

	runCluster := func(t *testing.T, backend string, mkCmd func(name string, httpPort, p2pPort int, seeds ...string) *exec.Cmd) {
		t.Helper()
		aHTTP, aP2P := freeTCPPort(t), freeUDPPort(t)
		bHTTP, bP2P := freeTCPPort(t), freeUDPPort(t)
		cHTTP, cP2P := freeTCPPort(t), freeUDPPort(t)
		dHTTP, dP2P := freeTCPPort(t), freeUDPPort(t)

		procs := []*exec.Cmd{
			mkCmd("alice", aHTTP, aP2P),
			mkCmd("bob", bHTTP, bP2P, fmt.Sprintf("127.0.0.1:%d", aP2P)),
			mkCmd("carol", cHTTP, cP2P, fmt.Sprintf("127.0.0.1:%d", bP2P)),
			mkCmd("dave", dHTTP, dP2P),
		}
		for _, p := range procs {
			if err := p.Start(); err != nil {
				t.Fatalf("%s start node failed: %v", backend, err)
			}
			proc := p
			t.Cleanup(func() {
				if proc.Process != nil {
					_ = proc.Process.Kill()
				}
				_ = proc.Wait()
			})
		}

		// Wait for transitive 3-node discovery: alice <-> bob <-> carol
		// (4 concurrent VM processes each run full 3-core verification on startup, so allow 30s on 2-core CI runners)
		waitState(t, aHTTP, 30*time.Second, func(s p2pState) bool { return len(s.Peers) == 2 }, "alice discovers bob+carol")
		waitState(t, bHTTP, 30*time.Second, func(s p2pState) bool { return len(s.Peers) == 2 }, "bob discovers alice+carol")
		waitState(t, cHTTP, 30*time.Second, func(s p2pState) bool { return len(s.Peers) == 2 }, "carol discovers alice+bob")
		waitState(t, dHTTP, 30*time.Second, func(s p2pState) bool { return s.Node == "dave" }, "dave HTTP server ready")

		// Verify embedded HTTP UI is served
		uiResp, err := http.Get(fmt.Sprintf("http://127.0.0.1:%d/", aHTTP))
		if err != nil {
			t.Fatalf("%s GET /: %v", backend, err)
		}
		uiBody, _ := io.ReadAll(uiResp.Body)
		_ = uiResp.Body.Close()
		if uiResp.StatusCode != 200 || !strings.Contains(string(uiBody), "new WebSocket(") {
			t.Fatalf("%s unexpected UI response: status=%d", backend, uiResp.StatusCode)
		}

		// Connect real RFC 6455 WebSocket to alice, verify Sec-WebSocket-Accept & send a message
		wsConn, err := net.DialTimeout("tcp", fmt.Sprintf("127.0.0.1:%d", aHTTP), 2*time.Second)
		if err != nil {
			t.Fatalf("%s ws dial: %v", backend, err)
		}
		defer wsConn.Close()
		_ = wsConn.SetDeadline(time.Now().Add(4 * time.Second))
		hsReq := "GET /ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n"
		if _, err := wsConn.Write([]byte(hsReq)); err != nil {
			t.Fatalf("%s ws write hs: %v", backend, err)
		}
		hsBuf := make([]byte, 4096)
		hn, err := wsConn.Read(hsBuf)
		if err != nil || !strings.Contains(string(hsBuf[:hn]), "Sec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=") {
			t.Fatalf("%s ws handshake failed: err=%v resp=%q", backend, err, string(hsBuf[:hn]))
		}
		// Send masked client text frame
		msgPayload := []byte(`{"type":"send","text":"hello from alice via ws"}`)
		mask := [4]byte{0x37, 0xfa, 0x21, 0x3d}
		frame := make([]byte, 0, 6+len(msgPayload))
		frame = append(frame, 0x81, byte(0x80|len(msgPayload)), mask[0], mask[1], mask[2], mask[3])
		for i, b := range msgPayload {
			frame = append(frame, b^mask[i%4])
		}
		if _, err := wsConn.Write(frame); err != nil {
			t.Fatalf("%s ws send frame: %v", backend, err)
		}

		// Wait for carol to deliver alice:1, then send causal reply from carol via POST /api/send
		waitState(t, cHTTP, 5*time.Second, func(s p2pState) bool {
			return len(s.Messages) == 1 && s.Messages[0].ID == "alice:1"
		}, "carol delivers alice:1")

		postResp, err := http.Post(
			fmt.Sprintf("http://127.0.0.1:%d/api/send", cHTTP),
			"application/json",
			strings.NewReader(`{"text":"causal reply from carol"}`),
		)
		if err != nil || postResp.StatusCode != 200 {
			t.Fatalf("%s carol POST /api/send failed: err=%v", backend, err)
		}
		_ = postResp.Body.Close()

		// All 3 nodes converge with causal order [alice:1, carol:1]
		for _, port := range []int{aHTTP, bHTTP, cHTTP} {
			st := waitState(t, port, 5*time.Second, func(s p2pState) bool {
				return len(s.Messages) == 2 && s.HoldbackCount == 0
			}, "2 messages converged")
			if st.Messages[0].ID != "alice:1" || st.Messages[1].ID != "carol:1" {
				t.Fatalf("%s unexpected causal order on port %d: %+v", backend, port, st.Messages)
			}
			if st.VC["alice"] != 1 || st.VC["carol"] != 1 {
				t.Fatalf("%s unexpected VC on port %d: %+v", backend, port, st.VC)
			}
		}

		// Dynamic runtime join: dave joins alice via POST /api/join and catches up on peers + history
		waitState(t, dHTTP, 5*time.Second, func(s p2pState) bool { return s.Node == "dave" }, "dave ready")
		joinResp, err := http.Post(
			fmt.Sprintf("http://127.0.0.1:%d/api/join", dHTTP),
			"application/json",
			strings.NewReader(fmt.Sprintf(`{"peer":"127.0.0.1:%d"}`, aP2P)),
		)
		if err != nil || joinResp.StatusCode != 200 {
			t.Fatalf("%s dave POST /api/join failed: err=%v", backend, err)
		}
		_ = joinResp.Body.Close()

		dst := waitState(t, dHTTP, 6*time.Second, func(s p2pState) bool {
			return len(s.Peers) == 3 && len(s.Messages) == 2 && s.HoldbackCount == 0
		}, "dave dynamic join + anti-entropy catch-up")
		if dst.Messages[0].ID != "alice:1" || dst.Messages[1].ID != "carol:1" {
			t.Fatalf("%s dave history order mismatch: %+v", backend, dst.Messages)
		}

		// Inject out-of-order UDP chat packet whose causal dependency (alice:99) has not arrived;
		// verify alice buffers it in holdback instead of delivering out of causal order.
		uconn, err := net.Dial("udp4", fmt.Sprintf("127.0.0.1:%d", aP2P))
		if err != nil {
			t.Fatalf("%s dial udp: %v", backend, err)
		}
		futurePkt := `{"addr":"127.0.0.1:1","kind":"chat","msg_id":"eve:1","msgs":[],"peers":[],"sender":"eve","text":"future","vc":{"alice":99,"eve":1}}`
		_, _ = uconn.Write([]byte(futurePkt))
		_ = uconn.Close()

		ast := waitState(t, aHTTP, 4*time.Second, func(s p2pState) bool {
			return s.HoldbackCount == 1
		}, "alice buffers out-of-order eve:1 in holdback")
		if len(ast.Messages) != 2 {
			t.Fatalf("%s out-of-order message was delivered prematurely: %+v", backend, ast.Messages)
		}

		// Cross-origin WebSocket upgrade must be rejected with 403 Forbidden.
		evilConn, err := net.DialTimeout("tcp", fmt.Sprintf("127.0.0.1:%d", aHTTP), 2*time.Second)
		if err != nil {
			t.Fatalf("%s dial evil ws: %v", backend, err)
		}
		evilHS := fmt.Sprintf("GET /ws HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nOrigin: https://evil.example\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n", aHTTP)
		_, _ = evilConn.Write([]byte(evilHS))
		_ = evilConn.SetReadDeadline(time.Now().Add(2 * time.Second))
		evilBuf := make([]byte, 512)
		en, _ := evilConn.Read(evilBuf)
		_ = evilConn.Close()
		if !strings.Contains(string(evilBuf[:en]), "403 Forbidden") {
			t.Fatalf("%s expected 403 for cross-origin WS, got: %q", backend, string(evilBuf[:en]))
		}

		// Oversized message must be rejected with 400 without advancing alice's vector clock.
		hugeBody := fmt.Sprintf(`{"text":"%s"}`, strings.Repeat("x", 5000))
		hugeResp, err := http.Post(fmt.Sprintf("http://127.0.0.1:%d/api/send", aHTTP), "application/json", strings.NewReader(hugeBody))
		if err != nil {
			t.Fatalf("%s oversized POST failed: %v", backend, err)
		}
		_ = hugeResp.Body.Close()
		if hugeResp.StatusCode != 400 {
			t.Fatalf("%s expected 400 for oversized message, got %d", backend, hugeResp.StatusCode)
		}

		// Split-TCP HTTP POST (headers and JSON body in separate writes) must succeed and advance alice to alice:2.
		splitConn, err := net.DialTimeout("tcp", fmt.Sprintf("127.0.0.1:%d", aHTTP), 2*time.Second)
		if err != nil {
			t.Fatalf("%s dial split http: %v", backend, err)
		}
		splitBody := `{"text":"split-ok"}`
		splitHdr := fmt.Sprintf("POST /api/send HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n", aHTTP, len(splitBody))
		_, _ = splitConn.Write([]byte(splitHdr))
		time.Sleep(25 * time.Millisecond)
		_, _ = splitConn.Write([]byte(splitBody))
		_ = splitConn.SetReadDeadline(time.Now().Add(2 * time.Second))
		splitBuf := make([]byte, 2048)
		sn, _ := splitConn.Read(splitBuf)
		_ = splitConn.Close()
		if !strings.Contains(string(splitBuf[:sn]), "200 OK") {
			t.Fatalf("%s expected 200 OK for split-TCP POST, got: %q", backend, string(splitBuf[:sn]))
		}
		waitState(t, cHTTP, 4*time.Second, func(s p2pState) bool {
			return len(s.Messages) == 3 && s.Messages[2].ID == "alice:2"
		}, "carol receives alice:2 after rejected oversized send + split-TCP send")
	}

	t.Run("vm", func(t *testing.T) {
		runCluster(t, "vm", func(name string, httpPort, p2pPort int, seeds ...string) *exec.Cmd {
			args := []string{"run", "../examples/p2p_chat.anm", "--", "node", name, fmt.Sprintf("%d", httpPort), fmt.Sprintf("%d", p2pPort)}
			args = append(args, seeds...)
			return exec.Command(animaBin, args...)
		})
	})

	t.Run("native", func(t *testing.T) {
		runCluster(t, "native", func(name string, httpPort, p2pPort int, seeds ...string) *exec.Cmd {
			args := []string{"node", name, fmt.Sprintf("%d", httpPort), fmt.Sprintf("%d", p2pPort)}
			args = append(args, seeds...)
			return exec.Command(nativeBin, args...)
		})
	})
}

func TestE2ERelationMultiplicityParity(t *testing.T) {
	src := `
import std.json as json

entity Item:
    price: int[1..100]

entity Order:
    len: int[0..100]
    rel items -> 1..2 Item

def check_decode(raw: str) -> str:
    match json.decode[Order](raw):
        Ok(o) -> return f"ok:{len(o.items)}:{o.items[0].price}"
        Err(e) -> return "err"

def main() -> int:
    print(check_decode("{\"len\":0,\"items\":[]}"))
    print(check_decode("{\"len\":1,\"items\":[{\"price\":42}]}"))
    print(check_decode("{\"len\":2,\"items\":[{\"price\":10},{\"price\":20}]}"))
    print(check_decode("{\"len\":3,\"items\":[{\"price\":1},{\"price\":2},{\"price\":3}]}"))
    return 0
`
	runOnBothBackends(t, "rel_multiplicity", src, "err\nok:1:42\nok:2:10\nerr\n")
}

func TestE2EBoundedRelationalModel(t *testing.T) {
	src := `
entity User:
    name: str
    rel manager -> 0..1 User

model OrgModel:
    scope 4
    fact acyclic(User.manager)
    assert NoSelfManage: forall u: User => u not in u.manager
    run TwoLevel: exists a: User => exists b: User => b in a.manager

def main() -> int:
    u = User(name="alice", manager=None)
    print(u.name)
    return 0
`
	runOnBothBackends(t, "bounded_rel_model", src, "alice\n")
}
