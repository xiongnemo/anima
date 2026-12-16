# LLM Agent Security Sandbox

[Open agent_sandbox.anm in the Playground](https://anima.anzupop.com/playground.html#example=agent_sandbox)

A verified reference monitor and tool-execution workflow for an LLM agent. It combines SPARK token-budget conservation, an FSP/LTS security gate proving unapproved shell execution is unreachable, and a 1-safe sound Petri workflow net for parallel context fetch and gated execution.

```
anima run examples/agent_sandbox.anm
```

Expected output: `agent ran=True left=8500 spent=1500`, exit code `0`.

## Model and execution

- **Budget accounting**: `AgentSession` tracks `budget_left` and `budget_spent` (`int[0..100_000]`) with `invariant: budget_left + budget_spent <= 100_000`. `charge_tool_call(mut sess, cost)` transfers `cost` (`int[1..5_000]`) from `budget_left` to `budget_spent` when sufficient budget remains.
- **Reference monitor (`ToolGate`)**: transitions `Unapproved --policy_allow--> Approved --exec_shell--> Executed --log_audit--> Unapproved` (with `deny_shell` and `revoke` returning to `Unapproved`), maintaining `approved == 1` only in `Approved`.
- **Workflow (`AgentPlan`)**: charges the step cost; on failure routes to `abort_plan`; on success forks `read_ctx` (acquiring/releasing a `sandbox_slot` pool token) and `gated_exec` (`policy_allow` -> `exec_shell` -> `log_audit`), then joins and finishes.

## What is proved

All applicable checks pass (`39` SPARK VCs, `0` failed, `0` unknown; `1` LTS system, `0` typestate errors; `1` WF-net):

- **Budget conservation.** SPARK proves `charge_tool_call` never underflows `budget_left`, never exceeds `100_000`, and conserves `budget_left + budget_spent`. See [contracts.md](../contracts.md).
- **No unapproved shell execution (`system AgentSecurityCell`).** Composes `AgentPlan` with `ToolGate` and proves `deadlock_free`, `satisfies NoUnapprovedShell` (`exec_shell` is unreachable without a preceding `policy_allow`), and `ltl: always (exec_shell -> eventually log_audit)`. See [concurrency.md](../concurrency.md).
- **Workflow soundness (`workflow AgentPlan`).** Proved bounded, 1-safe, sound, and short-circuit L4-live as a Petri WF-net. See [workflows.md](../workflows.md).

## What is not proved

- **Policy correctness**: `policy_allow` is modeled as an abstract gate action; the heuristic or human approval logic deciding whether a command is safe is outside the model.
- **OS-level process isolation**: sandboxing of actual child processes, filesystem mounts, or network namespaces is not implemented here.
