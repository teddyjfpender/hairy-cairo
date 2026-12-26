# 0066. Bind each local contract call to its own class

- Status: Proposed
- Date: 2026-12-25

## Context

A vault asks its token for a balance and may then request a transfer.
A fixture that supplies only a token return value cannot show which caller
the token saw or whether an allowance write survived a failure. The pinned
testing host also leaves the selector at zero on direct calls.

## Decision

Add an opt-in [address registry](../../bench/contracts/SCENARIOS.md#bind-a-callee)
to `o2-run contract`. Pin each Sierra class and stock CASM file. Recompile
each class with the pinned wrapper and execute each external request against
its bound image in a fresh VM. Each frame gets a copy of the caller's world.
Only a successful return updates the caller. Preserve the caller's call
context across that update. Fill the selector in each new execution-info
response while its cell is still unaccessed.

Record a child inside the triggering syscall, including any failed attempts.
Keep resource totals on the outer receipt, so the comparison of ordered
effects can tolerate a change in the number of instructions.

## Consequences

The runner can test both a child panic that a caller catches and a caller
panic after a successful child write. Missing bindings and unsupported calls
stop the run. The registry is local, the execution tree is bounded and all
fixture identities must be reviewed by the consumer. This changes no compiler
certificate, Lean claim or production host.
