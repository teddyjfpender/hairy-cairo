# 0075. Exercise undeployed contracts with the pinned testing host

- Status: Proposed
- Date: 2026-12-26

## Context

The counter calls its owner when decreasing the stored value. A missing
binding can be a scenario mistake. A deliberate test of the two ways this
call can fail needs an explicit assumption about the deployment map.

## Decision

Select an empty map with a command-line option. Reject any supplied registry
and require an effects report. Delegate the charge and failure words to the
pinned Cairo runner. Reject a successful response, retain the attempted
request and exact response, and mark the child absent. Use the same option
on stock and candidate runs. Keep the existing unbound-address refusal in
ordinary runs, even for an underfunded call.

## Consequences

The [counter regression](../../tools/check_runner_scenarios.py) tests both
sides of the call charge and compares readback after an event runs out of
gas following a provisional write. The
[scenario guide](../../bench/contracts/SCENARIOS.md#exercise-a-missing-contract)
states the boundaries of the local observation. A proof for this profile
must also bind the deployment assumption and cannot use it to infer
anything about a live registry.
