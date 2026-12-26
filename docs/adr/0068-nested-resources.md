# 0068. Measure each contract frame without changing its effects

- Status: Proposed
- Date: 2026-12-26

## Context

[The local registry](0066-bound-contract-calls.md) reports total resources
for each top-level call. A consumer comparing two VMs also needs the cost
of the parent, each attempted child and any reentry. The candidate can use
a different number of instructions even when its ordered effects match.

## Decision

Allow a registry fixture to request a separate [resource table](../../bench/contracts/SCENARIOS.md#measure-each-frame).
Identify a frame by its top-level index and the successive child-call
indices on the path to it. Keep stock and candidate tables separate.
Use the resources of each VM before adding child work for local counts.
Check the sum against the existing inclusive counts.

Wait for the root to return before deciding which frames committed. Keep
work from panics, caught failures, successful children of reverted parents
and isolated probes. A request with too little gas to enter the child has
an address and selector but no measured counters.

## Consequences

The default output, ordered effects, gas charges and comparisons are
unchanged. A client can check the split or use the counts as execution
inputs. These measurements carry no proof of CPU execution or compiler
correctness.
