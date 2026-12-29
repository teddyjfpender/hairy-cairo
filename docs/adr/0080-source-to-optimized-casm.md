# 0080. Carry a property from the Cairo source to optimized CASM

Proposed.

## Context

Two theorems were next to each other and did not meet:

- `Contract.Follows` ([section 24.8](../spec/24-source-to-sierra.md#248-entry-points-of-contracts)): finished calls of a class show what its Cairo source shows.
- `Optimized.Answers` ([decision 0078](0078-properties-of-calls.md)): a property of all paths of the original Sierra holds for finished calls of the optimized CASM.

We want one statement: what follows from the source holds for the optimized CASM.

## Decision

**Compare the optimized class with the source directly.** `contract-source` never asked who made the class. It accepts the optimized class of the OpenZeppelin ERC20 at the same entry points
as the original. So one theorem is enough. `Link.carry` states it for one entry point whose row is accepted, and for properties of
[`Calls/Call.lean`](../../spec/HairyCairoSpec/Calls/Call.lean). It says nothing about the other entry points of the class.

**The comparison with the original is an addition.** With `--original` the command runs both checks on the same bytes and gives one answer. It can only refuse more. It adds that the class
never costs more, with the premises of that theorem. `Link.carry_optimized` keeps the two parts apart, because their premises are different.

**The source runs a summary.** For `transfer`, `approve`, `transfer_from` and `transferFrom` of OpenZeppelin the summaries of decision 0078 are now also proved from the source. A property of a summary needs no new
proof.

## The other way

The other way goes from the source to the original class, and from there to the optimized one. It would cover an optimized class that the comparison with the source refuses. It has a gap:

- `Follows` is about Sierra runs on memory, with a frame of Starknet.
- The property that `Optimized.Answers` starts from is about all paths of the original on values (`Join.original`), for any gas.
- Nothing proves that each such path is a run of the first kind. The comparison with the source would need a second soundness proof, on values.

We did not need it for the contract that we have. If the optimizer makes code that the comparison with the source cannot follow, the entry point is refused, and nothing is claimed.

## Consequences

- No new assumption. New text to review: `answerIn`, `exchangesIn` (with `exchangesBy`), `readCall`, `hashIn`, `Small`, `Allows` and `Keeps` in
  [`Contract/Calls`](../../checker/HairyCairoChecker/Contract/Calls.lean).
- A property cannot see block or transaction data. `answerIn` drops ten of the eleven lists of the execution information, and keeps the caller, the contract and the selector.
- The reader of Cairo is trusted as before ([decision 0079](0079-components-from-source.md)). Its answer is still experimental.
- `contract-source` has the new options `--original` and `--require`, and new fields: `properties` in an accepted answer, `original` and `required` with these options, and `summary` in a
  row. `hc certify` does not call it.
- One call at a time. Histories of calls, storage between calls and rollback are not part of this.
