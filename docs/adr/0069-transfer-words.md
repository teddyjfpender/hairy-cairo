# 0069. Check exact panic words before choosing CASM

- Status: Proposed
- Date: 2026-12-26

## Context

A user of a u128 transfer must distinguish insufficient funds from an
overflow at the recipient. A single panic flag cannot tell which check
won. The ordinary Sierra semantics leaves the memory of an array append
unspecified. A general statement about its contents would be false.

## Decision

Offer [a separate check](../certify.md#check-the-panic-words-of-a-transfer)
for one unmetered transfer shape. Reuse the source checker's semantics
for runs that record their appends. Construct a returning run for every
input triple, then apply the source theorem to it and every other recorded
return. Check the effective instructions and helper calls, including the
words of both panics. Keep the function table and the two digests in the
receipt. The standard report stays unchanged unless the user requests
this additional claim.

## Consequences

Users can compare the two results without a CASM placement. A new compiler
lowering may need new witness proofs. Neither the ordinary Sierra-to-CASM
policy nor the scope of source-to-CASM changes. The transfer tests include
reordered checks, changed payloads, wrong entry points and stale receipts.
