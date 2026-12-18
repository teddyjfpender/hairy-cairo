# 0019 Validate the executable layout before lifting CASM

- Status: Accepted
- Date: 2026-12-18

## Context

The optimizer checker used the word sizes of instructions to assign program
counters. Consumers could read different positions from the document.
A signed relative jump landing before the first instruction was also
converted to a natural number before comparison. In Lean, that converts
every negative target to zero. A malformed jump could therefore compare
equal to a real jump to the start of the program.

## Decision

All optimization checkers share one layout check. Require the recorded
positions and total size to agree with decoded word sizes. Function names
and entries must each be unique. A function starts at zero and every entry
starts an instruction. Check immediate relative destinations before
converting to natural numbers. Allow calls to the first word of the Cairo
runner footer, the return instruction used to find the builtin cost table.

Match both the function list and the order in memory across a rewrite.
Require argument and result widths to agree on every function. Check each
rewritten function once. The production assembler also reconstructs the
instruction fields and requires an exact round trip before emitting words.

## Consequences

A reader now rejects several malformed documents it could previously
normalize. This check leaves the symbolic lift and the calling convention in
the trust base. The regression suite includes an identity rewrite with a
real jump to zero, mutations with negative targets, jumps into immediates,
inconsistent positions, a changed O1 signature and a duplicate O2 witness.
