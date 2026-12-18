# 0023 Guarded integer folds for unmetered programs

- Status: Proposed
- Date: 2026-12-18

## Context

Opaque integer inputs prevent ordinary constant propagation from discharging
per-iteration overflow checks. A fast path that succeeds on the benchmark
inputs can still give the wrong answer when the source panics. Eliding one
check on the input to a wide multiplication can also invalidate a later
narrowing or the partial-sum bound.

## Decision

Use a whole-function, unmetered rule with a dynamic guard. The recognized
computation is a pure fold over a half-open unsigned integer range. The
checker must obtain its operations, accumulator, result and loop boundaries
from the supplied Sierra. Argument values come from the caller. Any operand
outside the proven domain executes the original code. A candidate must keep
that code intact and preserve the return layout, including panic payloads.

The first arithmetic rule covers the sum of a scaled, biased square of a
linear function of the index. Check the largest argument once. A bound on
the number of terms and the scale guarantees that all the wide products
and partial sums fit. The specification proves these bounds sufficient for
every iteration. It then proves a quadratic summation formula in the Cairo
field, with an explicitly checked inverse of six. Empty ranges return the
initial accumulator without using a negative index.

## Consequences

A successful shortcut can consume fewer range-check cells. The observable
contract comprises typed application results and panic behavior. The
range-check segment, available space and runtime ABI retain their usual
assumptions. Steps, range-check usage, memory holes and code size must be
measured separately, including inputs that take the fallback. The arithmetic
lemma alone establishes no claim about source recognition, machine code,
metered gas or acceptance on chain.
