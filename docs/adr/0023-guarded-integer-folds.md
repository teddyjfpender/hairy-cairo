# 0023 Guarded integer folds for unmetered programs

- Status: Accepted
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

For the paired quotient and residue sums, bound the largest linear
argument by the u32 maximum. Bounding the count by the divisor and the
product of count and divisor by that same maximum protects both partial
sums. Strip whole multiples of the divisor from the slope and intercept.
Then interchange rows and columns of the lattice under the remaining
line. This replaces the divisor by the old slope modulo the divisor, and
the iteration stops when the new column count is zero. Compute the
residue sum from the total of the linear terms and the quotient sum.
The descent law and all intermediate divisor and operand bounds are in
[Division.lean](../../spec/HairyCairoSpec/Opt/Division.lean). Each division
hint requires a field equation, both outputs in the range check segment,
and a third cell proving the residue is below the divisor.

For a u32 affine recurrence modulo a constant, the input guard checks
the seed. The largest possible product plus offset must fit in u32 for
every residue. Square the transition modulo the divisor at compile time.
Every low bit either applies its power or leaves the state alone. The two
arms enforce zero and one, and the final quotient must be zero. This chain
represents at most 32 bits, so its field equations cannot wrap. Reducing
after each three updates bounds the temporary by the fourth power of
the divisor, which is below 2^128. See the [bit trace, bounds and
refinement](../../spec/HairyCairoSpec/Opt/Recurrence.lean).

The checker extracts candidate plans with `hc-check plan-fold`. This
command alone accepts no rewrite. The separate `hc-check casm-fold` stage
repeats the extraction from Sierra and checks the entire proposed entry
against an independent template, with no additional edits allowed to
the original program. The trusted lift assumes well-typed Sierra, typed
inputs, valid old lowering and a fresh CASM call frame. In particular the
caller must establish the old lowering or replay it from the source.
The fast and fallback entries have the same application result layout.

## Consequences

A successful shortcut can consume fewer range-check cells. The observable
contract comprises typed application results and panic behavior. The
range-check segment, available space and runtime ABI retain their usual
assumptions. Steps, range-check usage, memory holes and code size must be
measured separately, including inputs that take the fallback. The arithmetic
lemma alone establishes no claim about source recognition, machine code,
metered gas or acceptance on chain.
