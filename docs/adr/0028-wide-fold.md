# 0028 Guard a checked two-limb product sum

Accepted on 18 December 2026.

## Context

A checked sum of u256 products can exceed the Cairo field even when each
source operation succeeds. A single field expression for the whole sum
would lose information. The source can also panic on the low index addition,
the wide multiplication or the accumulated sum.

## Decision

For an unmetered zero-based unsigned loop with a zero initial accumulator,
recognize terms of the form

    ((lo + i) + 2^128 * hi) * b

Here each input occupies one u128 cell and the multiplier's upper limb
is zero. The checker recovers the argument positions from the initial
call and the return order from the empty arm. It follows the body and
its callees with symbolic limbs. It checks both outcomes of the high
limb zero test and both outcomes of the low addition carry. Each of
these four paths must have the required back edge, unchanged invariants,
output limbs and exact list of arithmetic obligations. Helper names,
Sierra statement locations and actual runtime values are immaterial.

Let R = 2^128. Return zero immediately on an empty range. For nonempty
ranges require n < 2^16, lo ≤ R − 2^16, hi < 2^7 and b < 2^104. On any
miss, enter the original code with an advanced range-check pointer. The
true and false arms use complementary range constraints from ADR 0023.
On success compute the low sum X and high sum Y as

    2 X = n * (2 * lo + n − 1) * b
      Y = n * (hi * b)

X is below 2^248 and Y below 2^127. A division hint produces q and r
subject to X = q R + r in the field, q and r in u128, and
q + R − 2^120 in u128. The third range cell forces q below 2^120, so
the field equality determines both limbs. Return (r, q + Y). The entire
u256 accumulator never has to fit in a field cell.

## Consequences

[WideFold.lean](../../spec/HairyCairoSpec/Opt/WideFold.lean) proves the
partial sum bounds, carry arithmetic, checked-source behavior, uniqueness
of the split and agreement with the field expression. The executable
Sierra interpreter, instruction templates and typed ABI remain trusted.
The checker reconstructs the whole entry including its hints, branches,
relocated functions and the unchanged original code. The added entry
increases bytecode size. A failed guard can increase steps and range
checks. Metered code retains the original path.

[The fold tests](../../tools/check_fold.py) compare the pinned VM against
the original program and check large cases independently using integer
arithmetic. [Bundle tests](../../tools/check_optimized.py) replay both
front ends with the optimizer unavailable.
