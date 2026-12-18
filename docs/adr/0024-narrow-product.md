# 0024 Verify an unmetered wide product with a narrow factor

- Status: Accepted
- Date: 2026-12-18

## Context

Sierra can defer the check of a wide product by passing a guarantee token
to another statement. For two full u128 operands, verifying a field
equation on two u128 limbs permits wraparound. Upstream splits the
operands and intermediate products, spending nine range checks. A known
u64 factor gives a much smaller bound.

## Decision

Only consider a wide product whose guarantee is consumed by the next
statement. Keep the product hint and the high and low result cells. Check
the low limb as u128 and the high limb both as u128 and after adding
2^128 − 2^64. These two checks imply that the high limb fits in u64.
The equation relating the limbs to the product is then exact in the
integers. Both the left and right sides are below 2^192.

[Product.lean](../../spec/HairyCairoSpec/Opt/Product.lean) proves equivalence
to Sierra's product predicate in both directions and uniqueness of the
limbs. In particular, the overflow branch must see the same value even
when the hint is untrusted.

Require an unmetered original lowering, an identified narrow operand, a
fresh range-check buffer and a verified relocation of all affected code.
A rewrite must account for every live stack cell and every subsequent
reference to the changed range-check buffer, including hint operands.
A candidate that cannot establish these conditions must be declined.

The initial rule requires an immediately preceding u64 literal, a
range-check parameter at the start of the frame and either an uncalled
entry or a self-recursive callee with variable AP change. The matcher
checks all 23 original verifier instructions, including the three division
hints. The replacement uses seven instructions. After the hint, three
temporaries replace fifteen. The lift computes live stack distances
through forward branches. At a call or unequal join it retains a lower
bound and refuses ambiguous references. The only permitted uses of the
original range-check pointer after the region are indexed reads or advances
beyond the old nine cells. The new code moves these indices back by six.
The complete stream is compared again, including hint cells and every
relative branch or call spanning the edit.

The generator consumes a proposal from `hc-check plan-product`. The
separate `hc-check casm-product` verdict recomputes it from the old
CASM and original Sierra. The caller remains responsible for binding the
old lowering to that Sierra. [Regression checks](../../tools/check_product.py)
include either operand order, overflow and panic paths, dictionary loops,
and deliberate changes to arithmetic, layout, access paths and hints.

## Consequences

The rule saves six range checks per execution. Its arithmetic theorem
assumes the wide operand is a u128. The original lowering, typed call
boundaries, range-check behavior and executable matcher remain part of
the trust boundary. The change affects resource counts and has no
metered gas or on-chain claim.
