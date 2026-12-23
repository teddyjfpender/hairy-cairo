# 0053. Divide by constants limb by limb

Accepted for experimental use.

## Context

`u256_safe_divmod` works for any divisor. It proves a product of the quotient with the divisor, and
a mask, a shift and a scale factor all pay for that. Contracts that pack fields into a word divide by
known powers of two, often twice for the same word: once for the field and once for the rest.

## Decision

The rule `divisions` of `hc optimize --contract` replaces the division where the divisor is a constant `c`
below `2^122`, or `c * 2^128`. It writes a long division with at most two `bounded_int_div_rem`. A
mask and a shift of one value share a division. It cannot be used with `--allow-dearer`.

The improvement checker accepts it through one rule for straight pieces of code
(`Improve/Line.lean`). The rule compares what both pieces compute for all operands, so it covers each
divisor and any order of the steps. [Chapter 25](../spec/25-improvement.md) describes it.

## Alternatives

- A rule for each power of two. It would need one proof for each shape that the pass can write.
- A replaced call, as for wide products. The division is an operation in the middle of a function,
  and a helper would cost a call.
- Divide by larger constants. The bounded division of Cairo needs a short quotient or divisor.

## Consequences

New classes declare types of bounded integers, which `hc-oracle class-repack` accepts only with
`--compute`. The code is shorter than before. The checker, not the pass, decides whether a site is
cheaper on every path, and it refuses some.
