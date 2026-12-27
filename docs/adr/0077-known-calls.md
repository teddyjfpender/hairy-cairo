# 0077. Compute calls on constants, and check them by running the call

Accepted for experimental use.

## Context

The typical call of an ordinary contract saves almost nothing with `hc optimize --contract`
([profile](../../bench/contracts/REPRICE.md#what-ordinary-calls-pay-for)). Most of its gas is for requests to Starknet, and the
number and order of requests are part of the behavior that must stay. What is left are small amounts in many
places, and some calls that the pinned compiler does not compute although all arguments are constants.
`SCALE * SCALE` on `u256` is the usual one: the compiler does not run the overflow check of a wide product.

## Decision

`hc-opt known-calls` replaces such a call by the constants that it returns. It is a separate step before `hc optimize`.

The improvement checker gets one general ability and no rule for this rewrite: a line (`Improve/Line.lean`) may go through
calls that return before it ends, through branches that the values decide, and through a `u128` product
together with its check. `Line.crosses` proves the same statement about these lines as before. The proposer is not trusted, and the
new program carries no mark or witness.

## Alternatives

- A step of one program alone for each operation on constants (`known`). It cannot cross the product, since a
  product claim counts only with its check, and the check is another statement.
- Let the checker trust the results that the proposer computed. That would add trust.
- Inline the callee and simplify it. The code gets longer first, and each step needs its own check.
- Division of a `u512` by a constant, as long division. It would save more in Vesu, but needs a new theorem.

## Consequences

Few classes have such calls. In the others the program stays the same. The step is not a rule of `hc optimize` yet, so
`hc verify` does not cover it: `hc certify NEW --original OLD` does.

The checker first refused about half of the public classes with such a call. We then looked at two of them and let a line take
structs apart, and let it be longer. So these classes show that the step works on them, and not how often it would work on others
([numbers](../../bench/contracts/REPRICE.md#calls-on-constants)).
