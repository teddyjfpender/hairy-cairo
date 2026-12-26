# 0072. Check the first failed operation of a fee payment

- Status: Proposed
- Date: 2026-12-26

## Context

A [consumer of the recorded transfer proof](https://github.com/teddyjfpender/hairy-cairo/issues/100)
has two policies with the same signature. In a split payment the fee
comes out of the amount. With a surcharge the payer pays extra. Two
different failed operations can produce the same public panic word.

## Decision

Give each policy its own required claim. Check the source tree including
operand order and the original Sierra input, keeping all sparse IDs.
For every unsigned request construct a recorded returning run. Prove the
result and the returned range-check pointer for all recorded returns.
The pointer distinguishes operations with the same failure word.

## Consequences

The source sees only public data. The operation count is available on the
Sierra side. An equivalent expression in a different order can fail the
check. Ordinary checks and the three-input transfer keep their existing
meaning. The new claims end at Sierra and require no CASM artifact.
