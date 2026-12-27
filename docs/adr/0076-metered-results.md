# 0076. Check exact Sierra outcomes of the metered empty-return wrapper

- Status: Proposed
- Date: 2026-12-26

## Context

The dispatch ABI identifies calldata and the result, but does not prove
that a function returns a value of that shape. The original minimal
contract allocates on success as well as on panic. Its successful result
has an empty span with equal pointers. The error arm has one cell. Raw
uniqueness fails even for a helper at a fixed input in a fixed context.

## Decision

Check this profile through the existing all-functions outcome criterion.
Match the original nominal declarations, helper signatures, argument
order, all statements and gas constants. Require complete lowering as
before. The parameter domain includes every gas counter obtained after
charging 10,000 from a funded u64 budget. Calldata endpoints can be any
field cells. The body only compares them. Prove the raw results in both
directions for every Sierra context and every allocation address.

Keep the stronger raw determinism criterion intact. Keep the System
pointer linear and unchanged in the empty-return wrapper. Reject a
different program unless it has its own proof. Preserve the separate
whole-class and VM claims and the original three-check release rule.

## Consequences

The [minimal example](../spec/metered-calls.md#exact-metered-return-family)
earns `typed-family`. This implies no machine execution, in-bounds memory
allocation, panic contents or deployment. A separate theorem for a
machine run uses checked append placement and a nonwrapping span to
preserve input cells under heap extension and give the exact decoded
result. A stateful call additionally needs the handler's System record.
Even the funded getter cannot return in an empty heap. A proof under
these premises must remain distinguishable from totality in every
context.
