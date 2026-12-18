# 0011 Checked quotients for deferred references

- Status: Proposed
- Date: 2026-12-18

## Context

In `conformance/corpus/dict_entries` a squashed dictionary becomes an array of
three-cell entries. Sierra defers division of the pointer difference by three
until `store_temp<u32>`. The pinned compiler stores the quotient by asserting
`difference = [ap] * 3`. The old reference semantics had no value for division.

## Decision

Keep the v1 wire format and give division a partial meaning in
`Refine/Reference.lean`. Compute an inverse candidate by modular exponentiation
and check the product with the divisor equals one. Require the inverse check to
succeed for a quotient to have a value. Statically reject zero immediate
divisors including multiples of the field modulus.

For both temporary and local stores prove that the cell constrained by an
inverse multiplication assertion has exactly the input reference's value.
Use the existing evaluated-input premise of the refinement theorem. No extra
axioms, primality hypotheses or trusted hints are needed. Changes extending
this mechanism to other libfuncs must prove their typing preconditions.

## Consequences

The model now handles deferred quotients in stores. A malformed dynamic input
with no inverse cannot be a defined reference. An upstream operation producing
a deferred quotient still needs its own proof before it can be claimed.
The certificate for `dict_entries` remains partial. Run `make audit-axioms`
and `make conform` to check the proof and the test against pinned CASM.
