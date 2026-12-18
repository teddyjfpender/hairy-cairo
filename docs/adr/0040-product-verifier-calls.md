# 0040 Follow product guarantees across verifier calls

- Status: Accepted
- Date: 2026-12-18

## Context

Some Sierra programs write the range-check pointer and a pending
multiplication guarantee to the stack, then call a verifier function.
Other programs inline the verifier. In either form the correctness of
the producer's hinted limbs depends on the consumer's actual equations.

## Decision

Keep the deferred proof scope. Derive each consumer from the supplied
Sierra program, following the function identifier to the actual callee.
Require a single fallthrough, two distinct parameter bindings typed
`RangeCheck` and `U128MulGuarantee`, and one `RangeCheck` result. A
verifier helper must check those arguments in order, store the resulting
range-check pointer and return that pointer. Its instructions must be
certified individually, even if the rest of the program is partial.
Ordinary call checks independently bind the CASM target, stack layout,
AP change, return and frames.

Up to two intervening stack stores may preserve the exact value under
the same name. This includes a store of a live guarantee. Its value is
still available under that name after the store. An unrelated consumer
cannot use or overwrite a token that remains pending. The order of the
checks must satisfy the existing linear guarantee policy.

`VerifyBody.sound` derives the verifier's precondition from the bounds
on the original factors, then derives product validity from the actual
callee execution. It separately excludes an ill-typed continuation
inside the helper. Consequently a bad product cannot be excused by a
later type failure in the caller. The final arithmetic relation follows
for all products, including the five obligations of wide division.
No external assumption or additional certificate field is needed.

## Evidence

`tools/check_proof_scopes.py` compares the three certificate producers
and demands complete, metered kernel checking for multiplication, u256
division and u512-by-u256 division through helpers. The mutations remove
caller stores and callee checks, change the verified value, swap inputs,
replace the result type, return a different variable or consume a product
twice. Rebinding the source hash leaves the semantic checks responsible
for these refusals.
