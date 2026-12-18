# 0039 Check bounded arithmetic, delayed products and uninhabited legacy arms

- Status: Accepted
- Date: 2026-12-18

## Context

Full contract programs exercise several forms of bounded division, signed
narrowing and deferred product verification that the small corpus misses.
The legacy enum implementation can also have an arm whose payload has
no constructors. Its treatment differs from the v2 trap in ADR 0038.

## Decision

The Sierra bounds determine the division algorithm. Use exclusive upper
bounds internally. Write `R = 2^128` and `K = 2^123 + 17 · 2^64`, so
`PRIME = K · R + 1`. Require the maximum quotient to be less than `R`
and the divisor to be at most `R`.

* A divisor below `K` needs three range checks.
* When the computed quotient bound is at most `K`, the fourth check
  enforces the strict bound on the quotient.
* Otherwise reconstruct the conditional check using the ceiling square
  root of the exclusive numerator bound. Both paths constrain one factor,
  regardless of the hint's choice.

The proof bounds the product and remainder sum strictly below the field
prime. The checked field equation is then a natural-number equality.
Together with strict remainder comparison this fixes the quotient and
remainder. The proof also covers the ordinary u128 implementation.

A signed destination with nonpositive lower bound accepts nonnegative
values below its upper bound. Its downcast proof uses the input bound
on both paths. For narrowing a signed range at both ends, the two
failure arms prove underflow or overflow. The success path proves both
bounds. When the lower bound is zero the first range check consumes
the original input directly. This saves one temporary without weakening
the inequality. Constraining a `NonZero` number preserves the exact
input on either arm, so the nonzero invariant remains valid.

Inversion may postpone verification across ordinary drops, stores or
gas refunds. Each operation must be certified and neither consume nor
overwrite a pending guarantee. The checked continuation establishes the
product equalities required by the stronger relation. Both arms and
every token are mandatory, including in partial certificates.

## Empty legacy arms

Legacy `enum_match` on a zero-variant enum emits zero words and no
branches. The proof reuses the enum typing requirement that the selector
identify a valid constructor. No such index exists. Its soundness
conclusion exposes a typing obligation for the unreachable input.
This code supplies no runtime trap. Report `external_empty_enum` for
each such instance, so `--reject-external` refuses this assumption.
The checker additionally requires a single dereferenced selector.
Its origin must be either a unique certified carrier arm producing the
declared empty type or a direct function parameter of that type with no
incoming statement edges. The former path requires a certified alignment
and allows a small set of intervening bookkeeping instructions only if
certified, single-fallthrough and disjoint from the payload. Entering the
middle of that path is forbidden.

A function consisting solely of such a match has AP change zero for
upstream's accounting. Its callers still allocate the two call-frame
cells. The frame inference treats this as an accounting endpoint only.
The checked program has no return from the match. The verifier does
not establish that a foreign caller actually supplies a typed input.
The v2 proof continues to require the impossible assertion in CASM.

## Evidence

`tools/check_proof_scopes.py` compiles each new witness with all available
producers, checks agreement and complete metered evidence, then changes
bounds, range checks, arithmetic hints, token accesses and producer
markers. Replacing the uninhabited payload with a different one-cell type
while rebinding the source digest also fails.
