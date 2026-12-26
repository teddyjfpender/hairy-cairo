# 0074. Require a proof of the selected metered call

- Status: Proposed
- Date: 2026-12-26

## Context

The meter, storage key and step bound are part of the behavior of an entry point.
A trace fixes one input and one choice of private memory. An accepted class
requires results for every entry and for their composition. A getter can have
a useful theorem while the constructor and updates still lack one.

## Decision

1. Preserve the optional trusted prover protocol and the default lowering checks.
   A separate opt-in adapter regenerates the compiler projection, rebuilds a
   pinned VM source closure and checks an instance in Lean. Compare every word,
   dispatch row and system site to the theorem target by definitional equality.
   Check the complete nominal wrapper table in Lean. Audit the assumptions of
   the specialized theorems. A recorded receipt can only serve as a regression.
2. Allow an explicit entry request with a canonical kind and selector and a supplied
   image. Require the full comparison, an accepted row that offers a theorem and
   states its domain, and a clean prover exit even for a partial class. Reject
   refusals without validated input digests and dispatch. Retain global and entry
   premises. A whole-class claim still needs every entry and a joint verdict.
3. Keep external proof tooling, input translation and host semantics visible as
   assumptions. External calls and the conditional lowering theorem have different
   scopes. Claim neither source coverage nor typed Sierra refinement from this path.
   The release gate still requires all three claims on every original class.

## Consequences

Fresh proof checks cost a local Lean build. The adapter is useful for the
[pinned classes](../spec/metered-calls.md#require-a-call-proof) only. Another image
needs its own proof, input domain and independent review of the external assumptions.
