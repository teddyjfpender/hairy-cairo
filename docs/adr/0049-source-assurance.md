# 0049 Require semantic preservation for a source-level claim

- Status: Proposed
- Date: 2026-12-18

## Context

A backend can faithfully implement Sierra containing an incorrect constant. The
[upstream equality report](https://github.com/starkware-libs/cairo/issues/10394)
and [fix](https://github.com/starkware-libs/cairo/pull/10395) illustrate why a
source expression and the selected method must remain available for checking.
[ADR 0025](0025-receipts.md) binds a lowering verdict to particular artifacts.
Its scope begins at Sierra. [ADR 0022](0022-typed-refinement.md) explains the
additional typing premises.

## Decision

Adopt the [source assurance contract](../spec/17-source-assurance.md) for any
claim that an artifact implements its Cairo source. Fix the domain, semantics
and observable behavior on the verifier side. Require legal input, preservation
in both directions, honest progress, absence of stuck honest runs, and exact
composition across all stages. The check for a constant must establish static
permission separately from its value. A missing proof blocks the stronger
claim. Keep compatibility evidence separate.

The Lean library contains a general translation contract, a proof of the
publication decision given verified readers, and an executable validator
for resolved, closed comparisons. The model makes the choice of method an
explicit input. The compiler cannot supply that choice as evidence of its
own correctness. Run `make audit-axioms test-lean test-source` for the library
and its positive and negative controls.

## Consequences

Existing certificate formats, commands and publication scopes retain their
meanings. This decision adds no source receipt. The stronger designation stays
unavailable until the verifier can bind the original files, independently
validate elaboration and replay every remaining step under reviewed semantics.
A target may still qualify for a more limited, explicitly named backend claim.
The new modules count toward the trusted Lean inventory. Any change to the
source model, assumptions or admitted domain requires independent review.
