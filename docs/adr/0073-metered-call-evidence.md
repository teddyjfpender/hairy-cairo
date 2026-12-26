# 0073. Separate a metered call observation from a whole-class proof

- Status: Proposed
- Date: 2026-12-26

## Context

A request to verify a contract can mean several things. The compiler might preserve a
program that pays the wrong party. A trace might cover only one input. A proof might
refer to an older class that has the same selectors. A trusted operation could give
the wrong result at the edge of the field, as in [#74](https://github.com/teddyjfpender/hairy-cairo/pull/74).

## Decision

1. Keep exact class pairs and the full denominator in the
   [dispatch inventory](../../conformance/contract-coverage.json). Show the class refusal once,
   with its first wrapper, and the concrete input and output layouts at every selector.
   The inventory is reproducible without the external VM. It records no individual proof.
2. Exercise the required claim with the supplied compiled image. Bind every proof input,
   selector, function and code offset. Require a fresh comparison of structured hints and
   segmentation for whole calls. Keep separate fields for source, deployment and properties.
3. Define a named law independently of the dispatcher. Require initialization, an inhabited
   domain, progress, invariant preservation and a postcondition on every allowed witness.
   Transfer this guarantee across compiler passes only given actual preservation proofs.
4. For the local single-frame profile, replay the published syscall cells and the pointed-to
   return words against the same store as the CPU check. A failed frame discards provisional
   writes and publications. Cross-check observations against the pinned Rust runner.
5. Treat an independent interpretation of an operation as a release requirement. A theorem
   about an operation does not validate its meaning. Keep the signed and full-field trim
   controls in the normal conformance job. Review a change to the expected behaviour
   independently of the program implementing it.

## Consequences

The VM's typed wrapper statement checks nominal type trees, validated builtin ports
and the observed success or panic payload. The separate compiler checks must still
relate each body to its Sierra semantics. Their typed and outcome refusals remain visible. The application law and the trace checks can
be used separately. The unproved step is to construct a preservation and progress proof for
each wrapper and its host from the bound class pair. No test, layout match or accepted
external adapter substitutes for this step. See the [replay guide](../spec/metered-calls.md).
