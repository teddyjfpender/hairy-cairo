# 0050 Judge both compilers against an independent executable specification

- Status: Proposed
- Date: 2026-12-19
- Extends [0049](0049-source-assurance.md) and [0046](0046-lean-trust-budget.md)

## Context

A reference compiler and a replacement can emit the same incorrect program.
Complete backend acceptance can correctly describe both translations while
missing a source error. It also leaves machine premises and the possibility
of a primitive precondition failure. [Chapter 18](../spec/18-independent-assurance.md)
gives an executable example and a reproduction procedure.

## Decision

1. Fix the version, input domain, observable behavior, static rules and
   execution assumptions in a verifier-owned specification. Start with
   mathematical definitions that have no compiler or generated table
   dependencies. Separately review the interpretation of protocol inputs.
2. Validate each artifact against that same specification. A reference
   output establishes an observation about a release. Only a proof of
   preservation authorizes a semantic claim. Use both reflection for
   arbitrary witnesses and constructive realization of source outcomes.
3. Keep partial evidence, conditional backend receipts, automatic typing,
   concrete execution and the closed source check distinct. All additional
   receipt formats carry `production: false`. A closed source receipt records
   the absence of any compatibility decision or provenance attestation.
   Reject missing stages, weaker substitutes and unknown features.
4. Require an explicit policy decision for compatibility. Keep the legacy
   snapshot divergence separate from mathematical evaluation. Require a
   new resource proof before classifying any repriced compilation.
5. Make mutation tests, typed coverage counts and replay of model traces
   part of normal checks. Fix an optimization submission's specification,
   baselines, tests, workloads, tools and scoring rules outside the
   producer's control. Measure only after all semantic checks pass.
6. Keep production promotion closed until independent review, coverage,
   host and execution assumptions, resource evidence and publication
   bindings satisfy [the release obligations](../spec/17-source-assurance.md#178-implementation-order-and-exit-criteria).
   Do not expand the set of production rewrites under weaker checks.
7. Use [cairo-vm-lean](../spec/cairo-vm-lean.md) as a separate conformance
   process. Its execution adapter and proof run under the external pins.
   Only untrusted trace data enters the local checker. Neither trusted
   package imports that process, its proofs or its Mathlib dependencies.

## Consequences

The narrow closed fragment can reject a shared wrong answer even with
two complete backend proofs and real executions. A rejection outside the
fragment is a coverage gap. Existing conditional receipts retain their
meaning. Canonical Sierra integers and unambiguous constructors are now
required so the readers cannot assign different values to the same input.
The executable models, proof code and decoders count towards the existing
trusted-source budget. Neither a successful bounded simulation nor a
passing regression supplies an independent semantic review.
