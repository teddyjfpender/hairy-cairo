# 0071. Share the public transfer statement across Lean versions

- Status: Proposed
- Date: 2026-12-26

## Context

A user of [the Scarb input proof](0070-stock-transfer.md) also checks
the VM. The projects pin different Lean versions. They cannot import
each other's compiled modules. Comparing a few returned words leaves the
user to compare the statements about every other input.

## Decision

Use one [public statement](../../checker/HairyCairoChecker/SourceSierra/Transfer/Public.lean)
that imports only `Init`. Keep every cell of a return or panic in order.
Each implementation must prove that its own execution relation yields
exactly the natural-number result, in both directions. The source and
Sierra proofs use the actual parsed program and the recorded memory rule.
Keep the earlier receipts and their policies unchanged.

## Consequences

Consumers can compare the statement's bytes and check the two proofs
independently. A match does not join two Lean environments into a single
kernel proof. Each consumer must check its own artifact, limits and
projection to public observations.
