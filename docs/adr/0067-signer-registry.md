# 0067. Check a fixed signer registry against a release and stock calls

- Status: Proposed
- Date: 2026-12-26

## Context

An account can replace a signer and leave its packed count and quorum
unchanged. The [rotation test](../../tools/test_oz_multisig.py) also
exercises a removal that moves the last signer. An application needs
the membership flags and both directions of the index map to check
these changes.

## Decision

Extend [direct storage](0065-storage-layout.md) with single-cell
`u32` and `felt252` map paths. Check both the declared type and the
value bounds before invoking the existing field and storage libraries.
Keep custom packing and substorage outside the direct interface.

Offer an [optional profile](../reference/storage-layout.md#review-a-multisig-rotation)
for one reviewed release. Pin the source, private build edit, Sierra
and CASM identities, scenario and stock report. Compare every ordered
storage operation, event, context request, outcome and resulting
registry to the expected history.

## Consequences

Consumers can compare exact observations with a named account layout.
They must trust this source interpretation and local tools. No Lean
assumption or proof policy changes. The gate checks types and mutations
offline. Rebuilding the preset requires the external tree and its locked
dependencies. Other deployments and signer histories need separate evidence.
