# 0020 Replayable off-chain compiler output

- Status: Accepted
- Date: 2026-12-18

The driver, bundle format and command names are now those of [ADR 0056](0056-one-optimizer.md).

## Context

The benchmark harness could select, verify and run a chain of rewrites. A
project author also needs the final bytecode, a way to reproduce the checks
on another computer and a way to refuse partial coverage. A green optimizer
report on its own gives no link to a particular source or executable.

## Decision

The Rust driver accepts Cairo or a versioned Sierra document. The user
explicitly requests unmetered execution. For Cairo, the driver selects the
native front end by default. An independent verifier chooses the input and
front end again when replaying. A supplied Sierra file must match byte for
byte. For a Cairo project this comparison takes place after elaboration.

Both building and replaying do the following.

1. Lower the source Sierra with the Rust compiler. Check the registry
   certificate with Lean in explicit unmetered mode. Reassemble structured
   CASM when representable and compare it with the direct compiler output.
2. A [guarded integer fold](0023-guarded-integer-folds.md) is checked
   directly against the base Sierra and CASM. This replaces steps 2 and
   3 with a single `casm-fold` replay. No later optimization can move the
   fallback targets or rewrite the saved program.
   Otherwise, if the bundle contains an O1 loop conversion, lower its Sierra from
   scratch. Check this second certificate, the unchanged declarations and
   signatures and the simulation between the two actual lowerings. The
   optimizer's O1 trace supplies no evidence.
3. Check any selected O2, power and unroll transformations in that order,
   against the previous accepted instruction stream. Check that each
   stream assembles and preserves function entry statement IDs. The O2
   evidence keeps the format, loop witnesses and PC map consumed by Lean,
   excluding local paths and proposal logs. Require success and a positive
   verdict for the exact checker stage.
4. Rebuild the final CASM, including hints, and derive the manifest from the
   checked files. Verify the file set and all bytes against this result.
   Publish a new directory only after success.

The manifest records the source Sierra digest, per-lowering proof scopes,
accepted stages, executable size and SHA-256 of every other file. Digests
detect accidental corruption. The trust anchor is the verifier's independent
input. The verifier invokes no optimizer and follows no file paths or
commands supplied by the bundle.

## Consequences

The checkout's compiler and checker versions must be compatible with the
bundle. The check deliberately detects changes to registry certificates
across compiler revisions. Source elaboration, the symbolic CASM lift,
runtime contracts and the connection to the assembled artifact retain their
existing trust assumptions. An accepted rewrite can increase code size or
cost for short inputs. An ordinary CASM artifact is available when the
structured representation cannot encode a program. The optional strict
policies reject an unoptimized build or any partial lowering independently.

Only the off-chain, unmetered execution model is supported by this format.
