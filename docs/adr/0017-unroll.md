# 0017 Unrolling unmetered loops that use builtins

- Date: 2026-12-18
- Status: Accepted

## Context

A loop that accesses a fixed-size builtin record often spends a VM step
per record advancing a pointer. CASM already admits a signed offset on an
indirect operand. Several iterations can share a base pointer and use
different offsets. The loop count can be any field element. Assuming a
multiple of a block size changes the effect trace and can break termination.

## Decision

Group a small number of unmetered iterations while retaining the original
exit test after every one. On a short last block, materialise the advanced
pointer in the normal return path. The top-level zero-trip exit stays in
place. Recompute direct calls when function sizes change. Share the document
validation, function-order and relocation checks with the powering pass.

The Lean specification proves the grouping law for every fuel and sequence of
external inputs, including early returns and assertion failures. The verifier
builds a plain unrolled copy of the old body itself. It compares this to the
new code with the O2 symbolic lift and simulation check, preserving each
branch, assertion, memory access (order and address), live cell on the back
edge and return. As with O2, the lift of CASM to trees, interpretation of
builtin segments and the return-cell calling convention are trusted.
The construction of the straight-line copies and their connection to the
grouping law are part of that lift.

## Consequences

The program grows and may save no steps on very short runs. It retains all
builtin uses and does not improve their intrinsic cost. This pass is ineligible
for metered programs. We measure its bytecode, steps and short runs in the VM,
compare every result and builtin count with upstream, and test mutated record
offsets, trip tests, return paths and pointer increments.
