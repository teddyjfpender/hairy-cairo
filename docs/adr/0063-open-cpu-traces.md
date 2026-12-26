# 0063. Compare the CPU observations of an open execution

- Status: Proposed
- Date: 2026-12-25

## Context

The checker replays a total memory. A segmented VM can leave a hole when
a branch advances AP without writing. Filling that hole with zero loses
the distinction between an untouched cell and a cell containing zero.
Comparing only the returned values misses changes to registers or
intermediate cells. Comparing the whole memory would also compare the
choice of padding in the execution witness.

## Decision

Keep the existing witness and file digests. On request, project an
accepted open execution onto its ordered pre-step rows and the exact
cells used by those steps. Preserve the terminal registers separately.
Compare the complete typed projection with a supplied expectation.
Check the original execution independently of the expectation.

[The Lean proof](../../checker/HairyCairoChecker/SierraCasm/ExecutionTrace.lean)
relates operand addresses to the CASM access relation. It shows the same
sequence of steps can run with only those cells present.
[The comparison](../../checker/HairyCairoChecker/SierraCasm/TraceReceipt.lean)
also gives that result for a matching peer table.

## Consequences

An implementation can report the first differing row or touched value
after relocation. The [wire format](../spec/automatic-typing.md#compare-the-touched-cpu-cells)
preserves zero values and the length of the original image. Two executions
may have equal projections and different digests.

Consumers still need the full image to check code loading, the frame and
builtin obligations. The projection cannot attest how a VM allocated
segments, populated other cells or produced its hints.
