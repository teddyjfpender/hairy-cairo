# 0014 Checked binary powering for field loops

- Status: Accepted
- Date: 2026-12-18

## Context

Some pure loops advance a vector by a fixed affine transformation. Their iteration count is
a runtime field element tested for zero and adjusted by one. The O2 checker relates programs
at every iteration, so it cannot justify replacing many iterations by one matrix product.

## Decision

For unmetered code, try a binary powering pass after ordinary loop optimisation. Require
a single field-valued state transition, a unit counter stride, and no intermediate
observable effects. The checked program keeps both exits and the original zero test.
The checker must recover the transformation from the old instructions, check the new
initialisation, square and conditional application against it and check relocation.

The quotient and bit provided by a division hint must be constrained for the entire
field. A decomposition modulo the field alone would let the prover add a multiple of
the modulus to the trip count. Limit the number of digits and compare the high
digit and lower bits with the field modulus. Keep the proof of this bound and the
binary iteration law in the Lean specification. Document the lift from concrete
instructions to that model as part of the checker trust boundary.

`hc-check casm-power` takes Sierra, input and output `o2-casm/v0` documents and
the witness. All cell and double-dereference offsets in this IR must fit the
signed 16-bit CASM representation. The verifier checks the order of functions,
entry metadata, return widths, direct-call relocation and the code of each
unchanged function. It permits explicit dead slots in the initial frame only
when the old body and both return paths never read them. It checks the new
frame for reads of unassigned cells, including operands that would cancel in
the symbolic algebra. A program containing `GasBuiltin` is ineligible.

The verifier relies on the supplied old document being the valid lowering of
the supplied Sierra with the indicated function boundaries. As for the O2
checker, execution respects the return-cell ABI and distinct memory segments.
The proofs cover the digit and iteration laws and algebraic identities. The
decoder, the interpretation of the instruction template and the correspondence
between these laws and the VM remain part of the trusted lift.

## Consequences

Report bytecode growth and short runs alongside longer runs. This optimisation changes
the step count and the allocation pointer of a loop with an already variable frame.
Metered code, loops with external effects and cases outside the checked shapes retain
their previous implementation. Keep independent VM execution and certificate mutation
tests alongside the algebraic checks.
