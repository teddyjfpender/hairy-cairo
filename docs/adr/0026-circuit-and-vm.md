# 0026 Prove circuit constraints and isolate VM extensions

- Status: Proposed
- Date: 2026-12-18

## Context

The pinned Cairo compiler exposes both versions of the circuit comparison
libfunc. Their names suggest strict inequality. The final instructions
differ at equality. RangeCheck96 also has a different width and segment
from the VM model's existing RangeCheck128 premise. Combining these
differences into a single comparison theorem would be unsound.

## Decision

Use separate relations for v1 and v2. Reconstruct the concrete instructions
and piecewise AP movement at each supported width. Require the declaration
to select a valid width before a producer advertises a refinement.

| Operation | Consequence of a successful run | Additional premises |
| --- | --- | --- |
| v1 comparison step | The two high limbs are equal and the shorter token is returned, or the nonzero difference is returned | The returned token still needs verification |
| v1 single limb | The returned token is the field difference y − x | This may be zero |
| u96 verification | The actual range-check cell holds the supplied difference and the pointer advances by one | The RangeCheck96 segment enforces its bound |
| v2 comparison | The first unequal pair writes its difference to RangeCheck96. Equal inputs are impossible | To infer strict inequality the input limbs and the recorded difference must fit in 96 bits |

Circuit.Checked.le follows the actual v1 branch results through the last
verification. A zero difference is bounded, so the mathematical consequence
for well-formed limbs is x ≤ y. A v1 step alone carries the scope
comparison_token. The verifier does not treat the returned obligation
as a consumed one. Circuit.Strict.lt proves x < y for a v2 run under the
corresponding bounds. Circuit.Strict.no_equal needs no range-check premise.
The theorem Circuit.equal_boundary builds a complete four-limb v1 witness
and excludes v2 for the same pair and the same valid RangeCheck96 segment.

Circuit.Record96 uses the original base and the encoded offset in natural
address space. Circuit.Contract96 states the external segment premise at
that pointer. The scope external_rc96 distinguishes this premise from
range_check. Their segment contents are never inferred from a hint.

## Verification

Flow.branch compares the concrete bytes and end addresses of two paths
through a shared block. The v2 paths branch into a series of one-cell writes
after an impossible assertion. The proof derives the executed step count
and AP change for each path. A jump into a shifted block cannot use a proof
for the original block.

The direct Sierra fixture limbs.sierra exercises v2 widths one through four.
The checker must accept a complete certificate at all widths. Negative
controls change the equality assertion, jump destination, selected
difference and RC96 offset. Separate tests change the v1 high limbs,
lower token, subtraction order and range-check pointer. All three producers
are compared with the pinned 2.19.6 output.

## Reconstruct the gate graph and descriptor

The checker reads the graph from the circuit type and its tuple of output
types. The tuple is recognized by the numeric user type ID. Debug names
cannot change the graph. Postorder traversal visits the rightmost root
and operand first. The stack has a bound of one visit per root plus at
most three additional frames per declared type. An active gate cannot
be reentered. Completed subgraphs are shared and inputs must be numbered
from zero without gaps or duplicates.

The first value occupies four cells and contains one. Raw inputs precede
their reduced copies. Every addition, subtraction, multiplication and
inverse has an independently computed triple of offsets. Subtraction
orders the operands so the builtin can check the result by addition.
Inversion uses a product whose output is the first slot.

Each descriptor is loaded after the ordinary constant segments in
declaration order. The checker reconstructs both the segment RET and all
payload words. The local proof follows the actual CALL and RET, then
recovers the two pointers and counts. The kernel checks the helper
placement and loaded words. The glue checks the full data suffix,
including unused descriptor declarations, for complete certificates.

## Separate arithmetic from the host evaluator

The code writes one, the supplied modulus, the values pointer and the
descriptor fields at the actual addresses. It reads the seventh MulMod
cell as the count of executed gates. This count, the two output pointers,
both branch payloads and the exact EvalCircuit hint arguments are checked.
The scope external_circuit identifies an explicit reliance on the
RangeCheck96, AddMod and MulMod segments for the arithmetic interpretation.

Circuit.evaluated composes a successful run with a verified descriptor.
Given the modular builtin contracts, valid limb bounds, a modulus above
one and a bounded descriptor segment, every gate in the reconstructed
tables satisfies its modular equation on the actual contents of the
values buffer. The theorem establishes the equations. Additional bounds
are needed to distinguish canonical residues from congruent values.

A count mismatch emits a token. The failure verifier checks the three
offsets at that index, writes four zero limbs, constrains an extra MulMod
instance and two more range cells, and reads back the actual nullifier.
Even if the allocation hint chooses a different segment, the three cells
in that segment must describe the same product.

Circuit.failed_gate combines these relations with a strict comparison of
the nullifier token. The failed index lies inside the declared table. The
input multiplied by a positive value below the modulus is congruent to
zero. Associativity then excludes any modular inverse of the input.
Without a strict check, the nullifier might equal the modulus. Complete
v1 certificates therefore report the comparison_token scope and retain
the weaker, local interpretation. The theorem about non-invertibility
requires the strict premise.

The negative controls mutate gate declarations, each descriptor word,
the data buffer, the arithmetic and failure records, branch destinations,
hint operands and returned tokens. They check malformed graphs with an
empty verifier table bound to the changed graph, so layout checking must
reject the mutation independently of the metadata hash.
