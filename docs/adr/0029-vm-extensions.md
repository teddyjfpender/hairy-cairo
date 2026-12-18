# 0029 Model packed QM31 and BLAKE2s instructions

- Status: Proposed
- Date: 2026-12-18

## Context

The bytecode codec already encodes and decodes four opcode extensions.
The original VM relation admits only Stone instructions. A complete
refinement of code using another extension would therefore have no run
through that instruction. A certificate for such a region needs an
actual VM step first.

## Decision

Use the instruction flags and operand order of the pinned
`cairo-vm 3.2.0`, from `vm/decoding/decoder.rs`, `typed_operations.rs`
and `vm/vm_core.rs`. Leave the public encoding and the original Stone
equations intact. Extend the assembly syntax, validity checks and the
proof from loaded words to assembly semantics. Keep the existing
relocated write-once memory model. It does not express segment identity,
allocation freshness, execution of hints or VM error diagnostics.

A QM31 assertion uses four reduced residues below 2^31 − 1 at strides of
36 bits. The opcode permits addition and multiplication. Subtraction
and division reverse an assertion. The arithmetic tower uses i² = −1
and u² = 2 + i as in `starknet-types-core 0.2.4` and
`lambdaworks-math 0.13.0`.

A BLAKE2s instruction reads eight state words, sixteen message words and
a 32-bit byte counter. The pointer at AP must lead to eight output words
of ten compression rounds. The finalization opcode sets the final-block
mask. Word width, state transition and the mask are part of the step.
No assumption of collision resistance or correctness of a hash hint
is involved.

## Evidence and limits

The test program in `tools/check_vm_operations.lean` compares four
messages with independent BLAKE2s digests, including two messages
crossing a block boundary. It checks packed arithmetic with negative
and reduced coefficients, the two defining square identities and
selected real opcode words. These tests are outside the trust base.
`Instr.sem_of_step` proves the connection between the decoded words
and the assembly-level effect. Conformance with the upstream VM
remains a modeling obligation.

## Base field

The checked primality certificate tests all integers from 2 to 65,537
with a balanced tree. At least one factor in a nontrivial factorization
of 2^31 − 1 would be in this range. The cancellation and permutation
argument in `Refine.Fermat` now serves both the Cairo and Mersenne
moduli. Both uses prove cancellation for their own modulus.
