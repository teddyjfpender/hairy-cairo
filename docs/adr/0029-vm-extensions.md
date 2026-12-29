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

The checked primality certificate is a residue of order 151 · 331
modulo 2^31 − 1. The order is the same modulo each divisor above 1, so
such a divisor is larger than the square root of 2^31 − 1, and a
nontrivial factorization is impossible. The cancellation and permutation
argument in `Refine.Fermat` now serves both the Cairo and Mersenne
moduli. Both uses prove cancellation for their own modulus.

## Refinement of M31 and QM31

The Sierra arithmetic relation requires a reduced encoding of each
input. An M31 input must also lie in the base field. Division takes a
nonzero denominator. The proof of uniqueness for reversed multiplication
uses a multiplicative inverse derived from conjugation. The two norm
tests reduce to the nonsquareness of −1 and 5 modulo 2^31 − 1.
Euler tests on the base field discharge both obligations in the kernel.

Packing constructs the radix-2^36 representation. Unpacking uses the
four individual range checks and the upper bound on their sum to show
each proposed digit is below 2^36. The arithmetic then fits below the
Cairo prime. Uniqueness of the digit decomposition recovers the stricter
2^31 − 1 bound from the input. The argument uses no assumption about
the three division hints. The hostile cases in check_proof_scopes.py
also try changed opcodes, operands, radices, bounds, hints and outputs.

## Refinement of BLAKE2s

The four BLAKE2s relations require only the shape of the three input
arguments. In particular they do not assume that the message contains
16 valid words. The extended opcode establishes this for every run
through the instruction, including the two guarantee-consuming variants.
The output address depends on the allocation hint. Two successful
allocations for the same inputs produce identical eight-word contents,
as proved by Blake2s.same_contents. The allocation scope leaves address
choice, non-nullness and freshness external. In the tests, changing any
operand, the final-block flag, the AP update, the allocation size or its
destination, or the output pointer causes rejection.
