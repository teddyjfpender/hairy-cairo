# 0013 Specialized libfunc refinements

- Status: Proposed
- Date: 2026-12-18

## Context

The checker derives an implementation from a Sierra declaration and compares its
instructions, branches, references and hints to the artifacts. Several generic IDs
share an implementation. Examples include equality at all ten integer widths,
the zero tests of single-cell types, and matching an enum or its snapshot.
Each proof has limits on the declarations and reference forms it covers.

## Decision

Share an implementation when the Sierra values have the same representation and
the observable relation is the same. Derive constants, layouts and ranges from
Sierra. For arithmetic with an immediate operand, specialize both the precondition
and the relation by appending the constant value. Prove that appending its CASM
reference gives this value in every memory. This reuses the binary refinement,
including the multiplication equation for division.

Keep the baseline v1 claim table fixed. Extend registry-mode claims consistently
in the two compilers and the oracle. Each generic ID marked certified in
libfunc.toml must have a named Lean refinement covering its claimed forms.
Record restrictions alongside the proof. A status for an ID says that the
checker supports a proved specialization. Coverage of a program depends on the
actual specializations it uses.

## Consequences

Signed values use their Cairo field encoding. The zero and equality tests
therefore apply without premises about signed arithmetic. The constant form of
get_unspent_gas preserves the counter and returns the sum with the verifier's
amount. Builtin-token charges require additional reasoning. Zero-sized coupon
creation and consumption have cell-level proofs. Gas pricing is a separate
obligation under ADR 0012.

Run make audit-axioms and tools/check_gas.py to check the trusted base,
producer agreement and scope on the corpus. The checker continues to require
the kernel proof for a complete certificate. Missing proofs keep a certificate
partial even when its instructions match upstream exactly.
