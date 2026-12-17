# 0001 Certifying compiler, not a verified compiler

- Status: Accepted
- Date: 2026-12-17

## Context

A verified compiler (CompCert style) proves the compiler itself correct. For Cairo, that
would mean formalising and proving the whole of a compiler that upstream changes every
release, in two implementations. Upstream's Sierra→CASM path alone spans several crates
(10,444 non-test lines in cairo-lang-sierra-to-casm 2.19.6; see 02-trust-base §2.3).

A certifying compiler emits, with each output, evidence that a small trusted checker
validates. Only the checker needs a proof.

## Decision

hairy-cairo is a certifying compiler. Each certified stage emits a certificate in a
documented, versioned format; `hc-check` (Lean, `checker/`) validates it against
`HairyCairoSpec`, and `check_sound` is proved. The compilers are untrusted.

## Consequences

- Two producers (Haskell, Rust) and the optimiser can change freely without re-proving
  anything, as long as their outputs are accepted.
- A compiler bug becomes a rejection, not a miscompile, on certified stages.
- Completeness is not guaranteed: a correct output with a bad certificate is rejected.
- We must design certificate formats carefully; they are now an interface (format
  changes require an ADR).
