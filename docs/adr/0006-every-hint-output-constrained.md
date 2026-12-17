# 0006 Every hint output must be constrained, by proof

- Status: Accepted
- Date: 2026-12-17

## Context

Hints are prover-side code; their outputs are whatever the prover writes. If a CASM
assertion never pins a hint output, a malicious prover can choose it freely. Hairy just
fixed this exact class (unread hint bits were malleable). CASM in 2.19.6 has 43 hint
variants (30 core, 7 deprecated, 2 starknet, 4 external; `cairo-lang-casm-2.19.6/src/hints/mod.rs`).

## Decision

- The spec gives hints no semantics: hint-written cells are arbitrary in the VM model.
- The soundness theorem quantifies over all prover-written values, so an unconstrained
  output makes the theorem false and the checker must reject.
- Every hint in a certificate carries `constrained_by` naming a proved lemma or glue
  rule. There is no "trusted" form.
- Forgery class F-HINT exercises this in CI.

## Consequences

- Hint-heavy libfuncs (dictionaries, u256/u512 division, secp, circuits) are the hardest
  proofs (risk R-10).
- The guarantee is semantic, not a syntactic lint, so it cannot be bypassed by unusual
  instruction patterns.
