# 0003 Haskell reference and Rust production, cross-checked not hand-synced

- Status: Accepted
- Date: 2026-12-17

## Context

Haskell is the better language for exploring rewrite systems, IRs and optimisers; Rust
is where Cairo users and tooling are (Scarb, language server, upstream crates). Keeping
two compilers in sync by hand is a known maintenance trap.

## Decision

Two implementations with fixed roles (08-two-implementations). They must produce
byte-identical CASM, hints and certificates on the corpus and on generated programs.
Knowledge is shared through Lean definitions, `libfuncs/` data, rewrite-rule files and
cost tables; code is not ported line by line. Neither implementation is authoritative:
the Lean spec decides correctness, the oracle compatibility, the scoreboard quality.

## Consequences

- Independent producers catch "sound but wrong" outputs that a checker alone cannot.
- Maintenance cost is real; we measure porting effort and revisit at M3 (risk R-05).
