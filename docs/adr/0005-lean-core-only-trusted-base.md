# 0005 Trusted Lean packages use core Lean and Std only

- Status: Accepted
- Date: 2026-12-17

## Context

The trusted base should be small and quick to build. Mathlib is large and moves fast.
The arithmetic we need (Stark-prime field, bounded integers, bit layouts) is within reach
of core Lean and Std. Installed Lean is 4.37.1 (`lean --version`); the read-only
cairo-vm-lean repositories pin 4.23.0-rc2 and use Mathlib.

## Decision

`spec/` and `checker/` depend only on Lean core and Std, with `lean-toolchain` pinned to
`leanprover/lean4:v4.37.1`. Any proof that genuinely needs Mathlib lives in a separate
non-trusted `spec-extras/` package that `checker/` never imports, introduced by ADR.

## Consequences

- Faster builds and a smaller audit surface for the checker.
- Some lemmas must be proved locally; we accept that cost (risk R-13).
- Code from cairo-vm-lean cannot be imported directly; ideas are re-derived.
