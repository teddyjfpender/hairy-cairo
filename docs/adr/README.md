# Architecture decision records

One file per decision: `NNNN-kebab-title.md`, using [0000-template.md](0000-template.md).
Status is one of Proposed, Accepted, Superseded by NNNN. Accepted ADRs are not edited
except to mark them superseded.

| ADR | Title | Status |
|-----|-------|--------|
| [0001](0001-certifying-not-verified.md) | Certifying compiler, not a verified compiler | Accepted |
| [0002](0002-upstream-2-19-6-as-oracle.md) | cairo-lang 2.19.6 as a pinned dependency oracle, never vendored | Accepted |
| [0003](0003-two-implementations-cross-checked.md) | Haskell reference and Rust production, cross-checked not hand-synced | Accepted |
| [0004](0004-measured-cost-not-weights.md) | Optimise measured cost from versioned tables, never hand weights | Accepted |
| [0005](0005-lean-core-only-trusted-base.md) | Trusted Lean packages use core Lean and Std only | Accepted |
| [0006](0006-every-hint-output-constrained.md) | Every hint output must be constrained, by proof | Accepted |
| [0007](0007-sierra-to-casm-first.md) | Certify Sierra→CASM first, front end last | Accepted |
| [0008](0008-per-libfunc-data-directories.md) | One data directory per libfunc | Accepted |
| [0009](0009-cairo0-parity-north-star.md) | North star: modern Cairo at or below Cairo 0 cost | Proposed |
| [0010](0010-proof-carrying-casm-off-chain.md) | Proof-carrying CASM for off-chain targets, Sierra path kept for contracts | Proposed |
| [0011](0011-checked-quotients.md) | Checked quotients for deferred references | Proposed |
| [0012](0012-partial-checks-and-gas.md) | Check partial bodies and solve the gas wallet from local costs | Proposed |
| [0013](0013-libfunc-refinements.md) | Specialized libfunc refinements | Proposed |
| [0014](0014-affine-power.md) | Checked binary powering for field loops | Proposed |
