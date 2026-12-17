# 0004 Optimise measured cost from versioned tables, never hand weights

- Status: Accepted
- Date: 2026-12-17

## Context

Hairy (an RV64→AIR compiler) learned that optimising node or instruction counts with
hand-picked weights optimises the wrong thing. What matters for Cairo proving is trace
cells in the prover (stwo-cairo), which depend on opcode mix, memory and builtin usage.

## Decision

The optimiser's objective is the cost model of 06-cost-model: execution-measured
resources combined by a versioned cost table whose entries are each `CALIBRATED`,
`DERIVED` or `UNCALIBRATED`, with provenance. No hand weights. Uncalibrated figures are
labelled everywhere they appear.

## Consequences

- Before calibration, the optimiser can still minimise individual measured metrics
  (for example steps, range checks) but cannot claim prover-cost improvements.
- Calibration against a pinned stwo-cairo commit is on the M3 critical path.
