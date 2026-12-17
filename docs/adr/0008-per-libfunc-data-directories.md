# 0008 One data directory per libfunc

- Status: Accepted
- Date: 2026-12-17

## Context

Per-libfunc facts (signature, upstream source, allowed-list membership, status, proof
module, measured cost, lower bound) are needed by both producers, the checker's proof
inventory, the benchmark harness and humans. Scattering them across code duplicates them.

## Decision

`libfuncs/<generic_id>/` holds `libfunc.toml`, `cost.json` and `lower_bound.json` (11 §11.2).
Directories are generated from `hc-oracle libfuncs`; content is data only. Variants and
fusions (M3) are proposed as `variants/` under the same directory, subject to a later ADR.

## Consequences

- One place to see the state of any libfunc; status reports are computed from it.
- Lints can check consistency (status `certified` or `improved` requires a `lean_module`; DEP-4).
