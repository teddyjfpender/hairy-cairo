# Benchmarks

* `programs/` — heavier programs (`<name>/program.cairo`); the conformance corpus is benchmarked
  as well, so small programs are not duplicated here.
* `cost-tables/` — versioned tables of trace cells per unit of VM resource. Every weight carries a
  `status` (`CALIBRATED` or `UNCALIBRATED`) and a `source`. `stwo-cairo-v0.json` is a placeholder:
  every weight is `UNCALIBRATED` (unit weights, not derived from any measurement).
* `results/` — scoreboards written by `make bench` (`rs/hc-bench`). File names carry the compiler,
  not the date; history lives in git.

## What is measured

For every program: run status, bytecode length (felt252 words), VM steps, memory holes and builtin
instance counts — all deterministic counts from the upstream runner — plus compile wall time
(machine dependent; it includes the upstream front end compiling corelib) and an estimated cell
count from the cost table.

**The estimated cell count is not a cell count** while `estimated_cells.calibrated` is `false`,
which is the case for every row today. Do not quote it. Calibrating `stwo-cairo-v0` against a real
stwo-cairo proving run, with provenance, is a roadmap item.

The optimiser's objective is the calibrated estimate, never instruction or node counts with
hand-picked weights.

## Reproduce

```
make setup   # once: corelib cache, cargo fetch
make bench   # writes results/oracle-2.19.6.json
```
