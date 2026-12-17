# Cairo 0 parity workloads (ADR 0009, REQ-EFF-3)

The eleven workloads of [`../cairo0/`](../cairo0/README.md), rewritten so that every constant that
is an *input* (trip counts, seeds, starting values) is a `main` argument supplied by the runner at
run time. Constants that are the algorithm (the divisor 12289, the recurrence coefficients) stay.
`inputs.json` holds two input sets:

* `reference`: the constants of `../cairo0/modern/<w>.cairo`. On every arm the outputs must equal
  the Cairo 0 outputs pinned in `../cairo0/results.json` (same computation), or `make bench`
  fails.
* `alternate`: a different set. The output must differ from the reference output (the inputs
  reach the result), or `make bench` fails.

The program is compiled once and run on both sets, so its CASM cannot depend on the input values;
a compiler cannot win a row by folding `main`. This is the run-time-argument form of REQ-EFF-3's
check; REQ-EFF-3's wording (compile each kernel with two input sets, compare the CASM) applies to
kernels that take inputs through an opaque in-source boundary, which none of these use.

`make bench` writes `../results/parity-cairo0.json` (`hc-parity/v0`, `rs/hc-bench/src/parity.rs`):
per workload, the Cairo 0 reference (cheapest variant by steps) and three arms, each with
`arm / cairo0` per metric and a parity flag (every parity metric at or below Cairo 0):

| Arm | What runs |
|-----|-----------|
| `hairy-cairo` | the off-chain arm: Sierra compiled without gas, lowered by `hc-compile`; scored only where the CASM equals the oracle's byte for byte and `hc-check` accepts the certificate (its costs are then the `upstream-nogas` run's), otherwise the row says why not |
| `upstream-nogas` | the same Sierra lowered and run by upstream 2.19.6 without gas (as `cairo-run` without `--available-gas`) |
| `upstream-gas` | the contract arm: automatic `withdraw_gas`, run with 2^40 gas; `gas_share_steps` is its steps minus the no-gas steps |

Headlines: geomean of per-workload ratios per metric and arm (over rows where both sides are
non-zero), workloads at parity per arm, and total steps (not a headline).

Not covered: the Cairo 0 programs still take their inputs as compile-time constants (not
re-measured here; `make bench` reads `../cairo0/results.json`); the frontier column (ADR 0009 §5);
worst-path and failure-path costs (§7); the gas relation of a certificate (§8); the estimated
stwo cell count (uncalibrated, excluded).
