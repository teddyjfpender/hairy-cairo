# Benchmarks

* [Contract ecosystem](ecosystem/README.md) covers versioned OpenZeppelin, Vesu and Provable Games inputs, matching refusals, proof receipts and paired backend timings.

* [New operations](operations/README.md) measures an operation that is not part of Cairo on recorded contract calls.

* `programs/` — heavier programs (`<name>/program.cairo`, `fn main()` without arguments); the
  conformance corpus is benchmarked as well, so small programs are not duplicated here.
* `cost-tables/` — versioned tables of trace cells per unit of VM resource. Every weight carries a
  `status` (`CALIBRATED` or `UNCALIBRATED`) and a `source`. `stwo-cairo-v0.json` is a placeholder:
  every weight is `UNCALIBRATED` (unit weights, not derived from any measurement).
* `parity/` — the Cairo 0 workloads with run-time inputs, scored against `cairo0/results.json`
  by `make bench` into `results/parity-cairo0.json` (ADR 0009; see `parity/README.md`).
* `front/` — a Cairo program for the search over front-end versions, and `versions.json`, the result of
  `tools/check_versions.py --all` on it, the corpus and the O1 workloads
  ([ADR 0059](../docs/adr/0059-front-versions.md)).
* `results/` — scoreboards written by `make bench` (`rs/hc-bench`). File names carry the compiler,
  not the date; history lives in git. `baseline-upstream-2.22.0.json` is the upstream baseline.
  Its compile times were taken on a loaded machine, so compare only its step, hole, builtin and
  code size counts.

| Program | Stresses |
|---------|----------|
| `bubble_sort` | arrays, loops, comparisons |
| `dict_heavy` | 400 Felt252Dict updates over 32 keys and the squash (segment arena) |
| `ec_scalar_chain` | 20 scalar multiplications, ec_op builtin |
| `fib_iterative` | felt252 arithmetic, loops, gas withdrawal |
| `fib_u128` | 300 u128 Fibonacci steps mod a prime: overflow and range checks |
| `pedersen_chain` | pedersen builtin |
| `poseidon_chain` | poseidon builtin |
| `sha256_block` | sha256 of 16 blocks via the `sha256_process_block` syscall |
| `u256_mulmod` | u256 limbs, wide multiplication, range checks |
| `u512_divmod_chain` | 40 rounds of u256 → u512 multiply and u512 / u256 division |

## The scoreboard (`hc-scoreboard/v0`)

`make bench` runs `hc-bench --programs bench/programs --programs conformance/corpus
--cost-table bench/cost-tables/stwo-cairo-v0.json --out bench/results/baseline-upstream-2.22.0.json
--repeat 5 --parity bench/parity --cairo0 bench/cairo0/results.json --parity-out
bench/results/parity-cairo0.json --checker checker/.lake/build/bin/hc-check` (the parity part is
described in `parity/README.md`). For every program (row) it records:

| Field | Meaning | Deterministic? |
|-------|---------|----------------|
| `status` | `success` or `panic` | yes |
| `sierra_sha256`, `casm_sha256` | digests of the compiled artifacts (equal to the corpus pins for corpus programs) | yes |
| `metrics.steps` | VM steps of `main`, excluding the runner's entry header and footer | yes |
| `metrics.memory_holes` | cells allocated but never written | yes |
| `metrics.range_check`, `metrics.range_check96` | range-check builtin instances | yes |
| `metrics.builtins` | every builtin's instance count, by runner name | yes |
| `metrics.bytecode_len` | program length in felt252 words (instructions, immediates, constants) | yes |
| `metrics.estimated_cells` | cost-table estimate with `calibrated`, `uncalibrated_entries`, `unpriced_builtins` | yes, but **not a cell count** while `calibrated` is false |
| `compile.cairo_to_sierra`, `compile.sierra_to_casm` | median wall time in µs over `n` runs | no: machine dependent |

`totals` sums every metric per group (`bench/programs`, `conformance/corpus`) and over `all`,
and sums the per-program compile medians. `provenance` records the exact command, the git
commit and whether the tree was dirty, OS, architecture and CPU.

Each compilation is repeated and must be byte-identical across repetitions (the harness fails
otherwise), so the counts are reproducible; the timings are not, and re-running `make bench`
rewrites them.

## Honesty notes

* **The estimated cell count is not a cell count** while `estimated_cells.calibrated` is
  `false`, which is the case for every row today. Do not quote it. Calibrating
  `stwo-cairo-v0` against a real stwo-cairo proving run, with provenance, is a roadmap item.
* **Syscall work is not in `steps`.** `sha256_block`, `keccak_u256` and `sha256_words` call
  syscalls that the oracle runner's Starknet context executes outside the VM; their step counts
  cover only the Cairo code around the syscalls. Proving cost for those is UNMEASURED.
* `cairo_to_sierra` time includes compiling corelib; `sierra_to_casm` is the stage hairy-cairo
  replaces first.
* The optimiser's objective is the calibrated estimate, never instruction or node counts with
  hand-picked weights.

## Reproduce

```
make setup   # once: corelib cache, cargo fetch
make bench   # writes results/baseline-upstream-2.22.0.json
```
