# O1 parity pilot: loop-native back edges and range facts on Sierra

**History.** This page records the original pilot on Cairo 2.19.6, which is no longer supported. The current [comparison
board](../board/README.md) measures the 2.22.0 runner and includes an
independently checked path.

`hs/hc-opt` (executable `hc-opt`) rewrites upstream's Sierra and hands the result to the
**unmodified** upstream 2.19.6 Sierra->CASM compiler and VM (path S, ADR 0010). It implements
two rule families from [07-optimiser.addendum](../../docs/spec/07-optimiser.addendum.md):

* **O1-LOOP** (A.6, path S). A self tail call (upstream's lowering of every Cairo loop) becomes a
  backward `jump` to a header in the same frame. Per iteration this removes `call`, `ret`, the
  re-push of invariant arguments and the frame set-up. Modes: `stores` (non-invariant arguments
  stored once before the header) and `peel` (first iteration peeled: no entry steps, more bytecode).
* **O1-RANGE** (A.2/A.4). Interval facts, interprocedural over call sites (entry points stay
  opaque), are carried as Sierra `BoundedInt` types that upstream's type checker re-checks. They
  remove `downcast`s, overflow checks of `uN_overflowing_add/sub` and the `u128` multiplication
  overflow idiom where the bounds prove the check cannot fail.

Each rewrite writes an obligation into a `hc-cert/sierra-opt/v0` certificate
([04-certificates.o1-addendum](../../docs/spec/04-certificates.o1-addendum.md)). **No checker
exists for it: every certificate is `UNCHECKED` and nothing here is certified.** The outputs are
*tested*. `run.py` aborts unless every variant matches the unoptimised program's status and
values on every workload, at the scoreboard input and at the differential inputs (zero-trip,
one-trip, a panic path for div12289), and in the metered arm.

## Setup

* **Inputs are runtime arguments** (ADR 0009 decision 3). `main(n)` takes the trip count;
  Cairo 0 reads it from `program_input` in a hint. This is why the upstream baselines are
  higher than in `bench/cairo0` (for example felt_loop 8011 steps here against 7003 with the
  constant input there) and why the Cairo 0 references re-check what they previously elided on
  literal bounds (u128_checked, div12289).
* **Unmetered** (no gas, off-chain executable mode) on the scoreboard. A metered arm follows.
* Arms: **upstream** = cairo-lang `=2.19.6` (`runner/`, since moved to 2.22.0). **fork** = starknet-innovation/cairo
  `953a81ec1` (2.22.0), same runner source built against the fork (`runner/fork/`).
  **o1\*** = `hc-opt` on upstream's Sierra, then upstream. **Cairo 0** = cairo-lang 0.14.0.1,
  the strongest non-unrolled variant per workload from `bench/cairo0` and
  `docs/research/cairo0-gap/c0-stronger`, with the trip count made opaque (`cairo0/`, headers
  explain each change).
* Steps include `main`'s own `ret` on both sides, as in `bench/cairo0`.

## Results

Command: `python3 -I bench/o1/run.py` (exit 0; about 12 s once everything is built). Full data,
with the command that produced every figure, is in `results.json`.

Cells are steps / range checks / memory holes / bytecode length (n = scoreboard input).
"o1" = `--range on --loop stores`.

| workload (n) | Cairo 0 best | upstream | fork | o1 (loop+range) | o1 / Cairo 0 | o1 / upstream | o1 / fork |
|---|---:|---:|---:|---:|---:|---:|---:|
| felt_loop (1000) | 4016 / 0 / 0 / 33 | 8011 / 0 / 1 / 24 | 8011 / 0 / 1 / 24 | 6013 / 0 / 1 / 24 | 1.497 | 0.751 | 0.751 |
| fib (1000) | 3017 / 0 / 0 / 33 | 8023 / 1 / 1 / 49 | 8023 / 1 / 1 / 49 | 7027 / 1 / 1 / 52 | 2.329 | 0.876 | 0.876 |
| recurrence (256) | 3858 / 768 / 2 / 45 | 6406 / 1276 / 1 / 152 | 5896 / 1276 / 1 / 150 | 4625 / 766 / 1 / 112 | 1.199 | 0.722 | 0.784 |
| u128_checked (300) | 11419 / 1800 / 0 / 79 | 20124 / 4201 / 2701 / 272 | 12624 / 1501 / 2701 / 222 | 12628 / 1501 / 2701 / 231 | 1.106 | 0.628 | 1.0 |
| div12289 (256) | 9499 / 1792 / 2 / 83 | 10768 / 1791 / 1 / 261 | 10256 / 1791 / 1 / 259 | 10518 / 1791 / 1 / 265 | 1.107 | 0.977 | 1.026 |
| pedersen_chain (64) | 468 / 0 / 0 / 43 | 654 / 0 / 1 / 29 | 654 / 0 / 1 / 29 | 529 / 0 / 1 / 30 | 1.13 | 0.809 | 0.809 |
| poseidon_chain (64) | 534 / 0 / 0 / 48 | 782 / 0 / 1 / 32 | 782 / 0 / 1 / 32 | 657 / 0 / 1 / 33 | 1.23 | 0.84 | 0.84 |

Step ratio against the best Cairo 0 variant, all hc-opt variants (`o1_loop` = loop only,
`o1_range` = range only, `o1_peel` = both, peel mode):

| steps ratio vs Cairo 0 | upstream | fork | o1_loop | o1_range | o1 | o1_peel |
|---|---:|---:|---:|---:|---:|---:|
| felt_loop | 1.995 | 1.995 | 1.497 | 1.995 | 1.497 | 1.497 |
| fib | 2.659 | 2.659 | 2.329 | 2.659 | 2.329 | 2.328 |
| recurrence | 1.66 | 1.528 | 1.595 | 1.264 | 1.199 | 1.198 |
| u128_checked | 1.762 | 1.106 | 1.736 | 1.132 | 1.106 | 1.106 |
| div12289 | 1.134 | 1.08 | 1.107 | 1.134 | 1.107 | 1.107 |
| pedersen_chain | 1.397 | 1.397 | 1.13 | 1.397 | 1.13 | 1.124 |
| poseidon_chain | 1.464 | 1.464 | 1.23 | 1.464 | 1.23 | 1.225 |
| **geomean** | **1.668** | **1.532** | **1.47** | **1.506** | **1.324** | **1.321** |
| at parity (<= 1.00) | 0 | 0 | 0 | 0 | 0 | 0 |

### What moved and what did not

* **No workload reaches Cairo 0 parity on steps.** The geomean goes from 1.668 (upstream) and
  1.532 (fork) to 1.324 (o1) and 1.321 (o1_peel).
* **Range checks reach Cairo 0 parity.** o1 matches or beats the Cairo 0 reference on every
  workload: recurrence 766 against 768, u128_checked 1501 against 1800, div12289 1791 against
  1792. On recurrence the fork removes none of them (1276).
* **The loop rule** saves 1 to 2 steps per iteration: felt_loop 8 -> 6 per iteration, fib 8 -> 7,
  pedersen and poseidon about 2. What remains is the re-push of every loop-carried value (stack
  discipline, 07 addendum A.5), which this pilot does not address, plus the `jnz` + `jump` pair:
  Sierra cannot express a conditional backward branch, so no loop rotation is possible on path S.
* **Holes are untouched.** u128_checked keeps 2701 (Cairo 0 has 0). Hole removal needs the
  allocator (A.5), not these rules.

### Regressions (reported, not hidden)

* **o1 against the fork.** u128_checked takes 12628 steps against the fork's 12624 (+4; the
  `stores` entry, which `peel` removes: 12624). div12289 takes 10518 against 10256 (+2.6 %). The
  fork's 2.22.0 lowering of the `u32` loop and `DivRem` beats upstream 2.19.6 plus O1, and O1's
  range rule finds nothing to remove there: the checks on `16777213 * i + 12345` are genuinely
  needed with `n` at runtime.
* **Short trip counts with `stores`.** Entry stores cost steps once per loop entry. At n = 0 or 1,
  o1 is slower than upstream on every workload with a loop (for example fib 23 -> 27 at n = 0,
  recurrence 31 -> 35 at n = 1). `peel` is never slower than upstream in the table below (equal at n = 0).
* **Bytecode grows** with the loop rule: +0 to +4 words with `stores` (loop only), and +11 to
  +110 with `peel` (div12289 261 -> 371), which duplicates the loop body; on recurrence the
  range rewrites outweigh that (152 -> 141). Range rewrites shrink bytecode (recurrence
  152 -> 109).

### Differential runs (steps; outputs and status identical to upstream in every cell)

| workload | n | status | upstream | o1_loop | o1_range | o1 | o1_peel |
|---|---:|---|---:|---:|---:|---:|---:|
| felt_loop | 0 | success | 11 | 13 | 11 | 13 | 11 |
| felt_loop | 1 | success | 19 | 19 | 19 | 19 | 17 |
| felt_loop | 2 | success | 27 | 25 | 27 | 25 | 23 |
| felt_loop | 7 | success | 67 | 55 | 67 | 55 | 53 |
| felt_loop | 64 | success | 523 | 397 | 523 | 397 | 395 |
| fib | 0 | success | 23 | 27 | 23 | 27 | 23 |
| fib | 1 | success | 31 | 34 | 31 | 34 | 30 |
| fib | 2 | success | 39 | 41 | 39 | 41 | 37 |
| fib | 7 | success | 79 | 76 | 79 | 76 | 72 |
| fib | 64 | success | 535 | 475 | 535 | 475 | 471 |
| recurrence | 0 | success | 23 | 23 | 23 | 23 | 23 |
| recurrence | 1 | success | 31 | 35 | 31 | 35 | 31 |
| recurrence | 2 | success | 56 | 59 | 50 | 53 | 49 |
| recurrence | 7 | success | 181 | 179 | 145 | 143 | 139 |
| recurrence | 64 | success | 1606 | 1547 | 1228 | 1169 | 1165 |
| u128_checked | 0 | success | 24 | 28 | 24 | 28 | 24 |
| u128_checked | 1 | success | 91 | 94 | 67 | 70 | 66 |
| u128_checked | 2 | success | 158 | 160 | 110 | 112 | 108 |
| u128_checked | 7 | success | 493 | 490 | 325 | 322 | 318 |
| u128_checked | 64 | success | 4312 | 4252 | 2776 | 2716 | 2712 |
| div12289 | 0 | success | 24 | 24 | 24 | 24 | 24 |
| div12289 | 1 | success | 58 | 63 | 58 | 63 | 58 |
| div12289 | 2 | success | 100 | 104 | 100 | 104 | 99 |
| div12289 | 7 | success | 310 | 309 | 310 | 309 | 304 |
| div12289 | 257 | panic | 10789 | 10539 | 10789 | 10539 | 10534 |
| pedersen_chain | 0 | success | 14 | 17 | 14 | 17 | 14 |
| pedersen_chain | 1 | success | 24 | 25 | 24 | 25 | 22 |
| pedersen_chain | 2 | success | 34 | 33 | 34 | 33 | 30 |
| pedersen_chain | 7 | success | 84 | 73 | 84 | 73 | 70 |
| poseidon_chain | 0 | success | 14 | 17 | 14 | 17 | 14 |
| poseidon_chain | 1 | success | 26 | 27 | 26 | 27 | 24 |
| poseidon_chain | 2 | success | 38 | 37 | 38 | 37 | 34 |
| poseidon_chain | 7 | success | 98 | 87 | 98 | 87 | 84 |

### Metered arm (`--gas`, `--allow-metered`; available gas 10^12; steps / gas consumed)

| workload (n) | upstream steps / gas | o1 steps / gas (relation) | o1_peel steps / gas (relation) |
|---|---:|---:|---:|
| felt_loop (1000) | 13024 / 1372370 | 11028 / 1172770 (gas-excess) | 11024 / 1172370 (gas-monotone) |
| fib (1000) | 13032 / 1373240 | 12038 / 1273840 (gas-excess) | 12032 / 1273240 (gas-monotone) |
| recurrence (256) | 7436 / 850810 | 5656 / 637110 (gas-excess) | 5651 / 636610 (gas-monotone) |
| u128_checked (300) | 21330 / 2748040 | 13835 / 1809540 (gas-excess) | 13830 / 1809040 (gas-monotone) |
| div12289 (256) | 11798 / 1323060 | 11549 / 1298160 (gas-excess) | 11543 / 1297560 (gas-monotone) |
| pedersen_chain (64) | 1383 / 401950 | 1260 / 389650 (gas-excess) | 1255 / 389150 (gas-monotone) |
| poseidon_chain (64) | 1511 / 186974 | 1388 / 174674 (gas-excess) | 1383 / 174174 (gas-monotone) |

The metered programs keep one `withdraw_gas` per iteration: gas *batching* (A.7) is not
implemented, because upstream's gas solver needs a withdrawal on every cycle. Gas consumed was
below upstream in all 14 runs at the scoreboard n (`gas-monotone` for peel; `gas-excess`, no
bound, for stores). That is one input per workload, not a proof (UNCHECKED). At small n,
`stores` consumes up to 600 gas more than upstream and runs out of gas at upstream's smallest
sufficient budget in 14 of 28 workload/n pairs (n <= 3; review 2 findings 8 and 9,
`docs/milestones/O1-status.md` §3).

## Reproducing

To run the pilot workloads with the current 2.22.0 compiler, start in the
repository root after `make setup`. Put a clean checkout of
`starknet-innovation/cairo` at `build/fork` on commit
`953a81ec181d48684dd4ba1b85e6357a47274213`. Set `C0_PYTHON` to the
absolute path of an isolated interpreter with `cairo-lang==0.14.0.1`.
The two runners compile the same source with different Cargo manifests.

```sh
make hs rs lean runners
export CARGO_TARGET_DIR="$PWD/build/runners"
(cd rs && cargo build --release --locked --manifest-path ../bench/o1/runner/fork/Cargo.toml)
export HC_OPT="$(cd hs && cabal list-bin --offline hc-opt:exe:hc-opt)"
python3 -I bench/o1/run.py
```

The fork defaults to `build/fork/corelib/src`. `FORK_CORELIB` and
`O1_RUN_FORK` override the reference source and executable. For a release
board run, use the [board instructions](../board/README.md#reproduce).

Individual tools: `o1-run sierra <f.cairo> --corelib <dir> [--gas] -o <out.json>`,
`o1-run run <prog.json> --arg <n> [--available-gas <g>]`, `o1-run casm <prog.json>`,
`hc-opt <in.json> -o <out.json> --cert <cert.json> [--loop stores|peel|off] [--range on|off]
[--no-gas | --allow-metered]` (exit 3 = refused, nothing written), and
`<venv>/bin/python -I c0_run.py cairo0/<f>.cairo --input n=<n>`.

The O1 CLI validates the whole proposed program with the local Haskell
backend before publishing. If the combination fails, it retries each loop
against the previously accepted set and records individual refusal reasons.
`--lower-with` adds an independent upstream check. These checks establish
that the output lowers. For a checked simulation, use `hc optimize` and
`hc verify` as described in the [project guide](../../README.md).

## Open

* **Certification.** There is no `hc-check sierra-opt` entry, no Lean statement and no forgery
  corpus for general Sierra rewrites (04 O1 addendum §O1.6). Standalone
  O1 proposals are unchecked. The separate `o1-loop` rule compares the two
  actual CASM lowerings of supported loop rewrites.
* **Copies.** Loop-carried values are still re-pushed each iteration. Closing the step gap needs
  A.5 allocation (path C) or unrolling, not more of these rules.
* **Gas batching** (A.7) is not done. The metered arm keeps per-iteration withdrawals.
* **Holes** (u128_checked 2701) are not addressed.
* **Protocol.** Starknet's acceptance of backward `jump`s and of these `BoundedInt` uses in
  declared classes is **NEEDS-VERIFICATION**. The pilot runs off-chain only.
* **Choosing between stores and peel.** No cost-based selection between `stores` and `peel` per
  loop (bytecode against entry steps) yet.
