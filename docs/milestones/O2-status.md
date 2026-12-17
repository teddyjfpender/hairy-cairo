# O2 status: CASM back end for O1 loops (path C pilot)

This report covers `o2/casm` as merged into `main` (integration commit `112019e`). Measured on
macOS aarch64 (Apple M5 Max), 2026-12-18. Every number comes from a command in
[Commands](#commands); the scoreboard was re-run after the merge and reproduced
`bench/o2/results.json` byte for byte.

**What was built.** `hs/hc-opt` gains `hc-o2`. Upstream 2.19.6 lowers O1's Sierra
([O1-status](O1-status.md)) to CASM (`o2-run casm`); `hc-o2` rewrites each loop function in that
CASM and copies every other function word for word, fixing only jump and call offsets. The
output runs under upstream's own entry wrapper, hint processor and VM (`o2-run run --casm`).
Design: [07 O2 addendum](../spec/07-optimiser.o2-addendum.md); certificate format:
[04 O2 addendum](../spec/04-certificates.o2-addendum.md). Rewrites:
- **frames and copies**: per-iteration copies deleted, loop-carried values stay in place (kept
  where a `call`/`ret` reads by position, deletions disagree at a merge, or values form a cycle);
- **invariants and constants**: read from fixed fp homes or folded into immediates;
- **induction variable**: count-down exit test; on felt_loop an affine accumulator shift
  (Cairo 0's `HALF` trick);
- **loop rotation**: the exit test is duplicated before the back edge, which becomes a native
  backward jump.

Gas batching is not done: the pilot handles **unmetered programs only**.

**Verdict:**
- Steps geomean against the strongest Cairo 0 variant: **0.9532** (upstream 1.6686, fork 1.532,
  O1 1.3237). The ≤ 1.00 target is met on this 7-workload set.
- At or below Cairo 0 steps on **6 / 7** workloads; fib misses at 1.003 (+9 steps).
- Range checks at or below Cairo 0 on every workload (inherited from O1).
- **Nothing is certified end to end.** The O2 rewrite and the O1 step before it are both
  UNCHECKED (§3). Outputs are *tested* against upstream's, not proved.

## 1. Per-workload results

`python3 -I bench/o2/run.py`. Runtime input `n`, no gas. Each cell: steps / range checks /
memory holes / bytecode words. Cairo 0 is the strongest non-unrolled variant with `n` opaque
(`bench/o1/cairo0/`), as in O1-status §1 (not the `make bench` parity scoreboard's variants).

| workload (n) | Cairo 0 | upstream | fork | O1 | O2 | O2 / Cairo 0 | O2 / upstream | O2 / fork | O2 / O1 |
|---|---|---|---|---|---|---:|---:|---:|---:|
| felt_loop (1000) | 4016/0/0/33 | 8011/0/1/24 | 8011/0/1/24 | 6013/0/1/24 | 4014/0/1/27 | 1.000 (0.9995) | 0.501 | 0.501 | 0.668 |
| fib (1000) | 3017/0/0/33 | 8023/1/1/49 | 8023/1/1/49 | 7027/1/1/52 | 3026/1/1/50 | **1.003** | 0.377 | 0.377 | 0.431 |
| recurrence (256) | 3858/768/2/45 | 6406/1276/1/152 | 5896/1276/1/150 | 4625/766/1/112 | 3095/766/1/109 | 0.802 | 0.483 | 0.525 | 0.669 |
| u128_checked (300) | 11419/1800/0/79 | 20124/4201/2701/272 | 12624/1501/2701/222 | 12628/1501/2701/231 | 10830/1501/2701/233 | 0.948 | 0.538 | 0.858 | 0.858 |
| div12289 (256) | 9499/1792/2/83 | 10768/1791/1/261 | 10256/1791/1/259 | 10518/1791/1/265 | 8990/1791/1/267 | 0.946 | 0.835 | 0.877 | 0.855 |
| pedersen_chain (64) | 468/0/0/43 | 654/0/1/29 | 654/0/1/29 | 529/0/1/30 | 466/0/1/33 | 0.996 | 0.713 | 0.713 | 0.881 |
| poseidon_chain (64) | 534/0/0/48 | 782/0/1/32 | 782/0/1/32 | 657/0/1/33 | 531/0/1/36 | 0.994 | 0.679 | 0.679 | 0.808 |

Steps ratio against Cairo 0, with the ablations (each column adds one rewrite):

| | upstream | fork | O1 | rotation only | + copy removal | + constants | O2 (all) |
|---|---:|---:|---:|---:|---:|---:|---:|
| felt_loop | 1.995 | 1.995 | 1.497 | 1.249 | 1.249 | 1.249 | 1.0 |
| fib | 2.659 | 2.659 | 2.329 | 1.998 | 1.335 | 1.335 | 1.003 |
| recurrence | 1.66 | 1.528 | 1.199 | 1.133 | 1.001 | 0.869 | 0.802 |
| u128_checked | 1.762 | 1.106 | 1.106 | 1.08 | 1.001 | 0.948 | 0.948 |
| div12289 | 1.134 | 1.08 | 1.107 | 1.081 | 1.0 | 0.946 | 0.946 |
| pedersen_chain | 1.397 | 1.397 | 1.13 | 0.996 | 0.996 | 0.996 | 0.996 |
| poseidon_chain | 1.464 | 1.464 | 1.23 | 1.112 | 1.112 | 0.994 | 0.994 |
| **geomean** | **1.6686** | **1.532** | **1.3237** | **1.2033** | **1.0918** | **1.0367** | **0.9532** |
| at parity (≤ 1.00, as rounded by run.py) | 0 | 0 | 0 | 1 | 2 | 5 | 6 |

**Correctness gate.** `run.py` aborts unless every O2 variant returns upstream's status and
values at the scoreboard `n` and at `n` ∈ {0, 1, 2, 7, 64} (pedersen/poseidon: {0, 1, 2, 7};
div12289: 257 in place of 64, its panic path), and unless `o2-run run` without `--casm`
reproduces `o1-run run` on O1's Sierra. It passed. `hc-opt-test` additionally runs 100 random
trip counts per workload for five workloads in an independent CASM interpreter
(`hs/hc-opt/test/CasmVm.hs`): 21 / 21 passed in `make check`.

**Caveats on the comparison.**
- div12289 keeps `#[inline(never)]` on `reduce` (O1-status §2, review 2 finding 11).
- felt_loop's 1.000 is 4014 against 4016 steps; it has one more memory hole than Cairo 0 (1
  against 0), as do all O2 rows except recurrence and div12289.

## 2. Regressions (measured)

| What | Rows (steps) |
|---|---|
| Small `n` slower than upstream | felt_loop n=0 13 vs 11; fib n=0 25 vs 23; u128_checked n=0 29 vs 24; div12289 n=1 64 vs 58; pedersen_chain n=0 17 vs 14; poseidon_chain n=0 18 vs 14 |
| Small `n` slower than O1 | u128_checked n=0 29 vs 28; div12289 n=1 64 vs 63; poseidon_chain n=0 18 vs 17 |
| Bytecode against O1 | +2 to +3 words on felt_loop, u128_checked, div12289, pedersen_chain, poseidon_chain; −2 on fib, −3 on recurrence |
| Bytecode against Cairo 0 | larger on fib (50 vs 33), recurrence (109 vs 45), u128_checked (233 vs 79), div12289 (267 vs 83) |
| Holes | u128_checked 2701 vs 0 in Cairo 0 (the callee's `ap += 9` branch padding, untouched by O2) |
| fib | misses parity by 9 steps: its loop is already 3 steps per iteration like Cairo 0; the overhead is `int_range_try_new` in `main`, call/return copies and the prologue |

## 3. What is certified and what is UNCHECKED

| Step | Status | Evidence |
|---|---|---|
| Cairo → Sierra (upstream) | trusted | upstream 2.19.6 |
| Sierra → Sierra (O1, `hc-opt`) | **UNCHECKED** | `hc-cert/sierra-opt/v0` has no `hc-check` entry and no Lean lemma ([O1-status §4](O1-status.md)) |
| O1 Sierra → CASM (upstream, unmetered) | **not checked** | `hc-oracle casm` cannot lower these loops without gas metadata ("unexpected cycle during cost computation"); `hc-hs` is the only certifying producer for unmetered Sierra and lacks `int_range_try_new` (4 workloads) |
| CASM → CASM, rewritten loop functions (`hc-o2`) | **UNCHECKED** | each run writes `hc-cert/casm-o2/v0` with a per-loop witness, an old→new pc map and 8 obligations per rewritten function (OBL-O2-SIM, -FRAME, -DELETE, -ROTATE, -IV, -AFFINE, -FLOAT, -RELOC), all `"status": "UNCHECKED"`; no checker entry exists |
| CASM, functions O2 did not touch | **checked, `partial`** on 3 workloads | `hc-o2 --v1` carries `hc-hs`'s `sierra-casm/v1` certificate over to the O2 CASM; `hc-check sierra-casm` accepts it (table below). Changing one certified word makes `hc-check` reject (OBL-GLUE-INSTANCE), per the `o2/casm` report |

`hc-check` verdicts on the carried-over v1 certificates (from `bench/o2/results.json`, re-run):

| workload | verdict |
|---|---|
| felt_loop | accepted, partial: 8 certified (conditional on 29 uncertified), 3 glue, 29 uncertified |
| pedersen_chain | accepted, partial: 10 certified (conditional on 30 uncertified), 3 glue, 30 uncertified |
| poseidon_chain | accepted, partial: 10 certified (conditional on 34 uncertified), 3 glue, 34 uncertified |
| fib, recurrence, u128_checked, div12289 | not applicable: `hc-hs` does not support `int_range_try_new` |

The carried-over certificates use *baseline* claims: hc-check reports 29, 29 and 33 of the
uncertified statements as certifiable but unclaimed. Carrying registry claims (and `--meta`)
over is not done, and would still leave the rewritten loop functions uncertified.

**Wins certified: 0 of 7 workloads.** Every step saving above depends on two UNCHECKED steps (O1
and O2). `check_sound` (now proved with calls, [M1-status §6](M1-status.md)) applies to none
of these programs: no certificate is `complete`, and the rewritten functions have no v1 claims
at all.

**What would check it.** Of the eight obligations, four (SIM, DELETE, FLOAT, RELOC) look
mechanically checkable from the witness; FRAME, IV and AFFINE need an induction over loop
iterations, and ROTATE a small equivalence (per the `o2/casm` report; not yet attempted).

## 4. Open

- A `casm-o2` checker entry and the Lean lemmas for the inductive obligations.
- `int_range_try_new` in `hc-hs`, so v1 certificates cover the other four workloads.
- Gas batching: metered programs are not handled.
- u128_checked's callee padding holes; loop-entry overhead and the small-`n` regressions (§2).
- The runner paths default to the session scratch directory (`bench/o2/run.py`); they must be
  moved before anyone else reuses the scoreboard.
- **NEEDS-VERIFICATION (Starknet protocol):** whether stwo-cairo and the bootloader accept this
  CASM shape (backward `jnz`, fixed fp homes). The output is off-chain only and must never be
  declared as a Starknet contract class.

## Commands

| Command | Result |
|---|---|
| `make clean && make check` at `112019e` (builds `hc-opt`, `hc-o2`; runs `hc-opt-test`) | exit 0, "make check: all green"; `hc-opt-test` 21 / 21 passed |
| `python3 -I bench/o2/run.py` (runners `o1-run`, `o1-run-fork`, `o2-run` previously built in the session scratch by `cargo build --release --offline` in `bench/o1/runner`, `bench/o1/runner/fork`, `bench/o2/runner`) | exit 0, real 14.41 s; `bench/o2/results.json` unchanged (`git status` clean); every table above |

Logs are in the session scratch directory, not in the repository. These results need human
review before anyone relies on them.
