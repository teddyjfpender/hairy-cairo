# O2 status: CASM back end for O1 loops (path C pilot)

This report covers `o2/casm` as merged into `main` (integration commit `112019e`), restated after
the review 3 fixes (§5). Measured on macOS aarch64 (Apple M5 Max), 2026-12-18. Every number
comes from a command in [Commands](#commands).

**Restated after review 3.** The earlier headline (geomean 0.9532, 6 / 7 at parity) compared
against Cairo 0 baselines that were not the strongest: recurrence, u128_checked and div12289 used
call-per-iteration recursions. `bench/o1/cairo0/` now also has `jmp`-loop variants of the three
(`*_loop.cairo`: same outputs, same range-check counts), and the scoreboard takes the minimum.
The affine rewrite also had a miscompile, now fixed; it does not change any scoreboard row.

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
- Steps geomean against the strongest Cairo 0 variant: **1.1165** (upstream 1.9545, fork 1.7945,
  O1 1.5505). The ≤ 1.00 target is **not** met on this 7-workload set.
- At or below Cairo 0 steps on **3 / 7** workloads (felt_loop, pedersen_chain, poseidon_chain).
  fib misses at 1.003, u128_checked at 1.029, recurrence at 1.091 and div12289 at 1.94.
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
| recurrence (256) | 2836/768/0/47 | 6406/1276/1/152 | 5896/1276/1/150 | 4625/766/1/112 | 3095/766/1/109 | **1.091** | 0.483 | 0.525 | 0.669 |
| u128_checked (300) | 10520/1800/0/83 | 20124/4201/2701/272 | 12624/1501/2701/222 | 12628/1501/2701/231 | 10830/1501/2701/233 | **1.029** | 0.538 | 0.858 | 0.858 |
| div12289 (256) | 4635/1792/0/67 | 10768/1791/1/261 | 10256/1791/1/259 | 10518/1791/1/265 | 8990/1791/1/267 | **1.94** | 0.835 | 0.877 | 0.855 |
| pedersen_chain (64) | 468/0/0/43 | 654/0/1/29 | 654/0/1/29 | 529/0/1/30 | 466/0/1/33 | 0.996 | 0.713 | 0.713 | 0.881 |
| poseidon_chain (64) | 534/0/0/48 | 782/0/1/32 | 782/0/1/32 | 657/0/1/33 | 531/0/1/36 | 0.994 | 0.679 | 0.679 | 0.808 |

Steps ratio against Cairo 0, with the ablations (each column adds one rewrite):

| | upstream | fork | O1 | rotation only | + copy removal | + constants | O2 (all) |
|---|---:|---:|---:|---:|---:|---:|---:|
| felt_loop | 1.995 | 1.995 | 1.497 | 1.249 | 1.249 | 1.249 | 1.0 |
| fib | 2.659 | 2.659 | 2.329 | 1.998 | 1.335 | 1.335 | 1.003 |
| recurrence | 2.259 | 2.079 | 1.631 | 1.541 | 1.361 | 1.182 | 1.091 |
| u128_checked | 1.913 | 1.2 | 1.2 | 1.172 | 1.087 | 1.029 | 1.029 |
| div12289 | 2.323 | 2.213 | 2.269 | 2.214 | 2.05 | 1.94 | 1.94 |
| pedersen_chain | 1.397 | 1.397 | 1.13 | 0.996 | 0.996 | 0.996 | 0.996 |
| poseidon_chain | 1.464 | 1.464 | 1.23 | 1.112 | 1.112 | 0.994 | 0.994 |
| **geomean** | **1.9545** | **1.7945** | **1.5505** | **1.4095** | **1.2789** | **1.2143** | **1.1165** |
| at parity (≤ 1.00, as rounded by run.py) | 0 | 0 | 0 | 1 | 1 | 2 | 3 |

**Correctness gate.** `run.py` aborts unless every O2 variant returns upstream's status and
values at the scoreboard `n` and at `n` ∈ {0, 1, 2, 7, 64} (pedersen/poseidon: {0, 1, 2, 7};
div12289: 257 in place of 64, its panic path), and unless `o2-run run` without `--casm`
reproduces `o1-run run` on O1's Sierra. It passed. `hc-opt-test` additionally runs 100 random
trip counts per workload for five workloads in an independent CASM interpreter
(`hs/hc-opt/test/CasmVm.hs`), and every n in 0..40 for review 3's two affine counterexamples
(`two_acc`, `acc_mul2`): 23 / 23 passed. Neither gate fuzzes loop shapes; a differential fuzzer
over generated loops is open (§4).

**Caveats on the comparison.**
- div12289 keeps `#[inline(never)]` on `reduce` (O1-status §2, review 2 finding 11). Its
  `jmp`-loop Cairo 0 baseline (4635 steps) is half the recursive one (9499): the modern code
  still pays a call to `reduce` and its frame per iteration, which only inlining in a CASM
  back end would remove.
- felt_loop's 1.000 is 4014 against 4016 steps; it has one more memory hole than Cairo 0 (1
  against 0), as do all O2 rows except recurrence and div12289.

## 2. Regressions (measured)

| What | Rows (steps) |
|---|---|
| Small `n` slower than upstream | felt_loop n=0 13 vs 11; fib n=0 25 vs 23; u128_checked n=0 29 vs 24; div12289 n=1 64 vs 58; pedersen_chain n=0 17 vs 14; poseidon_chain n=0 18 vs 14 |
| Small `n` slower than O1 | u128_checked n=0 29 vs 28; div12289 n=1 64 vs 63; poseidon_chain n=0 18 vs 17 |
| Bytecode against O1 | +2 to +3 words on felt_loop, u128_checked, div12289, pedersen_chain, poseidon_chain; −2 on fib, −3 on recurrence |
| Bytecode against Cairo 0 | larger on fib (50 vs 33), recurrence (109 vs 47), u128_checked (233 vs 83), div12289 (267 vs 67) |
| Holes | u128_checked 2701 vs 0 in Cairo 0 (the callee's `ap += 9` branch padding, untouched by O2) |
| fib | misses parity by 9 steps: its loop is already 3 steps per iteration like Cairo 0; the overhead is `int_range_try_new` in `main`, call/return copies and the prologue |

## 3. What is certified and what is UNCHECKED

| Step | Status | Evidence |
|---|---|---|
| Cairo → Sierra (upstream) | trusted | upstream 2.19.6 |
| Sierra → Sierra (O1, `hc-opt`) | **UNCHECKED** | `hc-cert/sierra-opt/v0` has no `hc-check` entry and no Lean lemma ([O1-status §4](O1-status.md)) |
| O1 Sierra → CASM (upstream, unmetered) | **not checked** | `hc-oracle casm` cannot lower these loops without gas metadata ("unexpected cycle during cost computation"); `hc-hs` is the only certifying producer for unmetered Sierra and lacks `int_range_try_new` (4 workloads) |
| CASM → CASM, rewritten loop functions (`hc-o2`) | **checked under a trusted lift** (branch `r4/o2check`) | `hc-check casm-o2` accepts hc-o2's output on all 7 workloads (rules seen: FRAME, AFFINE, IV, CONST, invariant homes, ROTATE) and under each of `--no-iv`, `--no-const`, `--no-copies`, `--no-rotate` on the 7 hc-opt-test fixtures; it rejects review 3's pre-fix two_acc and acc_mul2 outputs. Proof: `checkLoop_sound` (Lean, no axioms beyond propext/Choice/Quot.sound). Trusted: the symbolic lift, LIFT-1..6 (04 addendum O2C.5). Not a v1 certificate: `check_sound` does not cover it |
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

**Checker and fuzzer (branch `r4/o2check`).** `hc-check casm-o2` checks the rewritten
functions by translation validation (04 addendum O2C.5). Mutation test (hc-opt-test): of 829
single-instruction mutants of the 7 fixtures' O2 output, 8 were accepted, all equivalent
(`[ap+0] = 0` gap pushes in u128_checked and div12289) on n = 0..30. The differential fuzzer
(`hs/hc-opt/test/fuzz`, `make fuzz-o2`) compares upstream, O1 and O2 on generated loops; seeds
40..399 found one O2 miscompile (seed 110, below), which `hc-check casm-o2` rejects.

**Open hc-o2 bug (fuzz seed 110, pinned in `hs/hc-opt/test/fuzz/corpus/s0110`).** On a `break`
exit path inside the loop, O1's CASM pushes constants (`[ap+0] = 26`, `[ap+0] = 5`) and then
reads them by position (`[ap+0] = [ap-1] * [ap-7]`, `[ap+0] = [ap-3] + [ap-8]`). hc-o2's O2-CONST
folds those pushes and rewrites the reads with the wrong constants: the exit computes
`[ap-6] + 5` where O1 computes `[ap-8] + 26`, so `f2` comes back 10 instead of 31 for n ≥ 8.
`hc-check casm-o2` rejects it ("returned values differ: old 26 + v, new 5 + v"). The fix belongs
in hc-o2's constant folding (resolve exit-path reads against the pushes on that path); it is
not made here.

## 4. Open

- The seed-110 O2-CONST miscompile above (hc-o2 fix; the pinned case then moves to the agreeing
  corpus).
- The lift in `Opt/Exec.lean` is trusted: proving it against `spec/`'s CASM step relation.
- `bench/o2` cannot pass `hc-opt --lower-with` (review 3 finding 5): `--lower-with` lowers with
  gas metadata and O2's O1 arm is unmetered. A failure stays loud (`o2-run casm` exits non-zero).

- `int_range_try_new` in `hc-hs`, so v1 certificates cover the other four workloads.
- Gas batching: metered programs are not handled.
- u128_checked's callee padding holes; loop-entry overhead and the small-`n` regressions (§2).
- The runner paths default to the session scratch directory (`bench/o2/run.py`); they must be
  moved before anyone else reuses the scoreboard.
- **NEEDS-VERIFICATION (Starknet protocol):** whether stwo-cairo and the bootloader accept this
  CASM shape (backward `jnz`, fixed fp homes). The output is off-chain only and must never be
  declared as a Starknet contract class.

## 5. Review 3 findings (O2 and the scoreboard)

Counterexamples: `conformance/forgeries/review3/` (merged from `review/m1c`, `1549694`).
`run.py` is now part of `make conform`; B runs when `O2_RUN` is set and C when `C0_PYTHON` is set.

| # | Severity | Finding | Status | Fix | Regression test |
|---|---|---|---|---|---|
| 1 | HIGH | OBL-O2-AFFINE miscompiles loops that read the updated accumulator (`two_acc` n=2: (10, 13) became (10, 15); `acc_mul2` n=2: 30 became 44) | **fixed** | `affineAt` (`hs/hc-opt/src/HairyCairo/Opt/O2/Loop.hs`) also requires that no code reachable from the add before the back edge reads the add's cell; the obligation text says so | `hc-opt-test`: `two_acc`, `acc_mul2` against upstream's CASM for n in 0..40 (failed before, pass after); run.py B: 0 of 6 inputs differ, affine not applied. felt_loop keeps the rewrite (4014 steps) |
| 3 | MEDIUM | Headline geomean 0.9532 and 6 / 7 at parity rest on weak Cairo 0 baselines | **fixed** (baselines added, status restated) | `bench/o1/cairo0/{recurrence,u128_checked,div12289}_loop.cairo` in both runners' variant lists | run.py C: no committed best is beaten by the review's loops |
| 5 | LOW | `bench/o2` does not pass `--lower-with` | **open** (documented, §4) | none | none |

## Commands

| Command | Result |
|---|---|
| `make clean && make check` at `112019e` (builds `hc-opt`, `hc-o2`; runs `hc-opt-test`) | exit 0, "make check: all green"; `hc-opt-test` 21 / 21 passed |
| after the review 3 fixes: `python3 -I bench/o2/run.py` (same runners) | exit 0, real 16.1 s; `bench/o2/results.json` rewritten with the new baselines; the tables above |
| after the review 3 fixes: `O2_RUN=… C0_PYTHON=… python3 -I conformance/forgeries/review3/run.py` | exit 0, "review3: 0 counterexample(s) standing" (the reviewer measured exit 1, 5 standing, at 66dd4c1; after fixes 1 and 2 only, exit 1, 2 standing in C) |
| before review 3: `python3 -I bench/o2/run.py` (runners `o1-run`, `o1-run-fork`, `o2-run` previously built in the session scratch by `cargo build --release --offline` in `bench/o1/runner`, `bench/o1/runner/fork`, `bench/o2/runner`) | exit 0, real 14.41 s; `bench/o2/results.json` unchanged (`git status` clean); every table above |

Logs are in the session scratch directory, not in the repository. These results need human
review before anyone relies on them.
