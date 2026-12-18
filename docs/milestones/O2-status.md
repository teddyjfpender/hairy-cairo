# O2 status: CASM back end for O1 loops (path C pilot)

This report covers `o2/casm` as merged into `main` (`112019e`), the review 3 fixes (`6c7e01a`), and
the r4 parity work on branch `r4/o2perf` (§1-§4 restated). Measured on macOS aarch64 (Apple M5
Max), 2026-12-18. Every number comes from a command in [Commands](#commands).

**What was built.** `hs/hc-opt` gains `hc-o2`. Upstream 2.19.6 lowers O1's Sierra
([O1-status](O1-status.md)) to CASM (`o2-run casm`); `hc-o2` rewrites it and copies every
function it does not touch word for word, fixing only jump and call offsets. The output runs under
upstream's own entry wrapper, hint processor and VM (`o2-run run --casm`). Design:
[07 O2 addendum](../spec/07-optimiser.o2-addendum.md); certificate format:
[04 O2 addendum](../spec/04-certificates.o2-addendum.md). Rewrites:
- loop rewrite (review 3): **frames and copies** (tail copies deleted, loop-carried values stay
  in place), **invariants and constants** (fp homes, immediates), **induction variable**
  (count-down exit test; felt_loop's affine accumulator shift), **loop rotation**;
- r4, inside the loop rewrite: **O2-EXITDUP** (the rotated back edge falls into a copy of the
  exit block), **O2-BOUND** (`X = R + a; c = Y + X` becomes `(c - a) = Y + R`), **O2-COPY**
  (copies anywhere in the body), **O2-PTR** (pointer increments folded into dereference offsets);
- r4, program level: **O2-INLINE** (loop-free callees on the way to the back edge, before the loop
  rewrite), **O2-RANGE** (an entry's `int_range_try_new(0, end)` test, dropped because `end` is
  unsigned by its Sierra type; an ASSUMPTION about the caller), **O2-DEADRET** (return cells the
  only caller never reads).

Gas batching is not done: the pilot handles **unmetered programs only**.

**Verdict (r4):**
- Steps geomean against the strongest Cairo 0 variant: **1.0383** (review 3's O2 1.1165, O1
  1.5505, fork 1.7945, upstream 1.9545). The <= 1.00 target is **not** met on the geomean,
  because of div12289.
- At or below Cairo 0 steps on **6 / 7** workloads: felt_loop 4013 vs 4016, **fib 3017 vs 3017
  (equal)**, **recurrence 2835 vs 2836**, **u128_checked 9623 vs 10520**, pedersen_chain 465 vs
  468, poseidon_chain 530 vs 534. div12289 is at **1.444** (6691 vs 4635), from 1.94.
- Range checks at or below Cairo 0 on every workload; O2-RANGE saves one more on fib, recurrence,
  u128_checked and div12289 (one per run, not per iteration).
- **Nothing is certified end to end.** Every O2 rewrite and the O1 step before it are UNCHECKED
  (§3). Outputs are *tested* against upstream's, not proved.

## 1. Per-workload results

`python3 -I bench/o2/run.py`. Runtime input `n`, no gas. Each cell: steps / range checks /
memory holes / bytecode words. Cairo 0 is the strongest non-unrolled variant with `n` opaque
(`bench/o1/cairo0/`, including the `*_loop` variants). "O2 r3" is the `o2_r3` ablation (every r4
rewrite off); it reproduces review 3's O2 row by row.

| workload (n) | Cairo 0 | upstream | fork | O1 | O2 r3 | O2 r4 | r4 / Cairo 0 | r3 / Cairo 0 | r4 / upstream | r4 / fork | r4 / O1 | r4 / r3 |
|---|---|---|---|---|---|---|---:|---:|---:|---:|---:|---:|
| felt_loop (1000) | 4016/0/0/33 | 8011/0/1/24 | 8011/0/1/24 | 6013/0/1/24 | 4014/0/1/27 | 4013/0/1/28 | 0.999 | 1.000 | 0.501 | 0.501 | 0.667 | 1.000 |
| fib (1000) | 3017/0/0/33 | 8023/1/1/49 | 8023/1/1/49 | 7027/1/1/52 | 3026/1/1/50 | 3017/0/1/30 | **1.000** | 1.003 | 0.376 | 0.376 | 0.429 | 0.997 |
| recurrence (256) | 2836/768/0/47 | 6406/1276/1/152 | 5896/1276/1/150 | 4625/766/1/112 | 3095/766/1/109 | 2835/765/1/97 | **0.9996** | 1.091 | 0.443 | 0.481 | 0.613 | 0.916 |
| u128_checked (300) | 10520/1800/0/83 | 20124/4201/2701/272 | 12624/1501/2701/222 | 12628/1501/2701/231 | 10830/1501/2701/233 | 9623/1500/2701/287 | **0.915** | 1.029 | 0.478 | 0.762 | 0.762 | 0.889 |
| div12289 (256) | 4635/1792/0/67 | 10768/1791/1/261 | 10256/1791/1/259 | 10518/1791/1/265 | 8990/1791/1/267 | 6691/1790/1/272 | **1.444** | 1.94 | 0.621 | 0.652 | 0.636 | 0.744 |
| pedersen_chain (64) | 468/0/0/43 | 654/0/1/29 | 654/0/1/29 | 529/0/1/30 | 466/0/1/33 | 465/0/1/35 | 0.994 | 0.996 | 0.711 | 0.711 | 0.879 | 0.998 |
| poseidon_chain (64) | 534/0/0/48 | 782/0/1/32 | 782/0/1/32 | 657/0/1/33 | 531/0/1/36 | 530/0/1/38 | 0.993 | 0.994 | 0.678 | 0.678 | 0.807 | 0.998 |

Steps ratio against Cairo 0, with the ablations (`o2_local`: r3 plus EXITDUP, BOUND, RANGE;
`o2`: plus INLINE, COPY, PTR, DEADRET):

| | upstream | fork | O1 | rotation only | + copy removal | + constants | O2 r3 | O2 local | O2 r4 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| felt_loop | 1.995 | 1.995 | 1.497 | 1.249 | 1.249 | 1.249 | 1.0 | 0.999 | 0.999 |
| fib | 2.659 | 2.659 | 2.329 | 1.998 | 1.335 | 1.335 | 1.003 | 1.001 | 1.0 |
| recurrence | 2.259 | 2.079 | 1.631 | 1.541 | 1.361 | 1.182 | 1.091 | 1.0 | 1.0 |
| u128_checked | 1.913 | 1.2 | 1.2 | 1.172 | 1.087 | 1.029 | 1.029 | 1.029 | 0.915 |
| div12289 | 2.323 | 2.213 | 2.269 | 2.214 | 2.05 | 1.94 | 1.94 | 1.938 | 1.444 |
| pedersen_chain | 1.397 | 1.397 | 1.13 | 0.996 | 0.996 | 0.996 | 0.996 | 0.994 | 0.994 |
| poseidon_chain | 1.464 | 1.464 | 1.23 | 1.112 | 1.112 | 0.994 | 0.994 | 0.993 | 0.993 |
| **geomean** | **1.9545** | **1.7945** | **1.5505** | **1.4095** | **1.2789** | **1.2143** | **1.1165** | **1.1014** | **1.0383** |
| at parity (<= 1.00, as rounded by run.py) | 0 | 0 | 0 | 1 | 1 | 2 | 3 | 4 | 6 |

**Where each gap went (census, from the traces of the session-scratch CASM tracer and run.py's
differential steps).**
- **recurrence** (r3 +259 steps): the loop was 12 steps per iteration against Cairo 0's 11; the
  `r < 12289` bound took three instructions (`r + 1`, `12289 = b + (r + 1)`, range check of `b`).
  O2-BOUND makes it two (`12288 = b + r`, check): -255 steps (255 iterations; the first runs in
  O1's peeled specialisation), +1 for the new fp home. O2-EXITDUP saves the exit `jmp` (-1) and
  O2-RANGE main's range test (-5): 2835.
- **fib** (r3 +9): the loop was already 3 steps per iteration. O2-EXITDUP -1, O2-RANGE -5,
  O2-DEADRET -3 (the loop function no longer recomputes and returns the `IntRange` main drops, nor
  `b`): 3017, equal to `fib_ap3`.
- **u128_checked** (r3 +310): O2-INLINE removes kernel's `call`/`ret` and frame, O2-COPY its
  argument and result copies, O2-PTR the range-check pointer chain (main's `rc + 2` and kernel's
  `rc + 3` become one `rc + 5`); 36 to 32 steps per iteration. The Cairo 0 reference keeps its call per iteration, so
  this lead is partly from inlining that a Cairo 0 programmer could also do by hand; an inlined
  Cairo 0 baseline was not written (UNMEASURED).
- **div12289** (r3 x1.94): O2-INLINE (with its 8 shared panic-tail instructions copied), O2-COPY,
  O2-PTR (`rc + 2`, `rc + 3`, `rc + 2` become one `rc + 7`, Cairo 0's shape) and O2-BOUND take
  the loop from 35 to 26 steps per iteration; Cairo 0's `div12289_loop`
  takes 18. The 8 left are checked arithmetic: four hint-driven `jnz` (u32 overflow of `16777213
  * i`, `+ 12345`, `sq + q`, `sr + r`), and four values materialised before their shifted
  range-checked copies (`m`, `x`, `sq'`, `sr'`; Cairo 0 carries `x` and the sums shifted by
  `2^128 - 2^32` and never forms them). The `jnz` is what makes Sierra's panic path provable: the
  Cairo 0 loop does not panic on overflow, it fails. Carrying the sums and `x` shifted (an affine
  change of carried variables, like O2-AFFINE, plus rewriting the overflow hints' operands) would
  remove the four values (estimate 22 steps per iteration, about 5.7k steps, ~1.22; UNMEASURED,
  not built).

**Correctness gate.** `run.py` aborts unless every O2 variant (now six, including `o2_r3` and
`o2_local`) returns upstream's status and values at the scoreboard `n` and at `n` in {0, 1, 2, 7,
64} (pedersen/poseidon: {0, 1, 2, 7}; div12289: 257 in place of 64, its panic path), and unless
`o2-run run` without `--casm` reproduces `o1-run run` on O1's Sierra. It passed. `hc-opt-test`
(part of `make check`) runs `o2Program` with the default options (INLINE, COPY, PTR, BOUND,
EXITDUP on; RANGE and DEADRET need `--sierra`) on 100 random trip counts per workload for five
workloads in an independent CASM interpreter, and every n in 0..40 for review 3's two affine
counterexamples: passed. A session-scratch sweep with a third CASM interpreter (enforcing
write-once memory and range-check bounds) ran hc-o2 in 13 flag configurations over n in 0..150
(div12289 0..300, crossing its overflow at 257) and the two review 3 fixtures over 0..60: 13351
runs, 0 mismatches (the range-check pointer returned is allowed to be lower under O2-RANGE).
The fuzzer over generated loop shapes is not on `main` yet, so no generated-shape testing was run.

**A bug the gate caught (fixed before commit).** Deleted cells were looked up by ap position
across the whole loop region; two branches reuse positions. Once O2-INLINE put kernel's panic
paths into the loop, a hoisted panic-message constant and the folded constant `5` shared a
position, and the overflow hint read the message: u128_checked panicked at n = 1. Deletion lists
now hold pcs (07 addendum O2.4, rule 4). The review 3 workloads never had two deleted pushes at
one position.

**Caveats on the comparison.**
- fib's parity is equality (3017 = 3017); recurrence's is one step (2835 vs 2836). Both depend
  on O2-RANGE, whose soundness assumes `main`'s `n: u32` argument is a `u32` (07 addendum).
- div12289 and u128_checked keep `#[inline(never)]` in the source; O2-INLINE inlines the CASM.
- Every O2 row has one memory hole (Cairo 0: 0) and u128_checked keeps kernel's 2701 padding
  holes (`ap += 9` on its success branch, now inside the loop).

## 2. Regressions (measured)

| What | Rows (steps) |
|---|---|
| Small `n` slower than upstream | felt_loop n=0 13 vs 11; div12289 n=1 61 vs 58; pedersen_chain n=0 17 vs 14; poseidon_chain n=0 18 vs 14 (fib, recurrence and u128_checked n=0 are now below upstream: 17, 18, 23 vs 23, 23, 24) |
| Small `n` slower than O1 | poseidon_chain n=0 18 vs 17 |
| Bytecode against O1 | u128_checked 287 vs 231 (+56: the inlined kernel and its panic paths), div12289 272 vs 265, felt_loop 28 vs 24, pedersen_chain 35 vs 30, poseidon_chain 38 vs 33; smaller on fib (30 vs 52) and recurrence (97 vs 112) |
| Bytecode against O2 r3 | u128_checked +54, div12289 +5, felt_loop/pedersen/poseidon +1 to +2 (EXITDUP's exit copy); fib -20, recurrence -12 |
| Bytecode against Cairo 0 | larger on recurrence (97 vs 47), u128_checked (287 vs 83), div12289 (272 vs 67); smaller on fib (30 vs 33) |
| Holes | 1 per O2 row (Cairo 0: 0); u128_checked 2701 |

## 3. What is certified and what is UNCHECKED

| Step | Status | Evidence |
|---|---|---|
| Cairo → Sierra (upstream) | trusted | upstream 2.19.6 |
| Sierra → Sierra (O1, `hc-opt`) | **UNCHECKED** | `hc-cert/sierra-opt/v0` has no `hc-check` entry and no Lean lemma ([O1-status §4](O1-status.md)) |
| O1 Sierra → CASM (upstream, unmetered) | **not checked** | `hc-oracle casm` cannot lower these loops without gas metadata ("unexpected cycle during cost computation"); `hc-hs` is the only certifying producer for unmetered Sierra and lacks `int_range_try_new` (4 workloads) |
| CASM → CASM, rewritten loop functions (`hc-o2`) | **checked under a trusted lift** (branch `r4/o2check`) | `hc-check casm-o2` accepts hc-o2's output on all 7 workloads (rules seen: FRAME, AFFINE, IV, CONST, invariant homes, ROTATE) and under each of `--no-iv`, `--no-const`, `--no-copies`, `--no-rotate` on the 7 hc-opt-test fixtures; it rejects review 3's pre-fix two_acc and acc_mul2 outputs. Proof: `checkLoop_sound` (Lean, no axioms beyond propext/Choice/Quot.sound). Trusted: the symbolic lift, LIFT-1..6 (04 addendum O2C.5). Not a v1 certificate: `check_sound` does not cover it |
| CASM, functions O2 did not touch | **checked, `partial`** on 3 workloads | `hc-o2 --v1` carries `hc-hs`'s `sierra-casm/v1` certificate; `hc-check sierra-casm` accepts it: felt_loop 8 certified, pedersen_chain 10, poseidon_chain 10 (unchanged from review 3; O2-DEADRET only touches functions O2 already rewrote, so `main` keeps its claims) |

**Wins certified: 0 of 7 workloads.** O2-RANGE adds an assumption (the entry argument is
well-typed) that the certificate states and nothing checks. O2-INLINE, O2-DEADRET and O2-RANGE
widen what is UNCHECKED from loop functions to call sites and entry functions; on fib,
recurrence, u128_checked and div12289 there was no v1 certificate to lose.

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


- **div12289's 8 steps per iteration** (§1): a shifted-domain carry for checked sums and the
  strength-reduced `x` (not built, estimate UNMEASURED). The four overflow `jnz` stay as long as
  the panic path must be provable.
- **Variant threading** after O2-INLINE: kernel's `PanicResult` tag is pushed and tested, and its
  `ap += 9` padding (2701 holes) stays.
- An inlined Cairo 0 u128_checked baseline, so its lead is measured against a comparable shape.
- The differential fuzzer for `hc-o2` once it lands on `main` (not run on this branch).
- A `casm-o2` checker entry and the Lean lemmas for the inductive obligations.
- `int_range_try_new` in `hc-hs`, so v1 certificates cover the other four workloads.
- Gas batching: metered programs are not handled.
- Small-`n` regressions (§2) and one memory hole per O2 row.
- The runner paths default to the session scratch directory (`bench/o2/run.py`).
- **NEEDS-VERIFICATION (Starknet protocol):** whether stwo-cairo and the bootloader accept this
  CASM shape (backward `jnz`, fixed fp homes, inlined bodies). The output is off-chain only and
  must never be declared as a Starknet contract class.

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
| r4: `make check` on the final tree (the commit that adds this file; builds `hc-opt`, `hc-o2`; runs `hc-opt-test`) | exit 0, "make check: all green", "review3: 0 counterexample(s) standing" (real 3:11); also exit 0 at `6d8e1a1`'s code before O2-RANGE (real 4:47) |
| r4: `O2_WORK=<scratch>/work5 HC_CHECK=<main checkout>/checker/.lake/build/bin/hc-check python3 -I bench/o2/run.py` (same runners as below) | exit 0, real 16.9 s; `bench/o2/results.json` rewritten; the tables in §1 and §2 |
| r4: scratch sweep `python3 sweep.py <hc-o2>` (13 flag configurations x trip counts, third CASM interpreter) | 13351 runs, 0 mismatches, real 1:17 |
| `make clean && make check` at `112019e` (builds `hc-opt`, `hc-o2`; runs `hc-opt-test`) | exit 0, "make check: all green"; `hc-opt-test` 21 / 21 passed |
| after the review 3 fixes: `python3 -I bench/o2/run.py` (same runners) | exit 0, real 16.1 s; `bench/o2/results.json` rewritten with the new baselines; the tables above |
| after the review 3 fixes: `O2_RUN=… C0_PYTHON=… python3 -I conformance/forgeries/review3/run.py` | exit 0, "review3: 0 counterexample(s) standing" (the reviewer measured exit 1, 5 standing, at 66dd4c1; after fixes 1 and 2 only, exit 1, 2 standing in C) |
| before review 3: `python3 -I bench/o2/run.py` (runners `o1-run`, `o1-run-fork`, `o2-run` previously built in the session scratch by `cargo build --release --offline` in `bench/o1/runner`, `bench/o1/runner/fork`, `bench/o2/runner`) | exit 0, real 14.41 s; `bench/o2/results.json` unchanged (`git status` clean); every table above |

Logs and the sweep script are in the session scratch directory, not in the repository. These
results need human review before anyone relies on them.
