# O1 status: Cairo 0 parity pilot (hc-opt, path S)

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

This report covers `o1/pilot` as merged into `main`. Measurements were taken on macOS aarch64
(Apple M5 Max) on 2026-12-18. Every number comes from a command listed in
[Commands](#commands).

**Update after the `m1c/*` + `o2/casm` integration (`112019e`).** `python3 -I bench/o1/run.py`
reproduced `bench/o1/results.json` byte for byte, so every number in §2 and §3 stands. What
changed is the certification picture in §4: `check_sound` is now proved for programs with calls
(complete certificates only), registry claims are wired into both producers, and the metered
Sierra→CASM step was re-checked with them. The Sierra→Sierra step is still **UNCHECKED**. The
CASM back end that follows O1 is reported in [O2-status](O2-status.md).

**Update after the r4 integration (`main`).** `python3 -I bench/o1/run.py` reproduced
`bench/o1/results.json` byte for byte (exit 0, real 17.51 s), so §2 and §3 stand. §4 now
reflects `r4/o2check`'s `hc-check o1-loop`, merged: O1-LOOP composed with upstream's unmetered
lowering is checked under a trusted lift; re-run on the integrated tree it accepts 5 of 7 bench
workloads (recurrence and u128_checked are rejected because O1-RANGE fired, which has no rule).
In the integration fuzz runs (800 seeds) it accepted 587 and rejected 76 O1 outputs; the
Sierra→Sierra step on its own and O1-RANGE are still **UNCHECKED**. **Wins certified end to end:
still 0 of 7.**

**Update after review 3 (finding 3).** `bench/o1/cairo0/` gained `jmp`-loop Cairo 0 variants of
recurrence, u128_checked and div12289, which beat the recursive ones (2836, 10520 and 4635 steps
against 3858, 11419 and 9499). Re-running `python3 -I bench/o1/run.py` (exit 0) changed only the
Cairo 0 column: steps geomean against Cairo 0 is now upstream 1.954, fork 1.794, o1 1.55 (was
1.668, 1.532, 1.324), still 0 / 7 at parity. The tables in §2 below are the earlier run; the
current ones are in `bench/o1/results.json`.

**Update after review 4 (findings 2 and 3).** Cairo 0 steps now exclude output I/O
(`bench/o1/c0_run.py` measures each program with `serialize_word(x)` replaced by a tempvar; values
still come from the program as written), and u128_checked gained the hand-inlined variant
`u128_checked_inline` (6614 steps). `python3 -I bench/o1/run.py` (exit 0, real 19.1 s) changed only
the Cairo 0 column: steps geomean against Cairo 0 is now upstream 2.097, fork 1.925, o1 1.663
(o1_peel 1.66), 0 / 7 at parity.

**What was built.** `hs/hc-opt` rewrites upstream's Sierra. The result is then compiled and run
by the **unmodified** upstream 2.19.6 Sierra→CASM compiler and VM (path S, ADR 0010). It
implements two rules: O1-LOOP turns self tail calls into backward jumps, and O1-RANGE removes
checks whose interval facts prove they cannot fail. The design is in
[07 addendum](../spec/07-optimiser.addendum.md) and the certificate format in
[04 O1 addendum](../spec/04-certificates.o1-addendum.md).

**Verdict:**
- No workload reaches Cairo 0 step parity. That depends on `#[inline(never)]` in `div12289`
  (§2, review 2 finding 11).
- Steps geomean against Cairo 0: upstream 1.954, the fork 1.794, o1 1.55 (after review 3's
  stronger baselines; 1.668, 1.532, 1.324 before).
- Range checks are at or below Cairo 0 on every workload.
- **No win is certified.** Every `hc-cert/sierra-opt/v0` certificate is UNCHECKED: no
  `hc-check` entry and no Lean lemma exist for either rule.

## 1. Arms and setup

- **Runtime inputs** (ADR 0009 decision 3). The trip count `n` is an argument of `main`; Cairo 0
  reads it from `program_input`. Unmetered unless stated.
- **Arms:**

  | Arm | What it is |
  |-----|------------|
  | upstream | cairo-lang 2.19.6 |
  | fork | starknet-innovation/cairo `953a81ec1` (2.22.0), same runner source |
  | o1 | `hc-opt --range on --loop stores`, then upstream |
  | o1_peel | `hc-opt --range on --loop peel`, then upstream |
  | o1_loop | the loop rule only |
  | o1_range | the range rule only |
  | Cairo 0 | cairo-lang 0.14.0.1; the strongest non-unrolled variant, with the trip count opaque (`bench/o1/cairo0/`) |

- **Correctness gate.** `run.py` aborts unless every variant matches upstream's status and
  values at the scoreboard `n` and at the differential `n` ∈ {0, 1, 2, 7, 64} (257 for a
  div12289 panic path), and in the metered arm. Outputs are *tested*, not proved.
- **Two different Cairo 0 baselines.** These Cairo 0 numbers are *not* the ones in
  `bench/results/parity-cairo0.json` (the `make bench` scoreboard, [M1-status §8](M1-status.md)).
  That scoreboard uses the `bench/cairo0` variants with compile-time constants (felt_loop 5014
  steps). Here felt_loop is 4016 steps: the stronger variant from
  `docs/research/cairo0-gap/c0-stronger`, with `n` at runtime.

## 2. Per-workload results (steps / range checks / memory holes / bytecode words)

| workload (n) | Cairo 0 best | upstream | fork | o1 | o1 / Cairo 0 | o1 / upstream | o1 / fork |
|---|---:|---:|---:|---:|---:|---:|---:|
| felt_loop (1000) | 4016 / 0 / 0 / 33 | 8011 / 0 / 1 / 24 | 8011 / 0 / 1 / 24 | 6013 / 0 / 1 / 24 | 1.497 | 0.751 | 0.751 |
| fib (1000) | 3017 / 0 / 0 / 33 | 8023 / 1 / 1 / 49 | 8023 / 1 / 1 / 49 | 7027 / 1 / 1 / 52 | 2.329 | 0.876 | 0.876 |
| recurrence (256) | 3858 / 768 / 2 / 45 | 6406 / 1276 / 1 / 152 | 5896 / 1276 / 1 / 150 | 4625 / 766 / 1 / 112 | 1.199 | 0.722 | 0.784 |
| u128_checked (300) | 11419 / 1800 / 0 / 79 | 20124 / 4201 / 2701 / 272 | 12624 / 1501 / 2701 / 222 | 12628 / 1501 / 2701 / 231 | 1.106 | 0.628 | 1.000 (+4 steps) |
| div12289 (256) | 9499 / 1792 / 2 / 83 | 10768 / 1791 / 1 / 261 | 10256 / 1791 / 1 / 259 | 10518 / 1791 / 1 / 265 | 1.107 | 0.977 | 1.026 |
| pedersen_chain (64) | 468 / 0 / 0 / 43 | 654 / 0 / 1 / 29 | 654 / 0 / 1 / 29 | 529 / 0 / 1 / 30 | 1.130 | 0.809 | 0.809 |
| poseidon_chain (64) | 534 / 0 / 0 / 48 | 782 / 0 / 1 / 32 | 782 / 0 / 1 / 32 | 657 / 0 / 1 / 33 | 1.230 | 0.840 | 0.840 |

Steps ratio against Cairo 0, for every arm:

| | upstream | fork | o1_loop | o1_range | o1 | o1_peel |
|---|---:|---:|---:|---:|---:|---:|
| felt_loop | 1.995 | 1.995 | 1.497 | 1.995 | 1.497 | 1.497 |
| fib | 2.659 | 2.659 | 2.329 | 2.659 | 2.329 | 2.328 |
| recurrence | 1.66 | 1.528 | 1.595 | 1.264 | 1.199 | 1.198 |
| u128_checked | 1.762 | 1.106 | 1.736 | 1.132 | 1.106 | 1.106 |
| div12289 | 1.134 | 1.08 | 1.107 | 1.134 | 1.107 | 1.107 |
| pedersen_chain | 1.397 | 1.397 | 1.13 | 1.397 | 1.13 | 1.124 |
| poseidon_chain | 1.464 | 1.464 | 1.23 | 1.464 | 1.23 | 1.225 |
| **geomean** | **1.668** | **1.532** | **1.47** | **1.506** | **1.324** | **1.321** |
| at parity (≤ 1.00) | 0 | 0 | 0 | 0 | 0 | 0 |

**What moved:**
- *Loop rule.* It saves 1 to 2 steps per iteration. For example felt_loop drops from 8 to 6
  steps per iteration, and fib from 8 to 7.
- *Range rule.* Range checks go to Cairo 0 level or below: recurrence 766 against 768,
  u128_checked 1501 against 1800, div12289 1791 against 1792.

**What did not move, and why:**
- *Re-push of loop-carried values.* This needs stack allocation (07 addendum A.5) or path C.
- *The `jnz` + `jump` pair.* Sierra cannot express a conditional backward branch.
- *Holes.* u128_checked still has 2701 holes against 0 in Cairo 0.

**Benchmark caveat (review 2, finding 11).** `bench/o1/workloads/div12289.cairo` marks
`reduce` `#[inline(never)]`, while the Cairo 0 variant keeps its call. Without the attribute,
at n = 256 with the same values (`[44560970, 1632310]`):
- upstream takes 8976 steps, 0.945 of Cairo 0's 9499;
- o1 takes 8726 steps, 0.919.

Both would then be at parity. The attribute makes parity harder, so the scoreboard does not
inflate a win. But the "no workload reaches parity" verdict rests on it. The scoreboard keeps
the attribute until both sides are inlined alike.

**Regressions:**
- *Against the fork.* o1 is slower on div12289 (+2.6 %) and on u128_checked (+4 steps).
  `peel` ties the fork on u128_checked at 12624.
- *`stores` mode at n = 0 or 1.* o1 is slower than upstream on every looping workload (for
  example fib 23 → 27 steps at n = 0). `peel` is never slower than upstream on any
  differential input.
- *`stores` mode needs more gas than upstream on small inputs.* See §3.
- *Bytecode growth.* It grows by +0 to +4 words with `stores` and by +11 to +110 with `peel`
  (div12289: 261 → 371).

## 3. Metered arm (`--gas --allow-metered`; available gas 10^12; steps / gas consumed)

| workload (n) | upstream | o1 (relation) | o1_peel (relation) |
|---|---:|---:|---:|
| felt_loop (1000) | 13024 / 1372370 | 11028 / 1172770 (gas-excess) | 11024 / 1172370 (gas-monotone) |
| fib (1000) | 13032 / 1373240 | 12038 / 1273840 (gas-excess) | 12032 / 1273240 (gas-monotone) |
| recurrence (256) | 7436 / 850810 | 5656 / 637110 (gas-excess) | 5651 / 636610 (gas-monotone) |
| u128_checked (300) | 21330 / 2748040 | 13835 / 1809540 (gas-excess) | 13830 / 1809040 (gas-monotone) |
| div12289 (256) | 11798 / 1323060 | 11549 / 1298160 (gas-excess) | 11543 / 1297560 (gas-monotone) |
| pedersen_chain (64) | 1383 / 401950 | 1260 / 389650 (gas-excess) | 1255 / 389150 (gas-monotone) |
| poseidon_chain (64) | 1511 / 186974 | 1388 / 174674 (gas-excess) | 1383 / 174174 (gas-monotone) |

At the scoreboard n, with 10^12 gas, gas consumed was at or below upstream's in all 14 metered
o1 runs. **That does not hold at small n** (review 2, finding 9).

`conformance/forgeries/review2/run.py` section F measures n ∈ {0, 1, 2, 3} on all 7 workloads.
For each, it bisects upstream's smallest sufficient budget, then runs both o1 arms at that
budget:

| Arm (relation) | Excess gas consumed over upstream | At upstream's smallest budget |
|---|---|---|
| o1 / `stores` (`gas-excess`) | up to +600, for example fib n=0 and div12289 n=1. It becomes negative once the loop runs a few times | **out of gas in 14 / 28** (for example fib n=3 needs 9520 upstream; o1 panics out of gas there) |
| o1_peel / `peel` (`gas-monotone`) | ≤ 0 in 28 / 28 | fits in 28 / 28 |

So `stores` is a **gas regression on short loops**: a budget that suffices for upstream's
build can run out with o1's. The certificate's relation now says so.

**Correction of the relation (review 2, finding 8).** The `stores` certificates used to claim
`gas-bounded-excess`: at most `k` extra `store_temp`s per loop entry, 100 gas each. Measurement
showed one `store_temp` more than `k` on 4 of 7 workloads:
- fib: claimed k = 5, measured 600 at n = 0;
- recurrence: k = 4, measured 500 at n = 1;
- u128_checked: k = 4, measured 500 at n = 0;
- div12289: k = 5, measured 600 at n = 1.

`hc-opt` does not lower Sierra, so it cannot cost what upstream's gas solver adds around the new
loop entry. The claim is therefore withdrawn. The relation is now **`gas-excess`**: no bound,
with the entry-store count kept for information only. `peel` keeps `gas-monotone`, which the
sweep above supports at small n. It remains UNCHECKED in general.

The relation in parentheses is what each certificate *claims*; no checker reads it. Gas
batching (07 addendum A.7) is not implemented: each iteration keeps one `withdraw_gas`.

**Upstream lowering is now a precondition (review 2, finding 7).** Over the 49 corpus programs,
`hc-opt --loop stores --range on --allow-metered` rewrote 22. On 5 of them upstream rejected
the output, while hc-opt reported success and wrote a certificate:
- `byte_array` and `u16_math`: "Inconsistent references annotations";
- `loop_break`, `mutual_recursion` and `nested_arrays`: "Unknown ap change".

`hc-opt --lower-with <hc-oracle>` now lowers each output with upstream. If upstream rejects it,
hc-opt refuses: exit 3, with no output and no certificate. Over the corpus that gives 17
rewritten and lowered, 5 refused, 0 reported-but-rejected.

The seven O1 workloads are a set on which the pass happens to work. They are not evidence that
it works in general.

`bench/o1/run.py` passes `--lower-with` in the metered arm. It cannot in the unmetered arm,
because `hc-oracle casm` computes gas metadata; there `o1-run` lowers every output, and the
bench aborts if that fails.

## 4. What is certified and what is UNCHECKED

The pipeline has two steps, and they are in different states:

| Step | Status | Evidence |
|------|--------|----------|
| O1-LOOP composed with upstream's Sierra → CASM (unmetered) | **checked under a trusted lift** (branch `r4/o2check`) | `hc-check o1-loop <upstream.casm> <o1.casm>` checks every O1 loop function against upstream's tail-recursive function (each call one iteration, the self tail call the next iteration) with `checkLoop_sound` (04 o2 addendum O2C.5). Accepts all 7 workloads with `--range off`, and 5 of 7 with `--range on` (recurrence and u128_checked rejected: O1-RANGE removed checks). No accepted mutant out of 570 of 4 workloads. Not the Sierra→Sierra step on its own |
| Sierra → Sierra (`hc-opt`: O1-LOOP, O1-RANGE) | **UNCHECKED** (O1-RANGE; O1-LOOP only as above) | The certificate holds one obligation per rewrite: OBL-O1-LOOP, or OBL-O1-RANGE with rule `downcast-in-range`, `<op>-cannot-wrap`, `u128-mul-high-limb-zero` or `parameter-invariant`. `hc-check` has no `sierra-opt` entry and there are no Lean lemmas, so nothing reads these certificates. Their only support is the differential test of §1 |
| Sierra → CASM, metered o1 output (upstream's compiler) | **checked, `partial`** | For all 21 metered Sierra files (7 workloads × upstream, o1 and o1_peel), `hc-oracle casm` + `hc-oracle gas-meta` + `hc-oracle cert --claims registry` + `hc-check sierra-casm --meta` accepts (re-run at `112019e`). Every certificate is still `partial`, so `check_sound` (now proved with calls, complete certificates only; [M1-status §6](M1-status.md)) does not apply to any of them. Example: felt_loop o1 now has 81 certified statements conditional on 1 uncertified (`array_append`; was 67 conditional on 15 with baseline claims). Uncertified per file ranges from 1 (felt_loop, all three arms) to 13 (recurrence o1_peel); fib o1 is blocked by `int_range_try_new`, `int_range_pop_front`, `array_append` |
| Sierra → CASM, unmetered o1 output (the scoreboard of §2) | **not checked** | `hc-oracle casm` fails on all 14 unmetered files (7 workloads, upstream and o1) with "found an unexpected cycle during cost computation": it computes gas metadata, which these loops do not have. The scoreboard numbers come from `o1-run`, which lowers without gas |

**Wins certified: 0 of 7 workloads.**
- Every step and range-check saving in §2 and §3 depends on the UNCHECKED Sierra→Sierra step.
- What is needed is listed in addendum §O1.6: an `hc-check sierra-opt` entry, Lean lemmas for
  tail-call elimination and interval-transfer soundness, Sierra semantics with calls, and a
  forgery corpus. Of these, only the Sierra semantics with calls now exists (`PStmt.call` and
  `meaning p md`, from `m1c/lean`). No O1-LOOP or O1-RANGE checker rule or meaning-preservation
  proof exists.

| O1 artefact | Certified | UNCHECKED |
|---|---|---|
| `hc-opt` Sierra→Sierra rewrites (O1-LOOP, O1-RANGE), all 7 workloads, all arms | none | all (`hc-cert/sierra-opt/v0` has no reader) |
| `gas-excess` / `gas-monotone` relations | none | both (measured only, §3) |
| Metered Sierra→CASM of upstream / o1 / o1_peel output | 21 / 21 accepted, `partial` (claimed statements only, conditional) | the uncertified statements in each; `check_sound` not applicable (0 complete) |
| Unmetered Sierra→CASM (the scoreboard) | none | all 14 (`hc-oracle casm` cannot lower without gas) |

## 5. Open

- **Remaining step gap.** It comes from per-iteration re-push (A.5, or path C) and from loop
  rotation, which path S cannot express. The O2 pilot (path C) removes most of it on these
  workloads, UNCHECKED ([O2-status](O2-status.md)).
- **Unaddressed.** Gas batching (A.7), holes, and a cost-based choice between `stores` and
  `peel` per loop. Peel avoids the small-n gas regression of §3.
- **hc-opt refuses whole programs.** It refuses a program when upstream rejects any of its
  rewrites, instead of dropping only the offending loop rewrite. The corpus is not in
  `hc-opt-test`; it is covered by `make conform` (review2 run.py section E).
- **Rust gap.** `make bench`'s hairy-cairo arm uses the Rust compiler, which now scores 4 of
  the 11 parity workloads (felt_loop, fib_rec, pedersen_chain, poseidon_chain); the rest need
  `int_range_try_new` or `felt252_dict_new`. hc-opt output is not scored there.
- **Fork runner path.** `bench/o1/runner/fork/Cargo.toml` points at the read-only fork clone by
  absolute scratch path. It must be moved before anyone reuses it.
- **NEEDS-VERIFICATION (Starknet protocol).** These are unverified:
  - whether declared classes may contain backward `jump`s;
  - whether the `BoundedInt` uses are on the allowed-libfunc list;
  - whether the sequencer's Sierra→CASM equals upstream 2.19.6 on such programs;
  - whether the list of gas-observing libfuncs is complete.

  The pilot runs off-chain only.

## Commands

| Command | Result |
|---------|--------|
| `cd bench/o1/runner && CARGO_TARGET_DIR=<scratch>/o1-target cargo build --release --offline`, and the same in `runner/fork` | both finished |
| `python3 -I bench/o1/run.py` (after `make check` built `hc-opt`) | exit 0, real 17.61 s. It reproduced `bench/o1/results.json` byte for byte (`git status` clean afterwards); §2 and §3 tables |
| The same after the review 2 fixes | exit 0, real 15.99 s. The only change to `results.json`: the 7 `certificate_gas_relation` values `gas-bounded-excess` → `gas-excess`. Every step, range-check and gas number is unchanged |
| `O1_RUN=<o1-run> python3 -I conformance/forgeries/review2/run.py --only F` | the §3 small-n sweep: 28 workload × n rows; o1 out of gas at upstream's budget in 14, o1_peel fits in 28 |
| `run.py --only E` | 17 rewritten and lowered, 5 refused (`byte_array`, `loop_break`, `mutual_recursion`, `nested_arrays`, `u16_math`), 0 bad |
| `div12289` without `#[inline(never)]`, upstream and o1 at n = 256 (`o1-run sierra`, `hc-opt --range on --loop stores`, `o1-run run`) | 8976 and 8726 steps |
| `make check` (includes `hc-opt-test`) | exit 0; see [M1-status](M1-status.md) |
| For each workload `w` and variant `v` ∈ {`.gas`, `.gas.o1`, `.gas.o1_peel`}: `hc-oracle casm <w><v>.sierra.json`, `hc-oracle cert`, `hc-check sierra-casm` | 21 / 21 accepted, all `partial` |
| The same for `w` and `w.o1` without gas | 14 / 14 fail in `hc-oracle casm` ("found an unexpected cycle during cost computation") |
| At `112019e`: `python3 -I bench/o1/run.py` | exit 0, real 16.69 s; `results.json` unchanged (`git status` clean) |
| At `112019e`: for the 21 metered files, `hc-oracle casm`, `hc-oracle gas-meta`, `hc-oracle cert --claims registry`, `hc-check sierra-casm … --meta` | 21 / 21 accepted, all `partial`; felt_loop o1 81 certified conditional on 1 uncertified |

## Review 2 findings that concern O1

| # | Finding | Status |
|---|---------|--------|
| 7 | hc-opt emits Sierra that upstream rejects on 5 corpus programs | **fixed**: `--lower-with` refuses such output (§3) |
| 8 | `gas-bounded-excess` is false on 4 of 7 workloads | **fixed**: the claim is withdrawn and the relation is now `gas-excess` (§3) |
| 9 | On small budgets, o1 runs out of gas where upstream succeeds | **documented** and gated: §3 and run.py F (`peel` must fit; `stores` may not claim a bound) |
| 11 | `#[inline(never)]` decides the div12289 parity verdict | **documented** (§2) |

The full table is in [M1-status §9](M1-status.md).

Logs and work files are in the session scratch directory, not in the repository.

These results need human review before anyone relies on them.
