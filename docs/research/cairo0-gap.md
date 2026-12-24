# The Cairo 0 gap: what separates modern Cairo from Cairo 0, and what closes it

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

Status: research note, 2026-12-17, branch `eff/cairo0`. Inputs:

- the Cairo 0 baseline suite, `bench/cairo0/` (commit `7cbaa43`): eleven workloads in modern
  Cairo and Cairo 0, run on upstream cairo-lang 2.19.6, the starknet-innovation fork
  (`953a81ec1`, 2.22.0) and cairo-lang (python) 0.14.0.1;
- the overhead census profiler and classifier, `rs/hc-oracle/src/census.rs` and
  `docs/research/overhead-census/classify.py` (commit `8c645fa`);
- the prior-art catalogue, `docs/research/prior-art.md` (commit `f3b081a`), whose technique ids
  (R1, A3, M1, ...) are used below.

New in this note: the census profiler run on the **eleven baseline workloads themselves**, so the
gap of each baseline row is decomposed by overhead class; and two hand-scheduled target CASM shapes
run on the Cairo 0 VM, which show how far below Cairo 0 a loop-native backend can go.

Reproduce everything in this note:

```
WORK=<scratch> CAIRO0_VENV=<venv with cairo-lang 0.14.0.1> docs/research/cairo0-gap/run.sh
```

It writes `docs/research/cairo0-gap/bench-census.json` (per-class census of the modern workloads,
both gas arms), `shapes.json` (the target shapes) and `gap.json` (the joined tables below). The run
that produced the committed files regenerated `bench-census.json` byte-identically from a second
scratch directory. `gap.py` asserts that the census step counts equal the baseline suite's step
counts for every workload in both arms, and that the target shapes return the baseline outputs.

Numbers marked **ESTIMATE** are arithmetic on measured class totals with stated assumed fractions.
They are not measurements. Everything else comes from the commands above.

## 1. The gap, per workload (no gas metering)

Cells: `steps / range-check instances / memory holes / bytecode felts`. "C0" is the cheaper of the
standard-library and expert Cairo 0 variants. Source: `bench/cairo0/results.json`.

| workload | C0 best | upstream 2.19.6 | fork 953a81e | up / C0 | fork / C0 | gap steps (up) | gap steps (fork) |
|---|---:|---:|---:|---:|---:|---:|---:|
| felt_loop | 5014 / 0 / 0 / 30 (expert) | 7003 / 0 / 1 / 38 | 7003 / 0 / 1 / 38 | 1.397 | 1.397 | 1989 | 1989 |
| fib | 4013 / 0 / 0 / 25 (expert) | 8024 / 1 / 1 / 51 | 8024 / 1 / 1 / 51 | 2.000 | 2.000 | 4011 | 4011 |
| fib_rec | 177718 / 0 / 10946 / 38 | 177708 / 0 / 10947 / 41 | 177708 / 0 / 10947 / 40 | 1.000 | 1.000 | -10 | -10 |
| u128_checked | 9617 / 1200 / 0 / 68 | 20125 / 4201 / 2701 / 274 | 12625 / 1501 / 2701 / 224 | 2.093 | 1.313 | 10508 | 3008 |
| u256_arith | 8280 / 1120 / 0 / 203 | 5334 / 1089 / 394 / 443 | 5038 / 1089 / 362 / 426 | 0.644 | 0.608 | -2946 | -3242 |
| div12289 | 7961 / 1280 / 2 / 72 (expert) | 10769 / 1791 / 1 / 263 | 10257 / 1791 / 1 / 261 | 1.353 | 1.288 | 2808 | 2296 |
| recurrence | 3857 / 768 / 2 / 44 (expert) | 6407 / 1276 / 1 / 154 | 5897 / 1276 / 1 / 152 | 1.661 | 1.529 | 2550 | 2040 |
| array_sort | 100923 / 3907 / 62 / 200 | 94894 / 4161 / 2947 / 526 | 69040 / 4099 / 2 / 485 | 0.940 | 0.684 | -6029 | -31883 |
| dict_transfers | 8075 / 416 / 0 / 438 | 8136 / 1204 / 761 / 911 | 6664 / 628 / 937 / 879 | 1.008 | 0.825 | 61 | -1411 |
| pedersen_chain | 465 / 0 / 0 / 34 (expert) | 587 / 0 / 1 / 38 | 586 / 0 / 1 / 36 | 1.262 | 1.260 | 122 | 121 |
| poseidon_chain | 531 / 0 / 0 / 39 (expert) | 717 / 0 / 1 / 31 | 714 / 0 / 1 / 42 | 1.350 | 1.345 | 186 | 183 |
| **total steps** | 326454 | 339704 | 303556 | 1.041 | 0.930 | | |
| **geomean of ratios** | | | | **1.268** | **1.139** | | |

With gas metering on (automatic `withdraw_gas`, `--available-gas 2**40`) the geomean is worse;
per-workload ratios are in `bench/cairo0/README.md` (2.2x to 3.2x on tight loops). Pedersen and
Poseidon instances are 64 in every arm. The Cairo 0 sides of array_sort and dict_transfers make a
function call per comparison and are upper bounds on Cairo 0, not its optimum.

Two observations frame the rest:

1. The fork already closes most of the range-check and hole gap on two rows (u128_checked
   4201 -> 1501 range checks; array_sort 2947 -> 2 holes) but **none** of the loop-shape gap
   (felt_loop, fib, pedersen_chain, poseidon_chain are unchanged). The prior art never worked on
   loop shape or layout in the default build (prior-art.md §4.4, §6.2, §6.3). (Review correction:
   the fork does have opt-in loop work, not measured here: stack loops that peel the first
   iteration and emit a backward Sierra `jump` to a `withdraw_gas` header, `5c58057`, prior art
   M1; iteration pairing, `8d59394`; grouped metering, M2. "Never worked on loop shape" was an
   overclaim.)
2. **Every workload here has constant inputs.** A compiler that constant-folds `main` would make
   every ratio meaningless. The scoreboard must therefore run kernels on inputs the compiler cannot
   see (ADR 0009, REQ-EFF-3).

## 2. The gap, decomposed by overhead class

Upstream 2.19.6, no-gas arm, steps per class from `bench-census.json` (classes as defined in
`overhead-census.md` §3). Every row sums exactly to the upstream step count above.
`loop_rec` is the part of `frame` spent on `call`/`ret` of loops lowered to recursion.

| workload | range_check | panic | copies_align | frame (loop_rec) | u256_limbs | array_box | bounds_check | bounded_int | gas | useful |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| felt_loop | 0 | 0 | 5 | 2003 (2002) | 0 | 0 | 0 | 0 | 0 | 4995 |
| fib | 3 | 0 | 2012 | 2003 (2002) | 0 | 0 | 0 | 0 | 0 | 4006 |
| fib_rec | 0 | 0 | 43784 | 43783 (0) | 0 | 0 | 0 | 0 | 0 | 90141 |
| u128_checked | 3303 | 904 | 3009 | 1203 (602) | 7200 | 0 | 0 | 1800 | 0 | 2706 |
| u256_arith | 595 | 68 | 1110 | 195 (66) | 3040 | 0 | 0 | 0 | 0 | 326 |
| div12289 | 4605 | 4 | 2313 | 1027 (514) | 0 | 0 | 0 | 768 | 0 | 2052 |
| recurrence | 2554 | 4 | 1030 | 515 (514) | 0 | 0 | 0 | 765 | 0 | 1539 |
| array_sort | 18246 | 11 | 35293 | 8451 (8450) | 0 | 8449 | 315 | 192 | 0 | 23937 |
| dict_transfers | 1105 | 23 | 796 | 201 (198) | 1536 | 0 | 0 | 0 | 103 | 4372 |
| pedersen_chain | 0 | 0 | 73 | 131 (130) | 0 | 0 | 0 | 0 | 0 | 383 |
| poseidon_chain | 0 | 0 | 136 | 131 (130) | 0 | 0 | 0 | 0 | 0 | 450 |
| **all 11 (339704)** | 9.0 % | 0.3 % | 26.4 % | 17.6 % | 3.5 % | 2.5 % | 0.1 % | 1.0 % | 0.0 % | 39.7 % |

(`enum_encoding` is 0 on every row and omitted. `dict_transfers` keeps 103 gas steps without auto
gas because `felt252_dict_squash` withdraws gas internally.)

Reading the rows against the Cairo 0 code:

- **felt_loop.** The useful work (4995) already equals Cairo 0 expert (5014). The whole gap is the
  2002 `call`/`ret` steps of the loop lowered to recursion.
- **fib.** Two steps per iteration of `frame` and two of `copies_align` (re-pushing the loop state
  for the recursive call) against Cairo 0's single `a' = b` copy. The `IntRange` counter costs 2
  useful steps per iteration where Cairo 0 spends 2 (decrement, `jnz`).
- **fib_rec.** Genuine recursion: Cairo 0 pays the same frame and copies. Parity already holds.
- **u128_checked.** The largest relative gap. `u256_limbs` here is `u128_mul_guarantee_verify`
  (6900 steps, 2700 range-check cells) for `t.into() * 1000003` with `t < 2^64`: the product fits
  in 84 bits, so a range fact turns a 128x128 multiply into a felt multiply plus one check (R1,
  D2). The 2700 holes are `branch_align` padding (9 cells per iteration).
- **div12289, recurrence.** `range_check` + `bounded_int` are 5373 and 3319 steps. Cairo 0 uses 3
  cells per division (`assurance/shifted.casm` shape in the challenge); upstream uses 7 and 5 per
  iteration. Facts available: `x < 12289` after `% 12289`, so `x * 65537 + 23 < 2^30` cannot
  overflow u32 (R1, R7, D1).
- **array_sort.** Modern already wins (0.940 upstream, 0.684 fork). Copies are 37 % of steps:
  16013 steps of `fat_pointer_copy` re-push the array every iteration. 2946 holes are
  `branch_align`; the fork removes them.
- **pedersen_chain, poseidon_chain.** As felt_loop: the gap is the loop frame (130) plus loop-state
  copies.

### 2.1 Gas arm

With automatic gas, the extra steps are almost entirely the `gas` class, plus `panic` where gas
makes a recursive function able to fail:

| workload | extra steps with gas | of which gas | of which panic | range-check cells charged to gas |
|---|---:|---:|---:|---:|
| felt_loop | 5013 | 5009 | 4 | 1001 |
| fib | 5009 | 5009 | 4 | 1001 |
| fib_rec | 218909 | 153237 | 65672 | 21891 |
| u128_checked | 1206 | 1266 | 904 | 301 |
| div12289 | 1030 | 1127 | 4 | 257 |
| recurrence | 1030 | 1073 | 4 | 257 |
| array_sort | 21064 | 25004 | 137 | 4225 |
| dict_transfers | 404 | 504 | 25 | 99 |
| pedersen_chain | 731 | 725 | 4 | 65 |
| poseidon_chain | 729 | 725 | 4 | 65 |
| u256_arith | 134 | 143 | 68 | 33 |

(The class columns can exceed the arm difference because the classifier charges shared
range-check-pointer threading to `gas` in proportion; see `overhead-census.md` §3, "known
approximations". u128_checked's panic is 904 in both arms: the kernel can panic on overflow
regardless of gas.)

## 3. Mechanisms, and how much each can close

Five mechanisms act on the measured classes. For each, the **pool** is the measured class total;
the removal fractions are **ESTIMATES**, stated in `gap.py` (`ASSUMED_FRACTIONS`) so that anyone
can change them and re-run. They will be replaced by measurement in the milestone that implements each mechanism (REQ-EFF-9).

| mechanism | acts on | assumed fraction removed (low, high) | why that range |
|---|---|---|---|
| loop-native back edges (M-LOOP) | `frame.loop_recursion` | 1.0, 1.0 | a rotated loop puts the back edge on the loop test's own `jnz`, so `call` + `ret` (2 steps) go and nothing replaces them; measured on the Cairo 0 VM by the expert variants (felt_loop, fib) |
| global ap/fp allocation (M-LAYOUT) | `copies_align` | 0.25, 0.75 | loop-invariant values (`n`, array fat pointers) stay in the caller's frame; `branch_align` padding goes when both arms have equal ap-change by construction; copies needed by a real consumer stay |
| fact domain (M-FACTS) | `range_check`, `bounded_int`, `bounds_check` | 0.25, 0.75 | checks whose success is implied by a dominating fact disappear; checks on input-reachable overflow stay (Cairo semantics) |
| panic outlining / no-panic proofs (M-PANIC) | `panic` | 0.0, 1.0 | 0 when the panic is reachable from inputs and the encoding is not changed; 1 when no-panic is proved |
| limb fusion and superoptimised bodies (M-LIMB) | `u256_limbs` | 0.0, 0.3 | conservative; u128_checked is under-credited (its limb class is removable by a range fact, see §2) |

Totals over the seven workloads where upstream is slower than Cairo 0 by more than 5 %
(felt_loop, fib, u128_checked, div12289, recurrence, pedersen_chain, poseidon_chain; summed gap
22174 steps):

| mechanism | pool (measured) | removed, low (ESTIMATE) | removed, high (ESTIMATE) | share of the 22174-step gap, low..high (ESTIMATE) |
|---|---:|---:|---:|---:|
| M-LOOP | 5894 | 5894 | 5894 | 27 %..27 % |
| M-LAYOUT | 8578 | 2144 | 6434 | 10 %..29 % |
| M-FACTS | 13798 | 3450 | 10348 | 16 %..47 % |
| M-PANIC | 912 | 0 | 912 | 0 %..4 % |
| M-LIMB | 7200 | 0 | 2160 | 0 %..10 % |

Projected steps per workload (ESTIMATE; `gap.json` `estimate`): upstream steps minus the removals.

| workload | C0 | upstream | projected, best | projected, worst | ratio best..worst (ESTIMATE) |
|---|---:|---:|---:|---:|---:|
| felt_loop | 5014 | 7003 | 4997 | 5000 | 0.997..0.997 |
| fib | 4013 | 8024 | 4511 | 5518 | 1.124..1.375 |
| fib_rec | 177718 | 177708 | 144870 | 166762 | 0.815..0.938 |
| u128_checked | 9617 | 20125 | 10375 | 17495 | 1.079..1.819 |
| u256_arith | 8280 | 5334 | 3010 | 4841 | 0.364..0.585 |
| div12289 | 7961 | 10769 | 4486 | 8334 | 0.563..1.047 |
| recurrence | 3857 | 6407 | 2628 | 4805 | 0.681..1.246 |
| array_sort | 100923 | 94894 | 45898 | 72933 | 0.455..0.723 |
| dict_transfers | 8075 | 8136 | 6028 | 7463 | 0.747..0.924 |
| pedersen_chain | 465 | 587 | 402 | 439 | 0.865..0.944 |
| poseidon_chain | 531 | 717 | 485 | 553 | 0.913..1.041 |
| **geomean** | | 1.268 | | | **0.741..1.015** |

What this says: the five mechanisms, with no unrolling and no change of algorithm, bring the
geomean to roughly parity in the pessimistic case and about 0.74 in the optimistic one (ESTIMATE).
fib and u128_checked stay above 1.0 even in the optimistic case; in the pessimistic case
div12289, recurrence and poseidon_chain also stay above 1.0 (five rows). Against the stronger
Cairo 0 references of §3.2 felt_loop also misses parity in both cases. The fib_rec best case is optimistic:
Cairo 0 pays the same copies there, so the layout fraction is unlikely to be reached on genuine
recursion.

### 3.1 Below the Cairo 0 baseline variants: target shapes measured on the Cairo 0 VM

Parity is not the goal; "better than Cairo 0" needs shapes a Cairo 0 programmer rarely writes.
Two hand-scheduled CASM shapes, written in Cairo 0 assembly syntax so the same VM runs them
(`docs/research/cairo0-gap/shapes/`), return the baseline outputs:

| workload | C0 expert | target shape | steps | holes | bytecode | ratio vs C0 |
|---|---:|---|---:|---:|---:|---:|
| fib | 4013 | `fib_unroll8.cairo` | 1263 | 0 | 31 | **0.315** |
| felt_loop | 5014 | `felt_loop_unroll8.cairo` | 2513 | 0 | 51 | **0.501** |

- `fib_unroll8`: the body is unrolled 8 times; the `a' = b` copy disappears because consecutive
  values are already adjacent on the ap stack, and the counter is tested once per 8 iterations.
  10 steps per 8 iterations against Cairo 0 expert's 32.
- `felt_loop_unroll8`: unrolled 8 times with the affine rewrite `z_j = acc_j + c_j` (constants
  `c_j` fixed at compile time) so each iteration is one multiply and one add with `i` held in one
  cell. 20 steps per 8 iterations against 40.

These are existence proofs, not compiler output. They are also **valid Cairo 0 programs**: a
Cairo 0 expert who unrolls by hand gets the same numbers. So they show headroom below the
baseline variants, not that modern Cairo can beat what Cairo 0 can express. Against the stronger
non-unrolled references of §3.2 the ratios are 0.419 (fib) and 0.626 (felt_loop). They show the mechanism the optimiser needs:
**unrolling with a certified remainder** (1000 is a multiple of 8; the general case needs a
remainder loop, UNMEASURED), plus **algebraic rewriting of felt252 recurrences** (felt252 is a
field, so the identity holds for every input). Both grow bytecode (31 and 51 felts against 25 and
30); the cost model must trade that off (REQ-EFF-10). On Starknet these shapes are only reachable
if they can be expressed in Sierra that the protocol's own compiler lowers this way, which is
**NEEDS-VERIFICATION** and probably not possible for the loop shape (ADR 0010).

### 3.2 Stronger Cairo 0 references (review finding, 2026-12-17)

The expert variants of fib and felt_loop are not the cheapest non-unrolled Cairo 0. Two more
variants, in `docs/research/cairo0-gap/c0-stronger/`, run by `run.sh` into `c0-stronger.json`,
return the reference outputs on the Cairo 0 VM:

| workload | baseline best (variant) | stronger variant | steps | holes | bytecode | per iteration |
|---|---:|---|---:|---:|---:|---|
| fib | 4013 (fib_expert) | `fib_ap3.cairo` | 3014 | 0 | 26 | 3 (add, decrement, `jnz`): the frame `[a, n, b, n']` makes the `a' = b` copy unnecessary |
| felt_loop | 5014 (felt_loop_expert) | `felt_loop_affine.cairo` | 4012 | 0 | 25 | 4 (mul, add, increment, `jnz`): `w = acc + 500`, `j = i - 1000` gives `w' = 3w + j` with `j` as the loop test |

Re-based on these (arithmetic on measured figures, `results.json` and `c0-stronger.json`):

- upstream ratios: fib 8024 / 3014 = 2.662, felt_loop 7003 / 4012 = 1.746; geomean over the
  eleven rows 1.328 upstream (was 1.268), 1.193 fork (was 1.139), 1.895 upstream+gas, 1.716
  fork+gas;
- projected (ESTIMATE): felt_loop 1.246, fib 1.497..1.831; geomean 0.776..1.063 (was
  0.741..1.015);
- target shapes: fib 1263 / 3014 = 0.419, felt_loop 2513 / 4012 = 0.626.

Consequences: (1) M-LOOP alone does not reach parity on felt_loop; it also needs the felt252
affine rewrite (§3.1), which is therefore a parity mechanism, not only a below-Cairo-0 one.
(2) Under ADR 0009 decision 2 ("the reference only gets cheaper") these variants should become
the references; the tables above and the M5+ targets (fib ≤ 0.35, felt_loop ≤ 0.55, defined
against the old expert variants) must be re-based when that happens. fib ≤ 0.35 of 3014 is 1055
steps, below the measured unroll-by-8 shape (1263). The other workloads' Cairo 0 sides were not
re-optimised in this review; they may have similar slack (UNMEASURED).

## 4. Where each mechanism applies: Starknet contracts vs off-chain programs

This depends on who compiles Sierra to CASM. As we understand it, the Starknet sequencer compiles
the declared Sierra itself (`01-compat` §1.2, **NEEDS-VERIFICATION**). If so:

| mechanism | O-LIR (declared Sierra, on-chain) | Proof-carrying CASM (off-chain) |
|---|---|---|
| M-FACTS | yes, by emitting `bounded_int_*` and dropping provably redundant checked ops | yes |
| M-PANIC | partly: a proved no-panic function returns plain values | yes |
| M-LIMB | partly: fewer or narrower limb libfuncs | yes, plus fused bodies |
| M-LAYOUT | only as far as Sierra statement order steers upstream's store placement | yes |
| M-LOOP | partly, **NEEDS-VERIFICATION**: Sierra can express a backward `jump` to a `withdraw_gas` header (the fork's opt-in stack loops, `5c58057`, prior art M1), and upstream 2.19.6's gas solver allows cycles broken by a `withdraw_gas` success branch (`cairo-lang-sierra-gas` `compute_costs.rs`, comment at line 553). Whether the sequencer accepts such declared Sierra is unverified; the per-iteration withdrawal stays | yes |
| gas batching (M-GAS) | only within what Sierra's cost model accepts (one withdrawal per cycle remains) | yes; zero when the program is not metered |
| unrolling, affine rewrites | the rewrite yes; the CASM shape depends on upstream | yes |

Off-chain targets (stwo-cairo programs, bootloader, `#[executable]`) can use every column. That is
why ADR 0010 adds a direct LIR -> CASM path with its own certificate.

## 5. Recommendations, in order

1. Scoreboard first (ADR 0009): parity ratio per metric, opaque inputs, both arms (contract and
   off-chain), and the target shapes as a third reference column ("Cairo 0 frontier").
2. M-FACTS over LIR (REQ-EFF-4): it closes the largest pool on the workloads with the worst ratios
   (u128_checked, div12289, recurrence) and is the only large mechanism that also helps on-chain.
3. M-LOOP and M-LAYOUT in the proof-carrying CASM backend (REQ-EFF-5, REQ-EFF-6): together they
   close felt_loop, fib, pedersen_chain and poseidon_chain to parity (ESTIMATE) and are the only
   route below Cairo 0.
4. Unrolling and felt252 algebraic rewrites as certified e-graph rules (REQ-EFF-7): the measured
   target shapes show 0.315x to 0.501x on the two loops where they apply.
5. Gas batching with proofs (REQ-EFF-8), behind the gas-relation policy the prior art showed is
   needed (`prior-art.md` §4.1).

## 6. Caveats

- Class attribution follows `classify.py`; the `gas` class is an upper bound where gas and integer
  checks share the range-check pointer (`overhead-census.md` §3).
- Proving cost (trace cells) per class is UNMEASURED: the cost table is uncalibrated. Holes,
  range checks and steps are reported separately; no combined figure is claimed.
- The Cairo 0 baselines for array_sort and dict_transfers are not optimal Cairo 0.
- The target shapes are hand-written and use the constant trip count 1000; remainder handling and
  runtime trip counts are UNMEASURED.
- The Cairo 0 inputs to u128_checked and div12289 (`1000 * i + 5`, `16777213 * i + 12345`) are
  computed as felts without the u64 / u32 checks the modern source performs; this is allowed by
  the README rule (provable from the program text, `i < 300`, `i < 256`) and is now stated in the
  file headers. Once inputs are opaque (REQ-EFF-3) that elision is no longer available to either
  side and the references must be re-measured.
- Starknet protocol claims (who compiles Sierra to CASM, gas rules for cycles, class-hash
  consequences) are **NEEDS-VERIFICATION** against protocol documentation and sequencer source.

Review reminder: a human must review this note before anyone relies on it.
