# O2 status: CASM back end for O1 loops (path C pilot)

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

This report covers `o2/casm` as merged into `main` (`112019e`), the review 3 fixes (`6c7e01a`), and
the r4 work as integrated on `main` (`r4/o2perf`'s rewrites and `r4/o2check`'s checker and
fuzzer; §1-§4 restated after the integration runs). Measured on macOS aarch64 (Apple M5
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

**Verdict (after review 4, supersedes the r4 verdict kept below):**
- Steps geomean against the strongest Cairo 0 variant: **1.1146**, at parity on **1 / 7**
  workloads as run.py rounds (felt_loop 4013 vs 4011, ratio 1.0005), **0 / 7 strictly**. The r4
  figures (1.0383, 6 / 7) rested on a weaker u128_checked baseline (a call per iteration; the
  hand-inlined kernel takes 6614 steps, not 10515) and on Cairo 0 counts that paid 5 steps of
  `serialize_word` the modern arm does not (review 4 findings 2 and 3). Cairo 0 steps now exclude
  output I/O (`bench/o1/c0_run.py`).
- Per workload (O2 / Cairo 0 steps): felt_loop 4013 / 4011, fib 3025 / 3012, recurrence 2840 /
  2831, u128_checked 9629 / 6614 (1.456), div12289 6696 / 4627 (1.447), pedersen_chain 465 / 463,
  poseidon_chain 530 / 529.
- O2-RANGE is **off by default** (finding 4: on a raw input outside the declared type it changed
  behaviour). With `--range` (`o2_range`): geomean 1.1137 (fib 3017, recurrence 2835,
  u128_checked 9623, div12289 6691); reported apart, not as the headline.
- The INLINE + COPY miscompile is **fixed** (finding 1, below): the review's two shapes and the
  four pinned fuzz seeds agree with upstream.
- `hc-check casm-o2` accepts the default O2 on **5 / 7** workloads (all but u128_checked and
  div12289, where O2-INLINE fired and casm-o2 has no INLINE rule); `o2_checked` on 7 / 7
  (geomean 1.1821). **Nothing is certified end to end** (§3).

## Review 4 findings (integration of r4, `1a3aeb2`)

Counterexamples: `conformance/forgeries/review4/` (merged from `review/r4`, `9fd9b36`).
`regress.py` replays the fixed ones in `make conform` (15 s without `C0_PYTHON`); `run.py` is the
full adversarial run (about 20 minutes, not in the gate).

| # | Severity | Finding | Status | Fix | Regression test (fails before, passes after) |
|---|---|---|---|---|---|
| 1 | HIGH | Full O2 miscompiles `for i in 0..n { a = kernel(a, i) }` (b12: n=1 gives 4, not 3) and a22 (u128_checked shape with a tuple return), every n >= 1; INLINE + COPY | **fixed** | O2-COPY deleted the kernel's argument copy of `i`, an IV exit copy; after the IV rewrite `i`'s slot holds `d`, so the kernel read `d`. `plan` (`Loop.hs`) now refuses any deleted copy or pointer fold that reads the IV or affine slot or is one of the IV's own instructions | `regress.py` 1: b12, a22 under `o2`, `--no-inline`, `--no-mid-copies` against upstream (before: b12 and a22 `o2` MISCOMPILE; after: agree). The four pinned fuzz seeds (163, 318, 1222, 1321) now agree for n in 0..40 under `o2-run` and are `ok` cases in `hc-opt-test` |
| 2 | HIGH | u128_checked's Cairo 0 baseline keeps a call per iteration; inlined by hand it takes 6619 steps (6614 without I/O), not 10520 | **fixed** | `bench/o1/cairo0/u128_checked_inline.cairo` added to both runners' variant lists; status restated | `regress.py` D (static: the variant is in `bench/o2/results.json`; with `C0_PYTHON`: no review-4 variant beats the committed best) |
| 3 | MEDIUM | Cairo 0 steps include `serialize_word` (5 steps) that the modern arm does not pay | **fixed** | `bench/o1/c0_run.py` reports steps of the program with each `serialize_word(x)` replaced by a tempvar (`--with-io` for the old count); values still from the program as written | `regress.py` D: every Cairo 0 row must say `output_io: excluded`; re-measured: fib 3012, recurrence 2831, felt_loop 4011, pedersen 463, poseidon 529, equal to the review's `_noser` files |
| 4 | MEDIUM | O2-RANGE changes behaviour on raw inputs outside the declared type (a02, n = P - 1: upstream `success [0]` in 24 steps, O2 never finishes) | **fixed by default** (opt-in) | O2-RANGE off unless `hc-o2 --range`; bench reports it as `o2_range`. Whether Starknet entry-point Serde guarantees the type is NEEDS-VERIFICATION | `regress.py` 4: a02 under the default O2 configurations agrees with upstream at n = P - 1 and 2^128 (before: timeout after 20 s on all three) |
| 5 | MEDIUM | casm-o2 accepts IR that cannot be assembled (`inc_ap` on `call` / `ap +=`) and its lift ignores that `ap++` | **fixed** | `parseIns` (`checker/.../Opt/Casm.lean`) rejects `inc_ap` on `call`, `ret` and `ap +=`; LIFT-7 in the 04 addendum states the remaining trusted assembly step | `regress.py` 5: `inc_ap` set on every call, ret and `ap +=` of the 7 workloads' `o2_checked` output, 87 mutants, all rejected "not encodable", genuine outputs accepted (before: 0 / 87 rejected that way; the review found 25 accepted that crash the assembler) |
| 6 | MEDIUM | casm-o2 on b09 (66-instruction u64 loop) ran to 49 GB, killed after 119 s | **fixed** | `explore` (`Opt/Exec.lean`) refuses a path longer than its function's code (a segment is acyclic, so it loops without reaching the cut) and caps each segment at 1000000 visited instructions; both only refuse | `regress.py` 6: every b09 configuration gets a verdict within 60 s (now: rejected in 1.5 s at 41 MB, "a path loops without reaching the cut point"; before, measured this session with the visit cap alone: no verdict after 118.85 s, 51356499968 bytes RSS) |
| 7 | LOW | `check_sound` on the 13 complete programs says nothing about array contents (11 contain `array_append`) | **documented** | caveat next to "check_sound applies" in M1-status | none (not exploitable: 17393 mutants rejected, review section A) |
| 8 | LOW | casm-o2 rejects every function with a jump table (`enum_match` over 3+ variants) | **open** | none | none |
| 9 | LOW | O1 emits Sierra upstream rejects (b02: "Inconsistent references annotations") | **open** (loud, review 2 finding 7 class) | none | none |
| 10 | INFO | Gas metadata amounts are upstream's solver output, trusted (hash-bound) | **open** (known) | none | none |

### Verdict (r4, superseded)

**Verdict (r4):**
- Steps geomean against the strongest Cairo 0 variant: **1.0383** (review 3's O2 1.1165, O1
  1.5505, fork 1.7945, upstream 1.9545). The <= 1.00 target is **not** met on the geomean,
  because of div12289.
- At or below Cairo 0 steps on **6 / 7** workloads: felt_loop 4013 vs 4016, **fib 3017 vs 3017
  (equal)**, **recurrence 2835 vs 2836**, **u128_checked 9623 vs 10520**, pedersen_chain 465 vs
  468, poseidon_chain 530 vs 534. div12289 is at **1.444** (6691 vs 4635), from 1.94.
- Range checks at or below Cairo 0 on every workload; O2-RANGE saves one more on fib, recurrence,
  u128_checked and div12289 (one per run, not per iteration).
- **Nothing is certified end to end** (§3). The O2 step is now *checked under a trusted lift*
  (`hc-check casm-o2`) for every rewrite except O2-INLINE, O2-RANGE and O2-DEADRET. The fully
  checked configuration (`o2_checked`: those three off) scores **1.1021**, 3 / 7 at parity; the
  full O2's output is accepted on 3 / 7 workloads (felt_loop, pedersen_chain, poseidon_chain).
  The O1 step before it is checked (through upstream's lowering) only where O1-RANGE removed
  nothing.
- **The full O2 miscompiles** (integration fuzz run, §3): 4 of 800 generated programs (seeds
  163, 318, 1222, 1321), each needing O2-INLINE and O2-COPY together. `hc-check casm-o2`
  rejects all four. `o2_checked` had 0 miscompiles and 663 / 663 checker acceptances on the
  same seeds. The bench workloads' outputs agree with upstream on every `n` tested.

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

Measured on integrated `main`: `python3 -I bench/o2/run.py` (now with an `o2_checked` variant),
then `hc-check casm-o2 <o1.casm> <variant.casm> <variant.cert>` on every variant's output, and
`hc-check o1-loop <upstream.casm> <o1.casm>` with upstream's CASM from `o2-run casm`.

| Step | Status | Evidence |
|---|---|---|
| Cairo → Sierra (upstream) | trusted | upstream 2.19.6 |
| Sierra → Sierra (O1, `hc-opt`) | **UNCHECKED** on its own | `hc-cert/sierra-opt/v0` has no `hc-check` entry and no Lean lemma ([O1-status §4](O1-status.md)) |
| O1-LOOP composed with upstream's unmetered lowering | **checked under a trusted lift** where O1-RANGE removed nothing | `hc-check o1-loop`: 5 / 7 bench workloads accepted (recurrence and u128_checked rejected: O1-RANGE has no rule) |
| CASM → CASM, loop rewrite incl. FRAME, AFFINE, IV, CONST, ROTATE, EXITDUP, BOUND, COPY, PTR | **checked under a trusted lift** | `hc-check casm-o2` accepts every variant up to `o2_checked` on all 7 workloads (table below), and every single-rewrite ablation on the 7 hc-opt-test fixtures. Proof: `checkLoop_sound`; trusted: the symbolic lift, LIFT-1..6 (04 addendum O2C.5) |
| O2-INLINE | **UNCHECKED; miscompiles with O2-COPY** | casm-o2 has no rule (a call is an opaque event in the old loop, absent from the new one): every output where INLINE fired is rejected, correct or not. Fuzz: 4 miscompiles, all INLINE + COPY |
| O2-RANGE, O2-DEADRET | **UNCHECKED** | they change the entry function, which casm-o2 requires to be equal after relocation (OBL-O2-RELOC). RANGE also rests on an assumption about the caller |
| CASM, functions O2 did not touch | **checked, `partial`** on 3 workloads | `hc-o2 --v1` carries `hc-hs`'s `sierra-casm/v1` certificate; `hc-check sierra-casm` accepts it: felt_loop 8 certified, pedersen_chain 10, poseidon_chain 10 |
| O1 Sierra → CASM (upstream, unmetered) | **not checked** | `hc-oracle casm` cannot lower these loops without gas metadata; `hc-hs` lacks `int_range_try_new` (4 workloads) |

`hc-check casm-o2` verdicts (A accepted, R rejected) and steps ratio against Cairo 0:

| workload | o2_r3 | o2_local | **o2_checked** | o2 (full) | o2_checked / Cairo 0 | o2 / Cairo 0 |
|---|---|---|---|---|---:|---:|
| felt_loop | A | A | **A** | A | 0.999 | 0.999 |
| fib | A | R (RANGE) | **A** | R | 1.003 | 1.000 |
| recurrence | A | R (RANGE) | **A** | R | 1.001 | 1.000 |
| u128_checked | A | R (RANGE) | **A** | R | 1.029 | 0.915 |
| div12289 | A | R (RANGE) | **A** | R | 1.939 | 1.444 |
| pedersen_chain | A | A | **A** | A | 0.994 | 0.994 |
| poseidon_chain | A | A | **A** | A | 0.993 | 0.993 |
| **geomean** | 1.1165 | 1.1014 | **1.1021** | 1.0383 | | |
| at parity | 3 | 4 | **3** | 6 | | |

So the **checked** O2 wins (O2 step only, under the trusted lift) are the review-3 rewrites plus
EXITDUP, BOUND, COPY and PTR: geomean 1.1165 → 1.1021. The further 1.1021 → 1.0383, and the
parity of fib, recurrence and u128_checked, come from INLINE, RANGE and DEADRET, which are
UNCHECKED.

**Wins certified end to end: 0 of 7 workloads.** Every saving still depends on the O1 step
(checked only through upstream's lowering, and not where O1-RANGE fired), on the trusted lift,
and on the unchecked unmetered lowering; `check_sound` applies to none of these programs (no
`complete` v1 certificate; the rewritten functions have no v1 claims).

**Checker tests** (`cabal test hc-opt`, 154 / 154): casm-o2 accepts the 7 fixtures under 5
option sets with INLINE off, the full O2 on 5 fixtures, and rejects the full O2 on u128_checked
and div12289 (INLINE, pinned); it rejects review 3's pre-fix two_acc and acc_mul2. Mutation
test, INLINE off: 947 single-instruction mutants of the 7 fixtures' O2 output, 8 accepted, all
equivalent on n = 0..30 (`[ap+0] = 0` gap pushes in u128_checked and div12289); o1-loop 570
mutants of 4 workloads, 0 accepted.

**Fuzz runs against the integrated hc-o2** (`python3 -I hs/hc-opt/test/fuzz/o2fuzz.py`, n in
{0,1,2,3,5,8,13,40}; `O2FUZZ_O2_FLAGS` selects the configuration):

| Seeds | hc-o2 config | Classes | casm-o2 on O2 outputs | o1-loop | Time |
|---|---|---|---|---|---|
| 0:400 | full | ok 316, ok-no-o2-loop 9, O1-BUG-unlowerable 73, **MISCOMPILE-O2 2** (163, 318) | accepted 280, rejected 47 | 281 / 46 | 345.53 s |
| 1000:1400 | full | ok 320, ok-no-o2-loop 14, O1-BUG-unlowerable 64, **MISCOMPILE-O2 2** (1222, 1321) | accepted 297, rejected 39 | 306 / 30 | 345.95 s |
| 0:400 | o2_checked | ok 318, ok-no-o2-loop 9, O1-BUG-unlowerable 73 | accepted 327, rejected 0 | 281 / 46 | 331.47 s |
| 1000:1400 | o2_checked | ok 322, ok-no-o2-loop 14, O1-BUG-unlowerable 64 | accepted 336, rejected 0 | 306 / 30 | 344.86 s |

No CHECKER-UNSOUND case: the checker rejected all four miscompiles. Bisecting each with hc-o2
flags: `--no-inline` alone or `--no-mid-copies` alone makes the output agree with upstream for
n in {0,1,2,3,5,8,13} (40 too on 1222, 1321). The four are pinned in
`hs/hc-opt/test/fuzz/corpus` as `MISCOMPILE-O2`. **Seed 110** (the O2-CONST miscompile
`r4/o2check` found against review 3's hc-o2) no longer reproduces with the integrated hc-o2:
upstream, O1 and O2 agree for n = 0..40 and casm-o2 accepts it; it is an ordinary case now.
O1-BUG-unlowerable (upstream rejects O1's Sierra: "Unknown ap change", "Inconsistent references
annotations") is review 2 finding 7, loud, not a miscompile.

## 4. Open

- ~~The INLINE + COPY miscompile~~: fixed (review 4 finding 1); the 1.0383 row is withdrawn
  (review 4 findings 2 to 4). Review 4 findings 8 (jump tables in casm-o2) and 9 (O1
  unlowerable Sierra) stay open.
- A casm-o2 rule for O2-INLINE (unfold the call in the old program's lift: the CASM call rule
  once) and for O2-RANGE / O2-DEADRET (entry functions; RANGE needs the typing assumption as a
  stated hypothesis).
- The lift in `Opt/Exec.lean` is trusted: proving it against `spec/`'s CASM step relation.
  `Canon` is proved sound, not complete.
- O1-RANGE has no checker (interval reasoning); O1-LOOP is checked only through upstream's
  lowering. O1's unlowerable classes (review 2 finding 7).
- **div12289's 8 steps per iteration** (§1): a shifted-domain carry for checked sums and the
  strength-reduced `x` (not built, estimate UNMEASURED). The four overflow `jnz` stay as long as
  the panic path must be provable.
- **Variant threading** after O2-INLINE: kernel's `PanicResult` tag is pushed and tested, and its
  `ap += 9` padding (2701 holes) stays.
- ~~An inlined Cairo 0 u128_checked baseline~~: added (review 4 finding 2); O2 is 1.456 against it.
- hc-o2 still writes `"status": "UNCHECKED"` per obligation; `hc-check casm-o2` checks them
  together, not one by one.
- `int_range_try_new` in `hc-hs`, so v1 certificates cover the other four workloads.
- `bench/o2` cannot pass `hc-opt --lower-with` (review 3 finding 5).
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
| review 4 fixes: `O2_WORK=<scratch>/r4fix/o2work HC_CHECK=checker/.lake/build/bin/hc-check python3 -I bench/o2/run.py` (runners as before) | exit 0, real 21.5 s; every variant matches upstream; o2 geomean 1.1146, parity 1; o2_range 1.1137; o2_checked 1.1821; `bench/o2/results.json` rewritten |
| review 4 fixes: `hc-check casm-o2 <w>.o1.casm.json <w>.<v>.casm.json <w>.<v>.cert.json` for v in o2_r3, o2_local, o2_checked, o2_range, o2 | o2_r3 7 / 7 A; o2_local 3 / 7; o2_checked 7 / 7; o2_range 3 / 7; o2 5 / 7 (R: u128_checked, div12289) |
| review 4 fixes: `python3 -I conformance/forgeries/review4/regress.py --only 1456` | exit 0, "0 counterexample(s) standing", real 15.5 s. Against the pre-fix `Loop.hs` and `Casm.lean` (`--only 145`): 1: b12 and a22 `o2` MISCOMPILE; 4: a02 timeouts; 5: 0 / 87 rejected as not encodable |
| review 4 fixes: `C0_PYTHON=… python3 -I conformance/forgeries/review4/regress.py --only D` | exit 0, 0 standing (each committed best equals the review's `_noser` variant) |
| review 4 fixes: `make check O1_RUN=build/runners/release/o1-run O2_RUN=… C0_PYTHON=…` | exit 0, "make check: all green", real 5:25.16; hc-opt-test 154 / 154; "60 programs with registry claims, 60 accepted, 13 complete"; review2, review3 and review4 regress 0 standing |
| review 4 fixes: `make bench` | exit 0, real 2:58.81; `bench/results/` rewritten (parity scoreboard: hairy-cairo 0 / 4, geomean 1.349) |
| review 4 fixes: `C0_PYTHON=… python3 -I conformance/forgeries/review4/run.py` (full) | A: 17393 mutants, 0 accepted; C: 3945 mutants, 1084 accepted, 0 accepted and changed (was 1109 / 25); B printed no standing row; real 15:28.98, then D crashed on the old `c0_run.py` call (fixed: D now uses `regress.py`'s check). Re-run `--only B`: exit 0, 0 standing, real 43.0 s; `--only D`: exit 0, 0 standing |
| review 4 fixes: `o2fuzz.py --seeds S:S+1 --emit-corpus hs/hc-opt/test/fuzz/corpus` for S in 163, 318, 1222, 1321 | class `ok` each (casm-o2 rejects the full output: INLINE) |
| integration: `make clean && make check` on integrated `main` (before the 4 miscompile cases were pinned) | exit 0, "make check: all green", real 443.00 s; `hc-opt-test` 144 / 144 |
| integration: `HC_CHECK=… cabal test --offline hc-opt` after pinning s0163, s0318, s1222, s1321 | 154 / 154 passed |
| integration: `O2_WORK=<scratch>/int_o2work HC_CHECK=checker/.lake/build/bin/hc-check python3 -I bench/o2/run.py` | exit 0; every variant matches upstream; geomeans as in §1 and §3; `bench/o2/results.json` rewritten (adds `o2_checked`) |
| integration: `hc-check casm-o2 <w>.o1.casm.json <w>.<variant>.casm.json <w>.<variant>.cert.json` for every workload and variant | the verdict table of §3 |
| integration: `o2-run casm <w>.sierra.json -o <w>.base.casm.json; hc-check o1-loop <w>.base.casm.json <w>.o1.casm.json` | 5 / 7 accepted (recurrence, u128_checked rejected) |
| integration: `O2FUZZ_TARGET=build/runners/release HC_CHECK=… [O2FUZZ_O2_FLAGS="--no-inline --no-range --no-dead-ret"] python3 -I hs/hc-opt/test/fuzz/o2fuzz.py --seeds A:B` (after `make runners`) | the fuzz table of §3; full config exit 1 (miscompiles), o2_checked exit 0 |
| integration: hc-o2 flag bisection of the 4 miscompiles with `o1-run run` / `o2-run run --casm` | `--no-inline` or `--no-mid-copies` alone removes each miscompile |
| r4: `make check` on the final tree (the commit that adds this file; builds `hc-opt`, `hc-o2`; runs `hc-opt-test`) | exit 0, "make check: all green", "review3: 0 counterexample(s) standing" (real 3:11); also exit 0 at `6d8e1a1`'s code before O2-RANGE (real 4:47) |
| r4: `O2_WORK=<scratch>/work5 HC_CHECK=<main checkout>/checker/.lake/build/bin/hc-check python3 -I bench/o2/run.py` (same runners as below) | exit 0, real 16.9 s; `bench/o2/results.json` rewritten; the tables in §1 and §2 |
| r4: scratch sweep `python3 sweep.py <hc-o2>` (13 flag configurations x trip counts, third CASM interpreter) | 13351 runs, 0 mismatches, real 1:17 |
| `make clean && make check` at `112019e` (builds `hc-opt`, `hc-o2`; runs `hc-opt-test`) | exit 0, "make check: all green"; `hc-opt-test` 21 / 21 passed |
| after the review 3 fixes: `python3 -I bench/o2/run.py` (same runners) | exit 0, real 16.1 s; `bench/o2/results.json` rewritten with the new baselines; the tables above |
| after the review 3 fixes: `O2_RUN=… C0_PYTHON=… python3 -I conformance/forgeries/review3/run.py` | exit 0, "review3: 0 counterexample(s) standing" (the reviewer measured exit 1, 5 standing, at 66dd4c1; after fixes 1 and 2 only, exit 1, 2 standing in C) |
| before review 3: `python3 -I bench/o2/run.py` (runners `o1-run`, `o1-run-fork`, `o2-run` previously built in the session scratch by `cargo build --release --offline` in `bench/o1/runner`, `bench/o1/runner/fork`, `bench/o2/runner`) | exit 0, real 14.41 s; `bench/o2/results.json` unchanged (`git status` clean); every table above |

Logs and the sweep script are in the session scratch directory, not in the repository. These
results need human review before anyone relies on them.
