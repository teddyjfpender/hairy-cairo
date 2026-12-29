# 07 Optimiser: addendum for Cairo 0 parity

> **History.** This was a plan from December 2026, and much of it was never built. [Chapter 27](27-optimizer.md) describes the
> optimizer that exists.

Status: proposed addendum to [07-optimiser](07-optimiser.md), written on branch `eff/cairo0`.
It does not change chapter 07; it extends it with the architecture needed for the north star of
ADR 0009 (modern Cairo at or below Cairo 0 cost) and the second back end of ADR 0010
(proof-carrying CASM). When chapter 07 is next revised on `main`, this addendum is folded in or
superseded there.

Evidence used throughout: `docs/research/cairo0-gap.md` (gap per workload and per class, with
the mechanisms and their ESTIMATED shares), `docs/research/overhead-census.md` (class definitions
and loop anatomy) and `docs/research/prior-art.md` (technique ids R*, A*, E*, D*, S*, M*, C*).
Requirement ids REQ-EFF-n are in [REQUIREMENTS.addendum.md](../../REQUIREMENTS.addendum.md).

## A.1 Shape of the optimiser

```
                 LIR (03 §3.3, Repr per value, resource tokens)
                   │
   ┌───────────────┴────────────────────────────────────────────────┐
   │ A.2 Fact domain (interprocedural): intervals, linear equalities, │
   │     order graph, edge-wise joins; every fact has a witness       │
   └───────────────┬────────────────────────────────────────────────┘
                   │ facts annotate e-classes
   ┌───────────────┴────────────────────────────────────────────────┐
   │ A.3 E-graph over LIR regions: certified rewrite rules (A.4),     │
   │     loop rules (A.6), gas rules (A.7), panic outlining (A.8)     │
   └───────────────┬────────────────────────────────────────────────┘
                   │ extraction by measured cost (06 §6.5), per target
          ┌────────┴─────────┐
          │                  │
   Path S: LIR→Sierra   Path C: LIR→CASM-IR (ADR 0010)
   (contracts; M4)      (off-chain; M4-C)
          │                  │
   Sierra→CASM          A.5 Global ap/fp allocation and layout
   (07 §7.4, §7.5        A.9 Superoptimised sequences
    variants, fusion)        │
          │                  │
   hc-cert/lir-sierra   hc-cert/lir-casm
   + hc-cert/sierra-casm
```

One analysis feeds one e-graph; the two back ends differ only in which rules and which
extraction cost they use. There is no pass pipeline to order, which is the answer to the
phase-ordering failures the prior art kept repairing (`prior-art.md` §4.5).

## A.2 Fact domain (interprocedural range and representation analysis)

Replaces the prior art's ~40 recognisers (`prior-art.md` §5.1) with one abstract domain per SSA
value:

1. **Interval** over the integer value (signed and unsigned kept apart from felt252 residues).
2. **Linear equalities** over SSA atoms, products treated as atoms (E1–E3, A5, A9).
3. **Order graph** of strict and weak inequalities (E5–E7).
4. **Edge-wise facts**: a fact holds on a CFG edge; joins take the weakest fact justified on
   every incoming edge (R2, R15, E4, E6).
5. **Loop facts**: inductive invariants at loop headers found by widening and then narrowed
   (standard abstract interpretation; induction rounds in `ccc/rounds/induction`); trip-count
   bounds where the loop test and the update are affine.

Interprocedural: function summaries (parameter intervals assumed, return intervals proved) are
computed bottom-up over the call graph's SCCs; recursive SCCs iterate to a fixpoint with
widening. A summary that depends on a caller's facts produces a **specialised clone** only if
extraction (A.3) prices the clone below the shared version (R4–R6).

**Witnesses.** Every fact carries the reason it holds: the checked operation whose success edge
proves it, a dominating guard, a header invariant with its inductive step, or a library lemma
instance. The certificate carries the witness; `hc-check` re-derives the fact locally. The
analysis itself is never trusted.

**Representation choice.** `Repr` per value (03 §3.3) is chosen from the facts by extraction,
not by the analysis: the analysis says what is safe, the cost model says what is cheap. This is
where redundant range checks disappear: a checked op whose fit is proved becomes
`bounded_int_*` on path S, or a plain felt operation on path C (`cairo0-gap.md` §2:
u128_checked, div12289, recurrence).

Lean home (proposal, to be fixed by the M3/M4 layout ADR): `spec/HairyCairoSpec/Facts/` for the
domain's semantics and the library lemmas restated from the prior art (monotone prefix, DAG
root, envelope, correlated cut, split uniqueness, sumproof headroom), reproved in our own Lean.
Haskell home: `hs/hc-opt/src/HairyCairo/Opt/Facts/`.

## A.3 E-graph and extraction

As 07 §7.2, with these additions:

- **Granularity.** One e-graph per LIR function region (a loop nest or an acyclic region between
  calls). Cross-region effects go through summaries (A.2), so saturation stays bounded.
- **Analysis in the e-graph.** Facts (A.2) are an e-class analysis: merging two e-classes meets
  their facts; a rule's side condition reads them.
- **Extraction cost by target.** Path S extracts against the cost of the Sierra the upstream
  compiler will produce, read from the per-libfunc measured costs plus a store-placement model
  validated against the oracle (REQ-EFF-9). Path C extracts against CASM cost from the cost
  table (06 §6.3) after allocation (A.5): extraction proposes, allocation prices, and the
  cheapest allocated candidate wins.
- **Whole-path pricing.** Extraction prices the profiled path distribution and reports the
  worst-path and failure-path deltas next to the steady state, so the regressions the prior art
  saw on short and failure paths (`prior-art.md` §4.3) are visible (REQ-EFF-11).
- **Exactness.** Exact extraction (ILP) below a node threshold, greedy with lookahead above it,
  and the output says which (07 §7.2).

Prior work to match before writing code (to run through the algorithm-matching check at M3 and
record the comparison): equality saturation and `egg`/`egglog`; ILP extraction for e-graphs;
cost-model-guided extraction with analyses.

## A.4 Certified rewrite rules, including the harvested ones

Rules are data in `hs/hc-opt/rules/` (07 §7.2), each with a Lean justification proved **for all
instances** of its side condition, not per emitted image (the prior art's proofs are per image;
`prior-art.md` §2.1). Families, with the harvested technique ids each covers
(`prior-art.md` §5.2):

| family | rewrites | from prior art | path |
|---|---|---|---|
| check-to-bounded | checked op with proved fit → `bounded_int_*` or felt op | R1, R7, R14, R16, D3 | S, C |
| collective check | region with a monotone, envelope or correlated certificate gets one check | A1–A14 | S, C |
| cast chain | nested casts with a common failure → one | R12, R13 | S, C |
| relational cleanup | branches decided by order or linear facts removed | E1–E10 | S, C |
| multi-pop and span | windows, projections, read-plus-tail, cursor forms | S1–S5, S8, S9–S12 | S, C |
| multi-result sharing | shared divmod and bitwise results, CSE only where a consumer needs it | D4, D5, C1–C3 | S, C |
| limb narrowing | u256/u128 ops with zero high limbs → one-limb ops | D2, D10, `ccc/rounds/elision` | S, C |
| felt252 algebra | affine recurrence change of variables, strength reduction, reassociation (felt252 is a field) | new; measured shape `felt_loop_unroll8` | S, C |
| loop | A.6 | M1, M4, M5, M7 | S (amortising), C (native) |
| gas | A.7 | M2, M3 (gated) | S, C |

Matching is on libfunc semantics (Sierra generic ids and their Lean specs) and LIR structure,
never on corelib function names (`prior-art.md` §4.7). Every family enters with the prior art's
adverse cases as regression tests (`prior-art.md` §4.3–4.5; REQ-EFF-11).

## A.5 Global ap/fp allocation (path C; store placement on path S)

The largest class on the baseline suite is `copies_align` (26.4 % of upstream steps over the
eleven workloads; every attributed hole). Cairo 0 programmers avoid it by hand-placing values.

**Problem.** For each function, assign every LIR value a location: an `[ap+k]` temporary, an
`[fp+k]` local, a constant operand, or a deferred expression folded into its consumer; and fix
each branch's ap change. Minimise measured cost (steps + holes + memory cells, by the cost table)
subject to: write-once memory; every operand reachable by a 16-bit signed offset (INV-CASM-1);
equal ap change at joins, or an explicit, priced alignment; call arguments contiguous at
`ap - 1`; loop headers with a fixed frame shape (A.6).

**Approach.** This is register allocation over a stack machine with merge constraints. Formulate
as ILP or PBQP over the SSA interference structure, solved exactly for small functions and by a
bounded heuristic above a size threshold, reporting which. To check against published work
before coding: PBQP and ILP register allocation; SSA-based allocation on chordal interference
graphs; stack scheduling for stack machines.

**Certificate.** A layout map per program point (value → location) and the frame shape at each
header. OBL-PC-FRAME and OBL-PC-MEM re-check it. On path S the same allocator only *suggests*
Sierra statement order and `store_temp` placement; upstream decides, and the extraction cost uses
upstream's measured placement.

Targets: holes on u128_checked 2701 → 0 and on array_sort 2947 → at most the fork's 2; copies on
fib's loop state 2 → 0 per iteration (`cairo0-gap.md` §2).

## A.6 Loops

- **Path C: native loops.** A loop region compiles to a rotated loop whose back edge is the loop
  test's own `jnz`. Loop-invariant values stay where they are (caller frame or below the header
  frame) instead of being re-pushed. The header carries an inductive invariant on the frame shape
  and the facts that hold there; the certificate states it and `hc-check` checks the base case
  and the inductive step. On the baseline this removes the whole `frame.loop_recursion` pool
  (5894 steps on the seven gap workloads).
- **Unrolling with a certified remainder.** Unroll by k where the trip count or its residue mod k
  is known, or emit a remainder loop. Combined with A.5, values from consecutive iterations stay
  adjacent and copies vanish. Measured target shapes: fib 1263 steps vs Cairo 0 expert 4013;
  felt_loop 2513 vs 5014 (`cairo0-gap.md` §3.1). k is chosen by extraction against bytecode size
  and the cost table, never fixed.
- **Path S: amortised recursion.** Upstream lowers loops to recursive functions. Sierra can
  express a backward `jump` to a `withdraw_gas` header (prior art M1, `5c58057`); emitting that is
  an option once on-chain acceptance is verified (**NEEDS-VERIFICATION**). Otherwise one call may
  process k items (prior art M1 stack loops, M3 chunked reductions),
  amortising `call`, `ret` and `withdraw_gas` over k. Its CASM still comes from upstream
  (**NEEDS-VERIFICATION** for on-chain).
- **Invariant hoisting and sibling-loop fusion** (M5, M6) as rules in the e-graph.

## A.7 Gas batching with proofs

Applies to metered targets (path S always; path C when the target meters). Under the gas
relation declared in the certificate (ADR 0009 §8; its own ADR before M3):

- **Trip-count withdrawal.** When A.2 proves a trip-count bound `n` and a per-iteration cost bound
  `c`, withdraw `n * c` once before the loop. The loop body then has no out-of-gas arm, so the
  gas-induced `PanicResult` disappears too (16.6 % of `recursion_fib`, `overhead-census.md` §1).
  On path S the cycle still needs a withdrawal for upstream's gas solver to accept it
  (`overhead-census.md` §6; protocol status **NEEDS-VERIFICATION**), so there the form is: one
  `withdraw_gas` per k-item chunk, with k chosen by extraction.
- **Chunked withdrawal.** Without a trip-count bound, one withdrawal per k iterations, with the
  partial last chunk refunded (`redeposit_gas`) so the cliff the prior art observed
  (`prior-art.md` §4.2) is bounded by one chunk and reported.
- **Fixed slots.** GasBuiltin and RangeCheck pointers kept in fixed frame slots across a native
  loop (path C), removing their per-iteration re-push (2 of the 5 gas steps per iteration in
  `overhead-census.md` §5).
- **Proof.** OBL-PC-GAS (path C) or OBL-GLUE-GAS (path S): charged ≥ actual on every path, plus
  exact equality where the relation is gas-exact. Programs that call a gas-observing libfunc are
  refused anything but gas-exact.

Measured stakes: with gas on, the extra steps are 5013 on felt_loop and 5009 on fib (1000
iterations each), and 218909 on fib_rec (`cairo0-gap.md` §2.1).

## A.8 Panic-path outlining

- **No-panic proofs.** A function whose every panic site is unreachable under its parameter facts
  (A.2) returns plain values; callers lose their `enum_match` on `PanicResult`
  (`overhead-census.md` §6, "panic").
- **Outlining (path C).** Failure paths move out of line; the hot path returns its value
  directly and the failure path returns through a distinct exit (a second return address or a
  tag cell written only on failure). OBL-PC-HONEST is what makes this sound to prove: the
  failure value must still be produced and returned on an honest run.
- **Path S.** Only the no-panic proof applies; the `PanicResult` encoding is fixed by Sierra.

## A.9 Superoptimised sequences with lower bounds

As 07 §7.4 and §7.6, aimed by the census at the hottest overhead:

- targets in order: `u32/u64/u128_overflowing_add/sub`, `bounded_int_trim_*`, `u*_safe_divmod`
  (the 3-cell division shape, `cairo0-gap.md` §2), `u128_guarantee_mul` +
  `u128_mul_guarantee_verify`, `array_snapshot_pop_front` and multi-pop, `int_range_pop_front`,
  `withdraw_gas`, `enum_match`;
- on path S as variants under OBL-LF-COST (never above the upstream gas table); on path C as
  sequences that may span what were several libfuncs;
- every searched body records a lower bound (`lower_bound.json`, `searched` or `proved`) so the
  scoreboard shows the remaining gap per kernel (REQ-PERF-3).

Prior work to match before coding: Massalin-style enumeration, STOKE (stochastic search with
validation), Souper (SMT-based synthesis), and SMT lower-bound arguments.

## A.10 Cost model

Everything above extracts against **measured** cost (ADR 0004, 06). Until the stwo-cairo table
is calibrated (06 §6.4), extraction uses the lexicographic order (steps, holes, range checks,
other builtins, bytecode) and says so in its output; no weighted sum is invented. Once
calibrated, `est_stwo_cells` replaces it. The choice of a step-heavy, hole-free layout over a
step-light, hole-heavy one is exactly what the calibrated table decides (`prior-art.md` §6.9).

## A.11 Milestones and per-workload targets

Milestones extend 13-roadmap; M4-C is new (ADR 0010). Ratios are steps vs the Cairo 0 reference
(ADR 0009) on the baseline workloads, converted to opaque inputs. All targets are **goals**, not
measurements; the starting points are measured (`cairo0-gap.md` §1 and §2.1).

| milestone | adds | arm | exit target |
|---|---|---|---|
| M3 | Sierra→CASM variants and fusion (07 §7.4, §7.5), store elimination within glue rules, lower bounds | off-chain via Sierra | no workload worse than upstream on any metric; holes ≤ fork on every workload; at least one superoptimised body per A.9 target with a recorded bound |
| M4 | fact domain (A.2), e-graph (A.3), rule families (A.4), amortised recursion and chunked gas (A.6, A.7), no-panic proofs (A.8), LIR→Sierra certified | contract | range checks, excluding the cells charged to `withdraw_gas` (reported separately; Cairo 0 has no metering, ADR 0009 §4), ≤ Cairo 0 on u128_checked (≤ 1200), div12289 (≤ 1280), recurrence (≤ 768); contract-arm geomean below the fork's gas-arm geomean (1.638) |
| M4-C | path C: native loops (A.6), global allocation (A.5), outlining (A.8), unmetered | off-chain | **parity**: every workload ≤ 1.00 on steps, holes, range checks, builtins; geomean ≤ 1.00 |
| M5+ | unrolling and felt252 algebra rules tuned by the calibrated cost model | off-chain | geomean ≤ 0.75; fib ≤ 0.35 and felt_loop ≤ 0.55 (the measured target shapes plus remainder handling) |

Per-workload targets for the off-chain arm (steps ratio vs Cairo 0; upstream and projected from
`cairo0-gap.md` §1 and §3):

| workload | upstream now | projected by mechanisms (ESTIMATE) | M4-C target | M5+ target |
|---|---:|---:|---:|---:|
| felt_loop | 1.397 | 0.997 | ≤ 1.00 | ≤ 0.55 |
| fib | 2.000 | 1.124..1.375 | ≤ 1.00 | ≤ 0.35 |
| fib_rec | 1.000 | 0.815..0.938 | ≤ 1.00 | ≤ 0.90 |
| u128_checked | 2.093 | 1.079..1.819 | ≤ 1.00 | ≤ 0.80 |
| u256_arith | 0.644 | 0.364..0.585 | ≤ 0.60 | ≤ 0.45 |
| div12289 | 1.353 | 0.563..1.047 | ≤ 1.00 | ≤ 0.70 |
| recurrence | 1.661 | 0.681..1.246 | ≤ 1.00 | ≤ 0.80 |
| array_sort | 0.940 | 0.455..0.723 | ≤ 0.68 (fork) | ≤ 0.50 |
| dict_transfers | 1.008 | 0.747..0.924 | ≤ 0.82 (fork) | ≤ 0.75 |
| pedersen_chain | 1.262 | 0.865..0.944 | ≤ 1.00 | ≤ 0.90 |
| poseidon_chain | 1.350 | 0.913..1.041 | ≤ 1.00 | ≤ 0.90 |

fib and u128_checked miss parity even in the optimistic projection; in the pessimistic one
div12289, recurrence and poseidon_chain miss it too (five rows). fib and u128_checked are the
acceptance tests for A.5 (fib's loop-state copies) and A.2 (u128_checked's limb multiply).
Against the stronger Cairo 0 references found in review (`cairo0-gap.md` §3.2: fib 3014,
felt_loop 4012 steps) felt_loop projects to 1.246 and fib to 1.497..1.831, so M4-C parity on
those two also needs the felt252 affine rewrite and loop-state copy elimination; the M5+ ratios
in this table are defined against the old expert variants and must be re-based (fib ≤ 0.35 of
3014 would be below the measured unroll-by-8 shape).
Gas-arm figures come from the per-workload ratios in `bench/cairo0/README.md`; the geomean 1.638
quoted for the fork's gas arm (1.810 for upstream+gas) was computed from those rounded ratios
with:

```
python3 -I -c "
import math;a=[2.396,3.248,2.232,2.218,0.66,1.482,1.928,1.149,1.058,2.834,2.723];b=[2.396,3.248,2.232,1.438,0.625,1.418,1.796,0.854,0.875,2.828,2.718]
g=lambda x: math.exp(sum(map(math.log,x))/len(x));print(round(g(a),3),round(g(b),3))"
# prints: 1.81 1.638
```

## A.12 What stays out

As 07 §7.7, plus: no optimisation that sees through the opaque inputs of a scoreboard kernel to
fold its result (ADR 0009 §3); no path C output for a Starknet contract class; no gas batching
for a program that observes gas unless the relation is gas-exact.

Review reminder: protocol statements (who compiles on-chain CASM, gas rules for cycles) are
NEEDS-VERIFICATION; a human reviews this addendum before it is relied on.
