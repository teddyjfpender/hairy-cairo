# 07 Optimiser

> **History.** This was the first plan of the optimizer, and much of it was never built. [Chapter 27](27-optimizer.md) describes the optimizer that exists.

Lives in `hs/hc-opt` first (research), ported to `rs/` only through data (libfunc
variants, rewrite rules, cost tables) and only after the Haskell version wins on the
scoreboard.

## 7.1 Levels

| Level | Where | Certified by | Affects on-chain? |
|-------|-------|--------------|-------------------|
| O-SIERRA-CASM | Sierra→CASM: choice of implementation per libfunc, cross-statement fusion, store elimination | Sierra→CASM certificate (M1 format plus variants) | No (01-compat §1.2) |
| O-LIR | LIR rewriting and representation choice, before Sierra generation | LIR→Sierra certificate (M4) plus LIR validator | Yes, via declared Sierra |

## 7.2 E-graph with extraction by measured cost

- Representation: an e-graph over LIR (and, for O-SIERRA-CASM, over Sierra statement
  sequences inside a basic block).
- Rewrite rules are data in `hs/hc-opt/rules/` with a Lean justification module each; a
  rule without a proved justification may be used only in `--unsafe-research` builds,
  which cannot emit certificates.
- Saturation is bounded (node limit and iteration limit recorded in the output).
- **Extraction** minimises the cost of §6.5 using the pinned cost table. Extraction is
  exact (ILP or exhaustive) for blocks under a size threshold and greedy-with-lookahead
  above it; which was used is reported.
- Algorithm choices (e-graph saturation, ILP extraction) are standard; before coding
  each, match it against published work and maintained implementations (for example
  `egg`/`egglog` for Rust; there is no requirement to write our own if a maintained
  library fits). TODO at M3: record the comparison.

## 7.3 Per-value representation

Each LIR value carries `Repr` (03 §3.3). Representation inference:

1. Interval analysis over integer values from literal ranges, libfunc output ranges and
   branch conditions.
2. Choose the cheapest `Repr` consistent with every use, by measured cost: for example,
   keep an intermediate as `Felt252` across additions whose result interval stays below
   P, and range-check once at the boundary where a `u128` is observed, instead of after
   each operation.
3. Emit `bounded_int` libfuncs (the `BoundedInt` family exists in 2.22.0:
   `cairo-lang-sierra-2.22.0/src/extensions/modules/bounded_int.rs`) where they make
   the bound explicit to Sierra, so the Sierra→CASM stage need not range-check again.
4. Soundness of every interval claim is a certificate obligation (INV-LIR-5 and the
   LIR→Sierra variable map).

Range checks are placed where a value's representation demands them, and nowhere else.

## 7.4 Superoptimised libfunc implementations

- For each hot libfunc, search for cheaper CASM bodies (enumerative + z3) satisfying the
  libfunc's relation over the same input and output layouts.
- A found body becomes a new **variant** in `libfuncs/<id>/` (proposed subdirectory
  `variants/<name>.toml`, to be confirmed by ADR at M3) with its own Lean proof module.
  Until it is proved, it may not be emitted in certified builds.
- Variants may change the output layout only if the certificate's glue checks
  (OBL-GLUE-REFS) accept the downstream consumers.

## 7.5 Cross-statement fusion

Sequences of Sierra statements in one basic block (for example `u128_overflowing_add`
followed by `store_temp` of both outputs) may be compiled as one fused body. A fusion is
a variant attached to the first libfunc, with a pattern over the following statements
and a proof that it refines the sequential composition. Certificates mark fused ranges
explicitly (`impl.fused_with: [idx…]`) so the glue checks still see one annotation per
Sierra statement boundary that remains observable.

## 7.6 Per-kernel lower bounds

Every benchmark kernel reports `cost`, `lower_bound` (sum of per-libfunc bounds along
the measured path, plus mandatory glue), and the gap. A kernel with gap 0 is done.
Lower bounds are never hand-entered; they come from §6.6.

## 7.7 What we explicitly do not do

- No heuristics weighted by hand ("prefer fewer instructions").
- No optimisation that cannot produce a certificate in certified builds.
- No changes to the Sierra format or libfunc semantics.
