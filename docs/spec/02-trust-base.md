# 02 Trust base

## 2.1 Three tiers

| Tier | Contents | What a bug here can do |
|------|----------|------------------------|
| **Trusted** | `spec/` (HairyCairoSpec), `checker/` (hc-check), the Lean kernel and compiler, the reviewed axiom allowlist (empty at M0) | Make a wrong program accepted. Kept small, reviewed by two people, changed by ADR only. |
| **Checked** | Everything `hs/` and `rs/` emit: CASM, Sierra (from M4), certificates | Make `hc-check` reject. Never a silent miscompile on a certified stage. |
| **Tested** | Front end before certification, the oracle wrapper, benchmark harness, cost tables | Wrong compatibility or wrong numbers. Caught by differential tests and reruns, not by proof. |

## 2.2 The soundness theorem we owe (Sierra→CASM)

Stated informally here; formally in `HairyCairoSpec.Refine.Soundness` (see
[05-lean-spec](05-lean-spec.md)).

> For every Sierra program `P`, CASM program `C` and certificate `K`, if
> `hc-check P C K = accept`, then for every function `f` of `P`, every argument list
> `args` well-typed for `f`, and **every** CASM execution of `C` from the entry of `f`
> with memory initialised by the layout `K` declares for `args`, **for any values the
> prover writes into hint-written cells**, if that execution reaches the return of `f`
> with all assertions satisfied, then there is a Sierra execution of `f` on `args`
> returning the values the CASM execution leaves at the documented return layout, with
> the same builtin pointer advances, and with gas consumed no greater than the gas the
> Sierra execution charges.

Notes:

- The quantifier over prover-written values is what makes "every hint output is
  constrained" a theorem rather than a lint. If any hint output were unconstrained, some
  choice of that value would produce a CASM execution with no matching Sierra
  execution, and the theorem would be false; the checker must therefore reject.
- **Completeness** (an honest prover can always find hint values that make execution
  succeed) is a separate, weaker property. It is tested, and proved per libfunc where
  cheap, but it is not part of the soundness claim.
- Panics: a Sierra panic is a normal return of a panic variant; it is covered by the
  same statement. Failing CASM assertions correspond to "no proof exists", which is
  acceptable for soundness.
- Builtins (range check, pedersen, poseidon, bitwise, ec_op, add_mod, mul_mod, blake)
  are modelled by their relational specification in `HairyCairoSpec.Casm.Builtins`; the
  theorem is relative to those specifications being what the prover enforces. That
  assumption is part of the trusted base and is listed in [14-risks](14-risks.md) (R-03).

## 2.3 What leaves the trusted base

For Sierra→CASM, the upstream code a user must trust today includes the following
(non-test lines, counted with
`find $R/cairo-lang-<crate>-2.19.6/src -name '*.rs' ! -name '*test*' -print0 | xargs -0 cat | wc -l`
on 2026-12-17):

| Crate | Lines |
|-------|-------|
| cairo-lang-sierra-to-casm | 10,444 |
| cairo-lang-sierra | 15,291 |
| cairo-lang-casm | 3,425 |
| cairo-lang-sierra-gas | 3,010 |
| cairo-lang-sierra-ap-change | 1,249 |
| cairo-lang-sierra-type-size | 157 |

With hairy-cairo, all of these become *untrusted producers* (they are still used, via
the oracle, as a fidelity reference). What replaces them is the Lean spec plus checker.
Its size is UNMEASURED until M2; the target is recorded in REQ-SND-6. Line counts are
not a measure of assurance on their own; the real gain is that a bug in a producer can
no longer reach a proof.

## 2.4 What stays trusted, explicitly

1. The Lean 4 kernel and the Lean compiler that builds `hc-check` (pinned in
   `lean-toolchain`).
2. The **builtin specifications** (relational models of each builtin).
3. The **CASM VM step semantics** in `HairyCairoSpec.Casm.Step`, which must agree with
   the prover's AIR. Cross-validated against cairo-vm 3.2.0 traces (via the oracle
   runner) and against the read-only `cairo-vm-lean` work; not proved equal to stwo-cairo.
4. The **Sierra semantics** in `HairyCairoSpec.Sierra`, which is our reading of upstream.
   Cross-validated by running the oracle's Sierra simulator
   (`cairo-lang-sierra/src/simulation/`) and the CASM runner on the corpus and comparing
   with the Lean evaluator.
5. The **certificate parser** in `checker/`. Kept trivial: canonical JSON, no
   extensions, no defaults.

## 2.5 Hairy lesson applied

Hairy fixed a soundness bug class in which hint-supplied bits that were never read by a
constraint were malleable. The analogue here is a CASM hint that writes a cell no
subsequent assertion pins down. hairy-cairo makes this unrepresentable in an accepted
certificate (see the `constrained` obligation in [04-certificates](04-certificates.md))
and keeps a forgery class (F-HINT) that exercises it in CI.
