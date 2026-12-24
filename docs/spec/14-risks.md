# 14 Risk register

Likelihood and impact are H / M / L judgements, revisited at each milestone exit.

| Id | Risk | L | I | Trigger to watch | Mitigation |
|----|------|---|---|------------------|------------|
| R-01 | **Spec diverges from upstream semantics.** Our Lean Sierra or CASM model differs from what cairo-lang and cairo-vm actually do, so a "proved" program is wrong in practice. | M | H | Any D-SIERRA-SIM or D-EXEC divergence | Differential evaluation against the upstream Sierra simulator, the runner (cairo-vm 3.2.0) and the read-only cairo-vm-lean model; every divergence becomes a corpus case. |
| R-02 | **Proof effort per libfunc too high** (282 allowed ids, 8,349 lines of upstream invocation code). | H | H | M1 average proof time per libfunc | Prove families generically (one proof for all `uN` widths); automate glue; prioritise by benchmark profile; `implemented`-but-unproved ids are reported, never hidden. |
| R-03 | **Builtin and VM step specs are trusted** and could disagree with stwo-cairo's AIR. | M | H | Any proving failure on certified CASM | Keep builtin specs relational and minimal; cross-check against cairo-vm-lean; long-term, connect to AIR-level work. |
| R-04 | **Optimiser gains smaller than hoped** (1.3x to 3x is an unproven estimate). | M | M | M3 lower-bound gaps small for hot kernels | Lower bounds reveal headroom early; the project's main value (assurance) does not depend on the gain. Publish whatever is measured. |
| R-05 | **Two implementations drift or double the maintenance.** | M | M | D-HS-RS failures; time spent porting | Share knowledge through Lean definitions and data; producers mechanically instantiate. Revisit by ADR if porting cost dominates at M3. |
| R-06 | **Upstream moves** (new libfuncs, changed invocations, new Sierra version). | H | M | cairo-lang releases after 2.22.0 | Pin; upgrade deliberately (01 §1.1); `hc-oracle libfuncs` diff tells us exactly what changed. |
| R-07 | **Toolchain skew**: installed Scarb 2.18.0 bundles cairo 2.18.0, oracle is 2.22.0. | H | L now, M at M6 | Any Scarb-produced artefact entering the corpus | Corpus only from `hc-oracle`; resolve before M6 by pinning a matching Scarb. |
| R-08 | **Starknet deployment assumptions wrong** (01 §1.2 is NEEDS-VERIFICATION). | M | M | Verification against protocol docs and sequencer source | Do not make on-chain claims until verified; the off-chain value stands either way. |
| R-09 | **Certificate checker too slow** for large programs. | L | M | `hc-check` time on the largest corpus case | Linear-time glue checks by design; per-libfunc proofs are not re-run; measure at M2. |
| R-10 | **Hint semantics gap**: some hints (dict squash, circuits, secp) have complex intended behaviour; proving OBL-LF-HINT may require large relational specs. | M | H | Libfuncs stuck in `implemented` | Specify the minimal relation that soundness needs, not the hint's algorithm; completeness may be tested rather than proved. |
| R-11 | **Offline builds** break when the cargo cache lacks a transitive version (seen at M0 with `schemars_derive`). | M | L | `cargo build --offline` failure | Commit `Cargo.lock`; document `cargo update --precise` pins. |
| R-12 | **License contamination** from copying upstream or cairo-vm-lean code. | L | M | Review of new files | DEP-7 lint, ADR 0002; any reuse is recorded, with its license, in an ADR. |
| R-13 | **Mathlib pressure**: a proof needs results not in core Lean/Std. | M | L | Proof blocked on missing library lemma | Prove the lemma locally or isolate in non-trusted `spec-extras/` (ADR 0005). |
| R-14 | **macOS toolchain drift**: GHC 9.6.6's `rts` points at the Command Line Tools SDK, which the Xcode linker (ld-1267) cannot read, so Haskell links fail under Xcode. | M | L | `cabal build` link errors after an Xcode or CLT update | The Makefile sets `DEVELOPER_DIR=/Library/Developer/CommandLineTools` for Haskell targets on Darwin (`hs/README.md`); revisit on a GHC upgrade. |
