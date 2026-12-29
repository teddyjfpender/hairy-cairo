# 13 Roadmap

> **History.** This was the first plan of the project, and it is not the present list of work. [What is ready](../reference/command-status.md) has
> the state and the open points of each command, and [What is missing](source-frontier.md) the open work for proofs from the Cairo source.

Milestones are ordered; each has exit criteria that are checkable by a command. No
dates: the exit criteria are the contract. Requirement ids refer to
[REQUIREMENTS.md](../../REQUIREMENTS.md).

For the remaining work across these milestones, see the
[implementation plan](16-feature-completeness.md) and its
[measured baseline](../milestones/completeness-baseline.md).
The [source assurance contract](17-source-assurance.md) governs the scope of
certification independently of the feature and performance milestones.

## M0 Scaffold

Goal: the repository exists in its canonical shape and every check runs, even if it
checks almost nothing.

Exit criteria (all checked by `make check` unless noted):
- Tree matches [11 §11.1](11-layout-and-dependency-rules.md); `make lint-structure` passes
  (LAYOUT, DEP-1 to DEP-10, MANIFEST, COST-TABLE, PYTHON).
- `make lint` runs the structure lint, `cabal build` with `-Wall -Werror`, `cargo clippy
  -D warnings` and `cargo fmt --check`; hlint/ormolu are skipped with a notice if absent.
- `spec/` and `checker/` build with `lake build --wfail`; `make audit-axioms` passes;
  `hc-check` accepts the checker's own accept cases and rejects its reject cases
  (`make test-lean`).
- `rs/hc-oracle` builds offline against cairo-lang =2.22.0 and `hc-oracle libfuncs`
  prints the 288 libfunc ids (`make libfuncs`, not part of `make check`).
- `libfuncs/` has one directory per generic id, generated from `hc-oracle libfuncs`,
  `status = "unimplemented"`.
- Conformance corpus pinned from the oracle; `make conform` passes (oracle byte
  equality, Rust/Haskell Sierra-reader differential, precursor certificates accepted,
  F-ENCODE and F-CERT forgeries rejected).
- Scoreboard of the oracle on corpus and benchmark programs (`make bench`, not part of
  `make check`), with every cost-table weight flagged UNCALIBRATED.
- Spec chapters 00 to 14, REQUIREMENTS.md and the initial ADRs committed.

## M1 Certified Sierra→CASM, libfunc subset, byte-identical

Goal: prove the architecture end to end on a small, representative subset.

Subset (initial proposal, 28 ids): `felt252_add`, `felt252_sub`, `felt252_mul`,
`felt252_const`, `felt252_is_zero`, `u128_overflowing_add`, `u128_overflowing_sub`,
`u128_guarantee_mul`, `u128s_from_felt252`, `store_temp`, `store_local`, `alloc_local`,
`finalize_locals`, `rename`, `dup`, `drop`, `branch_align`, `jump`, `function_call`,
`enum_init`, `enum_match`, `struct_construct`, `struct_deconstruct`, `withdraw_gas`,
`redeposit_gas`, `revoke_ap_tracking`, `disable_ap_tracking`, `enable_ap_tracking`.
(All 28 are in the `supported_ids()` list of 2.22.0.)

Exit criteria:
- `hs/hc-compile` and `rs/` (via `hc-core`/`hc-casm` and an M1 compile path) produce CASM
  byte-identical to the oracle on every corpus case restricted to the subset (D-ORACLE-CASM
  = 0 diffs).
- D-HS-RS = 0 diffs, including certificates.
- `hc-check` accepts every corpus output; `check_sound` proved with no forbidden axioms.
- Every subset libfunc has `status = "certified"`.
- Forgery classes F-INSTANCE, F-HINT, F-BRANCH, F-AP have at least one forgery per subset
  libfunc where applicable, all rejected.

## M2 All libfuncs, forgeries in CI

Exit criteria:
- Every generic id in `all.json` (282) is `certified`. Test-only ids (`print`, `cheatcode`,
  and the other three outside `all.json`) are at least `reproduced`, with an explicit note.
- Corpus covers every id in `all.json` (a `hc-conform coverage` command, added at M2, reports 282/282).
- All forgery classes of [09 §9.3](09-conformance-and-forgeries.md) populated; mutation
  score 100 % per class; runs in CI on every change.
- D-SIERRA-SIM and D-GEN pass.
- Trusted base size (lines of `spec/` + `checker/` excluding per-libfunc proofs) measured
  and recorded (REQ-SND-6).

## M3 Cost-driven Sierra→CASM optimiser with lower bounds

Exit criteria:
- A calibrated cost table for a pinned stwo-cairo commit (§6.4), with held-out error
  recorded.
- Every libfunc has `lower_bound.json` (kind at least `trivial`); the 20 hottest by
  benchmark profile have `searched` or `proved` bounds.
- Optimised outputs are certified (no uncertified output in headline numbers).
- Scoreboard shows per-program results vs upstream; whatever they are, they are
  published honestly. The 1.3x to 3x estimate is either confirmed, revised, or retracted.

## M4 LIR→Sierra certified

Exit criteria:
- LIR defined in `spec/` with semantics; `hs/` generates Sierra from LIR obtained by
  translating upstream lowering output (we do not need our own front end yet).
- `hc-check lir-sierra` accepts the corpus; forgeries for each LIR→Sierra obligation.
- Per-value representation choice active, with interval claims certified.
- Generated Sierra uses only `all.json` libfuncs and passes upstream's Sierra→CASM
  compilation (declarability check).

## M5 Front end and Core lint

Exit criteria:
- `hs/hc-front` parses, resolves, type-checks and monomorphises the corpus to Core.
- Core lint (INV-CORE-*) clean on the corpus.
- D-FRONT passes: our Sierra and the oracle's agree by execution on generated inputs.
- Known gaps against upstream language features listed explicitly.

## M6 Rust production compiler parity

Exit criteria:
- `rs/hc-cli` compiles the corpus from Cairo to certified CASM; output identical to `hs/`.
- Works as the compiler for a Scarb project (mechanism TBD: Scarb plugin or replacement
  binary; NEEDS-VERIFICATION of Scarb's extension points) with the Scarb/cairo version
  skew resolved (R-07).
- Language-server compatibility: diagnostics surfaced through the existing Cairo
  language server protocol (scope TBD in an ADR).
- Compile time within 2x of upstream on the benchmark set (measured, not claimed).
- State the highest verified stage for each release. A source-level claim requires
  [REQ-SND-11 through REQ-SND-15](17-source-assurance.md#178-implementation-order-and-exit-criteria).
  Withhold that claim while any corresponding proof or premise remains open.
