# hairy-cairo requirements

Each requirement has an id `REQ-<AREA>-<n>`, a verification method, and the milestone in
which it must first hold. Once a requirement holds, it holds at every later milestone.
Ids are never reused; a withdrawn requirement is struck through with a reason.

Areas: **FUN** functional, **SND** soundness, **FID** fidelity to upstream, **PERF**
performance and cost, **TOOL** tooling, **PROC** process.

Verification methods: **Proof** (Lean theorem, no forbidden axioms), **Check** (hc-check
on outputs), **Diff** (differential test via `rs/hc-conform`), **Forgery** (forgery suite),
**Bench** (scoreboard via `rs/hc-bench`), **Lint** (`tools/` or compiler warnings),
**Review** (human review against a checklist).

The **Where** column names the make target or test that verifies a requirement today.
`—` means nothing verifies it yet: the requirement is for a future milestone and its
check is part of that milestone's exit criteria ([13-roadmap](docs/spec/13-roadmap.md)).
Requirements due at M0 must have a Where entry.

Work item IDs in the Where column refer to the
[feature completeness plan](docs/spec/16-feature-completeness.md).
The [baseline](docs/milestones/completeness-baseline.md) records the
tested scope and reproduction commands. Both are history, of December 2026: they explain
the IDs, and are no list of what is open now. That is in [What is ready](docs/reference/command-status.md).
A partial entry leaves the requirement open.

## Functional

| Id | Requirement | Verification | Milestone | Where |
|----|-------------|--------------|-----------|-------|
| REQ-FUN-1 | A `compile-sierra` command of both CLIs (`hc`, `hc-hs`) compiles a Sierra program (JSON `VersionedProgram` or text) to CASM bytes, a hint side table, and a Sierra→CASM certificate. | Diff | M1 | `hc-conform differential` compares text and JSON compilation, CASM, hints and v1 certificates. |
| REQ-FUN-2 | The compiler computes ap-change and gas metadata itself, equal to upstream's linear solvers' output. | Diff | M1 | Partial. `tools/check_gas.py` checks gas metadata and `tools/check_entry_costs.py` checks entry constraints. Track separate AP coverage in X-2. |
| REQ-FUN-3 | Every generic libfunc id in `all.json` (283 in 2.22.0) is supported. | Diff (coverage) | M2 | `tools/check_sierra.py` covers generic IDs across pinned and direct Sierra. See [allowlist and specialization limits](docs/milestones/completeness-baseline.md#libfunc-coverage). |
| REQ-FUN-4 | `hc-check sierra-casm` accepts or rejects a (Sierra, CASM, certificate) triple with exit codes 0, 1 (reject, with obligation id), 2 (usage/parse). | Forgery, Check | M1 | — |
| REQ-FUN-5 | An optimisation mode emits certified CASM that may differ from upstream. | Check, Bench | M3 | Partial. `tools/check_optimized.py` replays unmetered bundles. See X-3 and LN-4 for the outstanding cost and proof work. |
| REQ-FUN-6 | `hc-hs` compiles LIR to Sierra with a LIR→Sierra certificate; `hc-check lir-sierra` validates it. | Check, Forgery | M4 | — |
| REQ-FUN-7 | Generated Sierra uses only libfuncs on the `all.json` list and compiles with upstream's Sierra→CASM. | Diff | M4 | — |
| REQ-FUN-8 | The front end compiles Cairo to Core and reports Core lint results. | Diff, Lint | M5 | Partial. `hs/hc-front` produces Core. HS-2 specifies the independent Core and Lowered lint reports. |
| REQ-FUN-9 | `rs/hc-cli` (`hc`) compiles Cairo to certified CASM, usable as the compiler for a Scarb project. | Diff, Review | M6 | Partial. `tools/check_scarb.py` exercises the workspace and consumer. RS-2 covers the build integration and class artifacts. |

## Soundness

| Id | Requirement | Verification | Milestone | Where |
|----|-------------|--------------|-----------|-------|
| REQ-SND-1 | `check_sound`: acceptance by the Sierra→CASM checker implies the refinement theorem of 02-trust-base §2.2, for all prover-written hint values. | Proof | M1 | [`check_sound`](checker/HairyCairoChecker/SierraCasm/Kernel.lean) applies to complete certificates under the [documented assumptions](docs/spec/05-lean-spec.md#what-a-complete-certificate-proves). |
| REQ-SND-2 | Every hint output cell is constrained; the checker rejects any hint without an accepted `constrained_by`. | Proof, Forgery (F-HINT) | M1 | — |
| REQ-SND-3 | Every proved libfunc implementation satisfies OBL-LF-REFINE, -HINT, -AP, -COST. | Proof | M1 (subset), M2 (all) | Partial. See [per-specialization proofs](libfuncs/README.md) and LN-4 for the cost obligation. |
| REQ-SND-4 | No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` in `spec/` or `checker/` outside the reviewed allowlist (empty at M0); `#print axioms` of key theorems shows only `propext`, `Classical.choice`, `Quot.sound`. | Lint | M0 | `make lint-structure` (DEP-5), `make audit-axioms` |
| REQ-SND-5 | The checker decodes CASM bytes itself; `decode_encode` is proved. | Proof | M1 | — |
| REQ-SND-6 | The trusted base (spec + checker, excluding per-libfunc proof modules) is inventoried and measured. Review membership and snapshot changes without a line cap. | Review | M2 | [ADR 0046](docs/adr/0046-lean-trust-budget.md), `python3 -I tools/check_trusted_base.py`. |
| REQ-SND-7 | Every forgery in `conformance/forgeries/` is rejected with its expected obligation id; mutation score 100 % per class. | Forgery | M0 (F-ENCODE, F-CERT; exit status only), M1 (F-INSTANCE, F-HINT, F-BRANCH, F-AP, with obligation ids), M2 (all) | Partial. `hc-conform forgeries` checks claimed sites. The [scope regression and unclaimed edits](docs/milestones/completeness-baseline.md#lean-checks) are tracked in LN-1. |
| REQ-SND-8 | LIR→Sierra acceptance implies backward simulation of LIR by Sierra. | Proof | M4 | — |
| REQ-SND-9 | Interval (representation) claims in LIR are certified (INV-LIR-5). | Proof, Forgery | M4 | — |
| REQ-SND-10 | CASM produced by an uncertified path (`--unsafe-research`) cannot be emitted with a certificate and is labelled as such in every output. | Lint, Review | M3 | — |
| REQ-SND-11 | Independently validate the source closure, language profile, static legality, method selection and complete input domain before claiming source correctness. | Proof, Review | M6 | Partial. [Closed single-file reader](spec/HairyCairoSpec/Source/Reader.lean). General Cairo elaboration and independent review remain open. |
| REQ-SND-12 | Every certified constant or rewrite has independent authorization and exact contextual semantics. A valid guessed result cannot legalize an unsupported operation. | Proof, Check, Diff | M6 | Partial. [Closed Core and contextual folding](spec/HairyCairoSpec/Source/Closed.lean), `make test-assurance`. |
| REQ-SND-13 | Every source-certified translation preserves all observations in both directions, with honest progress, safety and typed entry evidence. | Proof | M6 | Partial. [Closed VM, Sierra and placed LIR proofs](checker/HairyCairoChecker/Source/Translation.lean) and [open addition assurance tests](docs/spec/18-independent-assurance.md#open-overflowing-addition). General typed and effectful execution remains open. |
| REQ-SND-14 | Compose checks across identical artifacts under the verifier's policy. Bind decoding and execution to the published bytes and discharge all assumptions. | Proof, Check | M6 | Partial. [Source bundle replay](docs/spec/18-independent-assurance.md#run-the-check) and [local class comparison](docs/spec/class-binding.md). Deployment and decoder review remain open. |
| REQ-SND-15 | Withhold source certification on missing evidence, unsupported semantics, mismatches and failed checks. Require independent review and permanent versioned regressions. | Check, Review, Diff | M6 | Partial. [Publication controls](docs/spec/publication.md) and [regression inventory](conformance/probes/equality/obligations.json). All new receipts withhold production status. |

## Fidelity

| Id | Requirement | Verification | Milestone | Where |
|----|-------------|--------------|-----------|-------|
| REQ-FID-1 | Without optimisation flags, CASM bytes and hints are identical to cairo-lang 2.22.0 on every corpus case. | Diff (D-ORACLE-CASM) | M1 (subset), M2 (all) | `hc-conform differential` compares each backend with the oracle on the pinned Sierra, excluding only CASM producer attribution. |
| REQ-FID-2 | Haskell and Rust outputs (CASM, hints, certificates) are byte-identical. | Diff (D-HS-RS) | M1 | `hc-conform differential` compares the Rust and Haskell CASM, hints and v1 certificates. `tools/check_gas.py` also compares registry claims. |
| REQ-FID-3 | Lean Sierra evaluator, upstream Sierra simulator, and CASM execution agree on corpus and generated programs. | Diff (D-SIERRA-SIM, D-GEN) | M2 | — |
| REQ-FID-4 | Optimised CASM returns the same results as upstream CASM on all corpus inputs and generated inputs. | Diff (D-EXEC) | M3 | Partial. `tools/check_optimized.py --full` covers [structured unmetered cases](docs/milestones/completeness-baseline.md#optimization). See X-3. |
| REQ-FID-5 | No optimised implementation exceeds the upstream gas-table cost for its libfunc. | Proof (OBL-LF-COST) | M3 | — |
| REQ-FID-6 | Our front end's Sierra agrees with the oracle's by execution on generated inputs. | Diff (D-FRONT) | M5 | `tools/check_native_generated.py` exercises generated inputs. `tools/check_native.py` and `tools/check_budgets.py` expose [remaining gas differences](docs/milestones/completeness-baseline.md#gas-backlog). |
| REQ-FID-7 | The upstream pin is exactly 2.22.0 for every `cairo-lang-*` crate; upgrading follows 01 §1.1. | Lint | M0 | `make lint-structure` (DEP-6) |

## Performance and cost

| Id | Requirement | Verification | Milestone | Where |
|----|-------------|--------------|-----------|-------|
| REQ-PERF-1 | Cost metrics are measured from execution (steps, memory cells, holes, builtin instances, bytecode length, opcode mix); no hand-weighted objective anywhere in the optimiser. | Review, Lint | M3 | — |
| REQ-PERF-2 | Cost tables are versioned, immutable, and every entry has a status and provenance; uncalibrated entries are flagged in every output that uses them. | Lint | M3 | `make lint-structure` (COST-TABLE); flagging in outputs: `estimated_cells.calibrated` in the scoreboard |
| REQ-PERF-3 | Every libfunc implementation has a `lower_bound.json`; the 20 hottest have `searched` or `proved` bounds. | Lint, Review | M3 | — |
| REQ-PERF-4 | Scoreboard results are produced only by `rs/hc-bench` (`make bench`) on a clean tree, compared against upstream in the same run. | Bench | M3 | — |
| REQ-PERF-5 | `hc-check` runs in time linear in program size plus certificate size (glue checks); time on the largest corpus case is recorded. | Bench | M2 | — |
| REQ-PERF-6 | Rust compile time within 2x of upstream on the benchmark set. | Bench | M6 | Partial. `bench/backend/run.py` measures the backend. RS-4 specifies the comparison for the shipped driver. |

## Tooling

| Id | Requirement | Verification | Milestone | Where |
|----|-------------|--------------|-----------|-------|
| REQ-TOOL-1 | `make lint-structure` enforces the canonical tree (11 §11.1). | Lint | M0 | `make lint-structure` (LAYOUT) |
| REQ-TOOL-2 | `make lint` enforces DEP-1 to DEP-10 and the Lean policy (`make audit-axioms` the axiom half); Haskell builds with `-Wall -Werror`; Rust with `clippy -D warnings` and `fmt --check`; hlint/ormolu run when installed and are skipped with a notice otherwise. | Lint | M0 | `make lint` (`lint-structure`, `lint-rs`, `lint-hs`); `-Wall -Werror` in every `.cabal` `common warnings` stanza |
| REQ-TOOL-3 | `rs/hc-oracle` builds offline against =2.22.0 and exposes: list libfuncs, Cairo→Sierra, Sierra→CASM, run with resource counts. | Diff | M0 (libfuncs), M1 (rest) | `hc-oracle libfuncs` via `make libfuncs`; `compile`, `casm`, `run` via `make conform` and `make bench` |
| REQ-TOOL-4 | `libfuncs/<id>/` exists for every generic id, generated from `hc-oracle libfuncs`, never hand-created. | Lint | M0 | `make lint-structure` (DEP-4); generator `make libfuncs` |
| REQ-TOOL-5 | Corpus `MANIFEST.sha256` lists the sha256 of every pinned artefact and `PROVENANCE.json` how they were produced; verification is part of `make check`. | Lint, Diff | M0 | `make lint-structure` (MANIFEST), `make conform` (`hc-conform verify`) |
| REQ-TOOL-6 | Tools run as `python3 -I`, stdlib only. | Lint | M0 | `make lint-structure` (PYTHON); stdlib-only is review |

## Process

| Id | Requirement | Verification | Milestone | Where |
|----|-------------|--------------|-----------|-------|
| REQ-PROC-1 | Every number in docs or results comes from a recorded command or is marked UNMEASURED. | Review | M0 | review |
| REQ-PROC-2 | Claims about Starknet protocol, security, or regulation are marked NEEDS-VERIFICATION until checked against a primary source. | Review | M0 | review |
| REQ-PROC-3 | Changes to `spec/`, `checker/`, the axiom allowlist, the upstream pin, the Lean toolchain or certificate formats require an ADR. | Review | M0 | review |
| REQ-PROC-4 | No upstream source vendored or copied; dependencies only, with file-path citations. | Lint (DEP-7), Review | M0 | `make lint-structure` (DEP-7), review |
| REQ-PROC-5 | No git submodules. | Lint (DEP-8) | M0 | `make lint-structure` (DEP-8) |
| REQ-PROC-6 | An accepted forgery is a soundness incident: issue labelled `soundness`, minimal reproducer kept in the forgery suite forever. | Review | M1 | — |
| REQ-PROC-7 | Local commits only from automation; pushing is a human decision. | Review | M0 | review |
