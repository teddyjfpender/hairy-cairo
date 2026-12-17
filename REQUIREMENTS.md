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

## Functional

| Id | Requirement | Verification | Milestone |
|----|-------------|--------------|-----------|
| REQ-FUN-1 | `hc-cli compile-sierra` compiles a Sierra program (JSON `VersionedProgram` or text) to CASM bytes, a hint side table, and a Sierra→CASM certificate. | Diff | M1 |
| REQ-FUN-2 | The compiler computes ap-change and gas metadata itself, equal to upstream's linear solvers' output. | Diff | M1 |
| REQ-FUN-3 | Every generic libfunc id in `all.json` (282 in 2.19.6) is supported. | Diff (coverage) | M2 |
| REQ-FUN-4 | `hc-check sierra-casm` accepts or rejects a (Sierra, CASM, certificate) triple with exit codes 0, 1 (reject, with obligation id), 2 (usage/parse). | Forgery, Check | M1 |
| REQ-FUN-5 | An optimisation mode emits certified CASM that may differ from upstream. | Check, Bench | M3 |
| REQ-FUN-6 | `hc-cli` compiles LIR to Sierra with a LIR→Sierra certificate; `hc-check lir-sierra` validates it. | Check, Forgery | M4 |
| REQ-FUN-7 | Generated Sierra uses only libfuncs on the `all.json` list and compiles with upstream's Sierra→CASM. | Diff | M4 |
| REQ-FUN-8 | The front end compiles Cairo to Core and reports Core lint results. | Diff, Lint | M5 |
| REQ-FUN-9 | `rs/hc-cli` compiles Cairo to certified CASM, usable as the compiler for a Scarb project. | Diff, Review | M6 |

## Soundness

| Id | Requirement | Verification | Milestone |
|----|-------------|--------------|-----------|
| REQ-SND-1 | `check_sound`: acceptance by the Sierra→CASM checker implies the refinement theorem of 02-trust-base §2.2, for all prover-written hint values. | Proof | M1 |
| REQ-SND-2 | Every hint output cell is constrained; the checker rejects any hint without an accepted `constrained_by`. | Proof, Forgery (F-HINT) | M1 |
| REQ-SND-3 | Every proved libfunc implementation satisfies OBL-LF-REFINE, -HINT, -AP, -COST. | Proof | M1 (subset), M2 (all) |
| REQ-SND-4 | No `sorry`, `admit`, `axiom`, `native_decide` in `spec/` or `checker/` outside the reviewed allowlist (empty at M0); `#print axioms` of key theorems shows only `propext`, `Classical.choice`, `Quot.sound`. | Lint | M0 |
| REQ-SND-5 | The checker decodes CASM bytes itself; `decode_encode` is proved. | Proof | M1 |
| REQ-SND-6 | The trusted base (spec + checker, excluding per-libfunc proof modules) is measured and recorded; target size set by ADR at M2. | Review | M2 |
| REQ-SND-7 | Every forgery in `conformance/forgeries/` is rejected with its expected obligation id; mutation score 100 % per class. | Forgery | M1 (classes F-INSTANCE, F-HINT, F-BRANCH, F-AP), M2 (all) |
| REQ-SND-8 | LIR→Sierra acceptance implies backward simulation of LIR by Sierra. | Proof | M4 |
| REQ-SND-9 | Interval (representation) claims in LIR are certified (INV-LIR-5). | Proof, Forgery | M4 |
| REQ-SND-10 | CASM produced by an uncertified path (`--unsafe-research`) cannot be emitted with a certificate and is labelled as such in every output. | Lint, Review | M3 |

## Fidelity

| Id | Requirement | Verification | Milestone |
|----|-------------|--------------|-----------|
| REQ-FID-1 | Without optimisation flags, CASM bytes and hints are identical to cairo-lang 2.19.6 on every corpus case. | Diff (D-ORACLE-CASM) | M1 (subset), M2 (all) |
| REQ-FID-2 | Haskell and Rust outputs (CASM, hints, certificates) are byte-identical. | Diff (D-HS-RS) | M1 |
| REQ-FID-3 | Lean Sierra evaluator, upstream Sierra simulator, and CASM execution agree on corpus and generated programs. | Diff (D-SIERRA-SIM, D-GEN) | M2 |
| REQ-FID-4 | Optimised CASM returns the same results as upstream CASM on all corpus inputs and generated inputs. | Diff (D-EXEC) | M3 |
| REQ-FID-5 | No optimised implementation exceeds the upstream gas-table cost for its libfunc. | Proof (OBL-LF-COST) | M3 |
| REQ-FID-6 | Our front end's Sierra agrees with the oracle's by execution on generated inputs. | Diff (D-FRONT) | M5 |
| REQ-FID-7 | The upstream pin is exactly 2.19.6 for every `cairo-lang-*` crate; upgrading follows 01 §1.1. | Lint | M0 |

## Performance and cost

| Id | Requirement | Verification | Milestone |
|----|-------------|--------------|-----------|
| REQ-PERF-1 | Cost metrics are measured from execution (steps, memory cells, holes, builtin instances, bytecode length, opcode mix); no hand-weighted objective anywhere in the optimiser. | Review, Lint | M3 |
| REQ-PERF-2 | Cost tables are versioned, immutable, and every entry has a status and provenance; uncalibrated entries are flagged in every output that uses them. | Lint | M3 |
| REQ-PERF-3 | Every libfunc implementation has a `lower_bound.json`; the 20 hottest have `searched` or `proved` bounds. | Lint, Review | M3 |
| REQ-PERF-4 | Scoreboard results are produced only by `hc-bench run` on a clean tree, compared against upstream in the same run. | Bench | M3 |
| REQ-PERF-5 | `hc-check` runs in time linear in program size plus certificate size (glue checks); time on the largest corpus case is recorded. | Bench | M2 |
| REQ-PERF-6 | Rust compile time within 2x of upstream on the benchmark set. | Bench | M6 |

## Tooling

| Id | Requirement | Verification | Milestone |
|----|-------------|--------------|-----------|
| REQ-TOOL-1 | `make check-layout` enforces the canonical tree (11 §11.1). | Lint | M0 |
| REQ-TOOL-2 | `make lint` enforces DEP-1 to DEP-10 and the Lean policy; Haskell builds with `-Wall -Werror`; Rust with `clippy -D warnings` and `fmt --check`; hlint/ormolu run when installed and are skipped with a notice otherwise. | Lint | M0 |
| REQ-TOOL-3 | `rs/hc-oracle` builds offline against =2.19.6 and exposes: list libfuncs, Cairo→Sierra, Sierra→CASM, run with resource counts. | Diff | M0 (libfuncs), M1 (rest) |
| REQ-TOOL-4 | `libfuncs/<id>/` exists for every generic id, generated from `hc-oracle libfuncs`, never hand-created. | Lint | M0 |
| REQ-TOOL-5 | Corpus `MANIFEST.json` lists sha256 and provenance for every pinned artefact; verification is part of `make check`. | Lint | M1 |
| REQ-TOOL-6 | Tools run as `python3 -I`, stdlib only. | Lint | M0 |

## Process

| Id | Requirement | Verification | Milestone |
|----|-------------|--------------|-----------|
| REQ-PROC-1 | Every number in docs or results comes from a recorded command or is marked UNMEASURED. | Review | M0 |
| REQ-PROC-2 | Claims about Starknet protocol, security, or regulation are marked NEEDS-VERIFICATION until checked against a primary source. | Review | M0 |
| REQ-PROC-3 | Changes to `spec/`, `checker/`, the axiom allowlist, the upstream pin, the Lean toolchain or certificate formats require an ADR. | Review | M0 |
| REQ-PROC-4 | No upstream source vendored or copied; dependencies only, with file-path citations. | Lint (DEP-7), Review | M0 |
| REQ-PROC-5 | No git submodules. | Lint (DEP-8) | M0 |
| REQ-PROC-6 | An accepted forgery is a soundness incident: issue labelled `soundness`, minimal reproducer kept in the forgery suite forever. | Review | M1 |
| REQ-PROC-7 | Local commits only from automation; pushing is a human decision. | Review | M0 |
