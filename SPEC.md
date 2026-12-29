# hairy-cairo engineering specification

Owner: the hairy-cairo maintainers. This page has the goals, the limits and the map of the chapters.
The goals and milestones are from the start of the project. For the present state, see
[what is ready](docs/reference/command-status.md) and [the numbers](docs/reference/coverage.md). Every number in this
specification was produced by a command recorded next to it, or is marked
UNMEASURED. Claims about Starknet protocol behaviour, security or regulation are
marked NEEDS-VERIFICATION until checked against a primary source.

> **Supported target.** Cairo 2.22.0 is the only supported target and the only profile in the
> release gate (`make check`, `make production-preflight`).

## 1. Purpose

hairy-cairo is a certifying compiler for Cairo. It compiles

```
Cairo source → Core → Lowered IR (LIR) → Sierra → CASM
```

For a certified stage, `hc-check` checks evidence against a Lean specification
(`spec/`, package `HairyCairoSpec`) of its endpoints. A verdict applies only to
the artifacts, semantics and hypotheses of that stage. A correct lowering can
preserve a mistake made earlier. [Chapter 17](docs/spec/17-source-assurance.md)
defines the stronger source claim and the missing proofs.
[Chapter 18](docs/spec/18-independent-assurance.md) documents the executable
proof chain for a closed comparison fragment. Production verification of
general Cairo remains open.

Two implementations exist and are kept honest by each other, not by hand-syncing:

- `hs/` (Haskell): reference compiler, cost-driven optimiser, independent certificate
  producer. Optimisation research happens here first.
- `rs/` (Rust): production compiler for Scarb and the language server, and the wrapper
  around the upstream oracle (`cairo-lang` 2.22.0 crates).

Both must produce byte-identical CASM and certificates on the conformance corpus.
Improvements move between them through the spec, the per-libfunc data in `libfuncs/`
and the cost tables in `bench/cost-tables/`, never by porting code line by line.

## 2. Goals

Each goal is measurable; the requirement IDs are in [REQUIREMENTS.md](REQUIREMENTS.md).

| # | Goal | Measure | Milestone |
|---|------|---------|-----------|
| G1 | Reproduce upstream Sierra→CASM byte for byte on the corpus | `hc-conform` diff count = 0 against cairo-lang 2.22.0 | M1 |
| G2 | Every emitted CASM program is certified | `hc-check` accepts 100 % of corpus outputs; rejects 100 % of forgeries | M1 (subset), M2 (all libfuncs) |
| G3 | No unconstrained prover-supplied value survives | Forgery class F-HINT has full coverage, all rejected | M2 |
| G4 | Lower generated-code cost, measured | Scoreboard metrics (steps, holes, range checks, builtins, estimated stwo-cairo cells) per program vs upstream | M3 |
| G5 | Known distance to optimal | Every libfunc implementation in `libfuncs/` has a `lower_bound.json` | M3 |
| G6 | Certified LIR→Sierra | `hc-check` validates the LIR→Sierra certificate on the corpus | M4 |
| G7 | Own front end with a linted Core | Front end compiles the corpus; Core lint is clean; outputs differential-tested against upstream | M5 |
| G8 | Production parity in Rust | `rs/` drop-in for Scarb on the corpus; output identical to `hs/` | M6 |

## 3. Non-goals

- **A fully verified compiler.** We do not prove the compilers correct. We prove the
  checker sound with respect to the spec (ADR 0001).
- **Certifying the full front end before M6.** Isolated formal fragments and
  differential tests can improve assurance earlier. The whole-source designation
  remains unavailable until the obligations in chapter 17 are met.
- **Changing on-chain Starknet behaviour.** Starknet contracts are declared as Sierra
  and compiled to CASM by the official compiler (NEEDS-VERIFICATION, see
  [01-compat](docs/spec/01-compat.md)). Our Sierra→CASM improvements apply off-chain
  (stwo-cairo proving, bootloader programs, Cairo executables) unless upstreamed.
- **Faster compile times as a headline.** Upstream is already native Rust.
- **Vendoring upstream.** cairo-lang is Apache-2.0; we depend on it and cite paths.
- **A new Cairo dialect.** Source language is whatever cairo-lang 2.22.0 accepts.

## 4. Where large gains are realistic, and where they are not

Honest expectations, so nobody is surprised later.

| Axis | Expected gain | Basis |
|------|---------------|-------|
| **Assurance** | Large (the "orders of magnitude" axis) | The upstream code that must currently be trusted for Sierra→CASM alone is cairo-lang-sierra-to-casm (10,444 non-test lines), cairo-lang-casm (3,425), cairo-lang-sierra-gas (3,010), cairo-lang-sierra-ap-change (1,249) and much of cairo-lang-sierra (15,291). Command in [02-trust-base](docs/spec/02-trust-base.md). The replacement trusted base is the Lean spec plus checker, target size UNMEASURED until M2. Gains here are qualitative (bugs that can no longer reach a prover) more than a single ratio. |
| **Generated-code cost** | Modest: estimated 1.3x to 3x on proving cost for arithmetic-heavy programs, **unproven** | Sources: per-value representation choice removes range checks; cross-statement fusion removes `store_temp` traffic; superoptimised libfunc bodies. This was the first estimate. [Measured on contracts](docs/spec/28-results.md) that no setting was tuned on, the median successful call saves nothing. The lower bounds (G5) are not done. |
| **Compile speed** | Small | Sierra→CASM is close to linear in program size upstream; we might win constant factors in the Haskell or Rust path, but it is not a goal. |

## 5. Chapter map

| Chapter | Summary |
|---------|---------|
| [00-overview](docs/spec/00-overview.md) | Architecture in one page; data flow; who produces and who checks what. |
| [01-compat](docs/spec/01-compat.md) | Pinned upstream (2.22.0), the Scarb that projects need, Starknet deployment model, allowed-libfunc lists, measured upstream facts. |
| [02-trust-base](docs/spec/02-trust-base.md) | What is trusted, what is checked, what is merely tested. The soundness theorem we owe. |
| [03-pipeline-and-IRs](docs/spec/03-pipeline-and-IRs.md) | Each IR: definition, invariants, who checks them. Cairo AST, Core, LIR, Sierra, CASM-IR, CASM bytes. |
| [04-certificates](docs/spec/04-certificates.md) | Certificate formats per stage, starting with Sierra→CASM: per-libfunc proof references plus per-program glue obligations. |
| [05-lean-spec](docs/spec/05-lean-spec.md) | Lean module map for `spec/` and `checker/`; axiom policy; proof obligations per libfunc. |
| [06-cost-model](docs/spec/06-cost-model.md) | Metrics, versioned cost tables with provenance, calibration procedure. No hand weights. |
| [07-optimiser](docs/spec/07-optimiser.md) | History: the first plan of the optimizer, which chapter 27 replaces. E-graph over LIR/Sierra with extraction by measured cost, per-value representation, superoptimised sequences, lower bounds. |
| [08-two-implementations](docs/spec/08-two-implementations.md) | Haskell and Rust roles; how improvements flow; what "identical" means. |
| [09-conformance-and-forgeries](docs/spec/09-conformance-and-forgeries.md) | Corpus, manifests, forgery classes, mutation operators, CI policy. |
| [10-benchmarks](docs/spec/10-benchmarks.md) | Programs, scoreboard schema, provenance, honesty rules. |
| [11-layout-and-dependency-rules](docs/spec/11-layout-and-dependency-rules.md) | Canonical tree, dependency rules, the lint that enforces them. |
| [12-coding-standards](docs/spec/12-coding-standards.md) | Lean, Haskell, Rust and Python standards. |
| [13-roadmap](docs/spec/13-roadmap.md) | History: the first plan, with the milestones M0 to M6 and their exit criteria. |
| [14-risks](docs/spec/14-risks.md) | Risk register with owners, triggers and mitigations. |
| [15-front-end](docs/spec/15-front-end.md) | Front-end pipeline, IRs (Syntax, Core, Lowered), module boundaries and fidelity ladder. |
| [16-feature-completeness](docs/spec/16-feature-completeness.md) | History: the work that was open at one commit of December 2026, with acceptance criteria for Haskell, Rust and Lean. |
| [17-source-assurance](docs/spec/17-source-assurance.md) | Source legality, semantic preservation, constant evaluation, executable Lean controls and conditions for a source-level claim. |
| [18-independent-assurance](docs/spec/18-independent-assurance.md) | A checker that reads the original Cairo file of a small language, and follows it to a return of the VM. |
| [19-end-to-end](docs/spec/19-end-to-end.md) | One claim from source to the Cairo machine: observations, refinement order, resources, admissible inputs, the host contract and their controls. |
| [20-cairo-source-semantics](docs/spec/20-cairo-source-semantics.md) | A reader and an executable semantics for a Cairo fragment: from source bytes to a core program, values, corelib operations, evaluation order, outcomes, soundness of the checker, termination, gas and the comparison with upstream. |
| [21-target-progress](docs/spec/21-target-progress.md) | Whole programs from Sierra to CASM: accepted runs of any prover, honest runs that must return, the view of the result, the classes with proved soundness for every accepted memory, and what is open. |
| [22-simulation](docs/spec/22-simulation.md) | Transition systems with adversarial choices, measured matching, the evidence each pass supplies to obtain semantic preservation, and the shared witness format with its local checks. |
| [23-machine-models](docs/spec/23-machine-models.md) | The models of the Cairo machine: which runs a proof system accepts, what an honest VM does, and which theorems connect them. |
| [24-source-to-sierra](docs/spec/24-source-to-sierra.md) | One proved checker from Cairo source bytes to the Sierra of any front end: the statement, the symbolic exploration, loops and recursion, exact panic words, gas counters, the composition down to accepted CASM runs, measurements and limits. |
| [25-improvement](docs/spec/25-improvement.md) | The claim that a rewritten contract never costs more gas, its limits and its checker. |
| [26-starknet-host](docs/spec/26-starknet-host.md) | The model of a Starknet call, the theorem about calls of a contract class that end, and which real contracts it covers. |
| [27-optimizer](docs/spec/27-optimizer.md) | The one optimizer: rules, search, prices, certificate and refusals. |
| [28-results](docs/spec/28-results.md) | Measured gas, dearer calls, low budgets, code lines, checking time and what is open. |
| [29-same-behaviour](docs/spec/29-same-behaviour.md) | The claim that two programs do the same without regard to gas, its checker and `hc same`. |
| [30-claims-of-commands](docs/spec/30-claims-of-commands.md) | What stands behind each claim that `hc gas`, `advise`, `bound`, `op`, `rule` and `same` print, and what it does not say. |

Decisions with lasting consequences are recorded as ADRs in [docs/adr/](docs/adr/).

## 6. Lessons carried from Hairy

Hairy is an RV64 → AIR compiler in the same family of projects. Five lessons are design
rules here:

1. **Optimise measured cost**, never node or instruction counts with hand-picked weights
   ([06](docs/spec/06-cost-model.md), ADR 0004).
2. **Choose a representation per value** (felt252, bounded_int, u8 to u128, u256 limbs) so
   range checks are placed only where they are needed ([07](docs/spec/07-optimiser.md)).
3. **Every hint output must be constrained.** An unconstrained prover-supplied value is a
   soundness bug; `hc-check` rejects such CASM ([04](docs/spec/04-certificates.md), ADR 0006).
4. **Reproduce upstream byte for byte first, then improve**; give every kernel a lower bound
   ([13](docs/spec/13-roadmap.md) and [07](docs/spec/07-optimiser.md), the first plans). The lower bounds are not done.
5. **Forgery and mutation corpora run in CI; numbers are honest, reproducible and carry
   provenance** ([09](docs/spec/09-conformance-and-forgeries.md), [10](docs/spec/10-benchmarks.md)).

## 7. Glossary

| Term | Meaning |
|------|---------|
| **Cairo** | The high-level language accepted by cairo-lang 2.22.0. |
| **Core** | hairy-cairo's typed, monomorphic, linearity-explicit core calculus produced by the front end. |
| **LIR** | Lowered IR: SSA blocks with explicit implicits, panics, and per-value representations. Modelled on upstream `cairo-lang-lowering` `Lowered`. |
| **Sierra** | Safe Intermediate Representation; the program format in `cairo-lang-sierra` `program.rs`. Declared on Starknet. |
| **CASM** | Cairo assembly; instructions in `cairo-lang-casm` `instructions.rs`, encoded to field elements by `encoder.rs`. |
| **Libfunc** | A Sierra library function: a generic id (for example `u128_overflowing_add`) specialised by generic arguments. 288 generic ids in 2.22.0. |
| **Invocation** | The CASM implementation of one libfunc call; upstream code in `cairo-lang-sierra-to-casm/src/invocations/`. |
| **Glue** | Everything in a CASM program that is not a libfunc body: the stack layout between statements, ap tracking, gas wallet, branch targets, relocations, function prologues. |
| **Hint** | Non-deterministic prover-side code attached to a CASM instruction (`cairo-lang-casm/src/hints/mod.rs`). Its outputs are untrusted. |
| **Constrained** | A memory cell is constrained if every accepting execution determines it up to the libfunc's declared nondeterminism. |
| **Certificate** | Data emitted by a compiler stage that lets `hc-check` validate that stage's output without trusting the compiler. |
| **Oracle** | The upstream cairo-lang 2.22.0 crates, wrapped by `rs/hc-oracle`. |
| **Forgery** | A deliberately wrong CASM program or certificate that `hc-check` must reject. |
| **Cost table** | A versioned mapping from CASM/resource events to estimated prover cost, with provenance. |
| **Lower bound** | A recorded, justified minimum cost for implementing a libfunc or kernel. |
| **stwo-cairo** | The STARK prover for Cairo programs built on stwo; our proving-cost target. |
| **UNMEASURED** | Marker for a number we have not produced by a recorded command. |
| **NEEDS-VERIFICATION** | Marker for a protocol, security or regulatory claim not yet checked against a primary source. |
