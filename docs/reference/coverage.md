# What verification covers

This page has the numbers behind the table in the [README](../../README.md#coverage), then explains how the project measures its own
proofs, and lists the longer reports. We chose the inputs, so the numbers say little about your program.

## The numbers for `hc certify`

<!-- coverage: made from conformance/certify-coverage.json and bench/contracts/original.json by tools/test_docs.py --write -->
| Input | Total | Certified (Sierra to CASM) | Also a proof about the possible results | Source to CASM: same results in every accepted run that returns | Source to CASM: the same, but the proof does not show that a run exists | Source to CASM: the same if the run starts with enough gas | Source to CASM: only for this exact file |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Test programs, compiled with gas (the default) | 100 | 100 | 39 | 14 | 8 | 7 | 7 |
| The same programs, compiled without gas | 100 | 99 | 34 | 11 | 9 | 0 | 0 |
| Starknet example contracts | 17 | 17 | 1 | - | - | - | - |

All inputs are for Cairo 2.22.0. The compiler refuses 1 of them without gas, because the program asks for its gas.

**Calls of the example contracts.**

- Calls that end are covered for 99 of 116 entry points: all of them in 11 contracts, and none in 4.
- This holds under the [assumptions about Starknet](../assumptions.md#calls-of-a-contract), and only with `--require finished-calls-listed`.
- The claim `contract-class`, which needs a prover of its own, holds for 0 of these contracts.

**Entry points as written in Cairo. This check is experimental. `hc certify` runs it only with `--source`, and it gives no claim.**

- For 88 of the 116 entry points, `hc-check contract-source` also compares finished calls with [the entry point as written in Cairo](../spec/24-source-to-sierra.md#248-entry-points-of-contracts): all of them in 7 contracts, and none in 6.
- Four reviews found thirteen sources that it accepted wrongly before the release, and we found two more. The fourth review also found a way round the tool for the cross-check.
- Its reading of Cairo is tested and not proved. It is no defence against someone who writes the source to deceive you.

**The official front end.**

- With `--frontend upstream`, the official Cairo compiler makes the Sierra, and nothing is claimed about the source.
- 100 of 100 test programs with gas are certified, and 12 of 12 small programs. Our own front end compiles 12 of these small ones.

**Optimized contracts.** `hc certify NEW --original OLD` compares an optimized contract with the original.

- 29 of 29 classes have the claim `optimized-to-original`: 12 public ones and 17 examples, with 522 entry points.
- In 11 of these classes the optimizer changed nothing, so the claim compares equal programs there. 292 of the entry points can reach code that it changed.
- All of the entry points need [assumptions about Starknet and the caller](../assumptions.md#original). 221 need no assumption about types inside the contract.
<!-- end of coverage -->

The default build has no [optional class prover](../spec/metered-calls.md#require-a-call-proof), and the table is for that build.

What the columns mean:

- **A proof about the possible results** is the claim [`typed-family`](../guide/read-a-report.md#claims).
- **The four columns from source to CASM are different claims, so do not add them up.** Each program counts in one of them.
- **A run exists:** shown only for [memory with much room between its parts](../assumptions.md#honest-runs-only).
- **Enough gas:** the report prints a bound for each turn of a loop and each recursive call. A run that starts with less may
  panic with `Out of gas`, and the proof does not say if it really needed more. It also does not show that a run exists.
- **Only for this exact file:** we wrote a specification for this text. Any change of the file ends the proof.

## Complete and partial certificates

Use `hc-check sierra-casm-complete` with the same arguments as
`hc-check sierra-casm` to refuse partial certificates. This policy also
runs inside `hc verify --require-complete` for every included lowering.
A single unproved Sierra statement makes the program partial. The Rust
driver reports the number of gaps and the first eight zero-based statement
indices with their libfunc IDs. A diagnostic beginning with `#3`
points to the fourth statement in the Sierra JSON. A loop counts
once per static statement regardless of its runtime iteration count.
The [typed refinement decision](../adr/0022-typed-refinement.md) explains
which conclusions require additional witnesses.

Run `make proof-gaps` to inspect the pinned regression floor, or
`python3 -I tools/proof_gaps.py --program blake_guarantees` for one case.
Use `--json` to see every program and its Sierra digest. The report uses
the libfunc declaration ID for each missing operation. The nearest preceding
function entry provides context for reading the Sierra file. Shared code
may be reachable from several functions. `make conform` produces
`build/conform/proof-gaps.json` from freshly verified certificates, which
may improve on the floor. Both reports count the pinned metered Sierra
inputs and exclude alternative lowerings emitted by the native front end.

The pinned regression floor requires a complete certificate for every program
of the corpus. `make proof-gaps` prints the number of programs and statements.
Some of the programs use explicit external contracts. For instance, the [BLAKE proof](../adr/0034-returned-word-guarantees.md)
checks callers that consume the returned word guarantees. Direct callers
outside the program still need to enforce the documented bounds.

After `make check`, use `make readiness` to inspect that run’s proof receipts,
native source comparisons, gas probes and optimized replays. The report
links each input to the hashes recorded during the run. Inspect an individual
case with `python3 -I tools/check_readiness.py --program loop_sum`.
Use `--require complete` to fail on partial lowerings across those suites,
`--require gas` for the measured gas comparisons, `--require sierra` for
agreement after declaration renumbering, or `--require all` for all three.
The output of `make readiness` says which criteria your run meets. This report summarizes
local evidence and cannot replace rerunning the checker.

**Read the scope in the checker verdict.** The whole-program Lean theorem
[`check_sound`](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean) applies to
`complete` certificates. For a CASM run that returns in its own frame,
including through calls and loops, it gives a corresponding Sierra execution
under the checker’s interpretation or an ill-typed invocation. Its hypotheses
include total memory, an allocation pointer bound, range-check behaviour and
the stated external contracts. Gas amounts come from verifier-supplied
metadata or the Lean wallet solver with local costs. In a partial certificate,
unproved statements remain assumptions. The theorem starts at Sierra. Source
elaboration and the optimiser's symbolic CASM lift have separate tests and
trust boundaries.

Differential tests compare the two implementations against each other and the upstream oracle.

| Tree   | Language | Role |
| ------ | -------- | ---- |
| `hs/`  | Haskell  | Cairo front end, Sierra backend, optimiser and certificate producer |
| `rs/`  | Rust     | Compiler driver, Sierra backend, separate reference oracle and benchmark tools |
| `spec/`, `checker/` | Lean 4 | Semantics of CASM, Sierra and intermediate languages, plus the checker `hc-check` |

The reference oracle uses pinned `cairo-lang` 2.22.0 dependencies. `make setup` resolves
them and `make rs` builds the oracle.

## Proofs from the Cairo source

[Chapter 24](../spec/24-source-to-sierra.md) describes the checker that reads a Cairo file, with the theorems and
their limits. `make test-source-sierra` runs it on the corpus and on wrong programs. `make source-report`
lists the programs with a claim down to CASM, by strength, and ranks what blocks the others.
[What is missing](../spec/source-frontier.md) lists every known reason for each program, and the order of work.

## Status reports

For the present state and the open points of each command, read [What is ready](command-status.md).

The [release status](../spec/release-status.md) is what the release gate found open on 23 December 2026. Later proofs are not in it.
Two other reports are history, and none of their numbers is a present one: the
[compatibility report](../milestones/BREADTH-status.md) for Cairo 2.19.6, and the
[feature completeness plan](../spec/16-feature-completeness.md) for one commit of December 2026.

The [source assurance specification](../spec/17-source-assurance.md) defines
the release obligations. For a small, unmetered language of closed comparisons,
the [independent Lean checker](../spec/18-independent-assurance.md) reads the
original Cairo file and validates either compiler through a modeled VM return.
The [open addition harness](../spec/18-independent-assurance.md#open-overflowing-addition)
also validates two-input `overflowing_add` for every operand pair at widths
8, 16, 32, 64 and 128 on the exact source templates and compiled layouts.
All current source receipts are experimental. Run `make test-assurance` for
the proof, regression, mutation and stateful replay gates. For a second
execution model, [replay the same bytecode in cairo-vm-lean](../spec/cairo-vm-lean.md)
with `make test-cairo-vm-lean`. Adding the OCaml VM checks every recorded
register triple and populated memory cell on plain runs across the two engines.

The native front end parses source, resolves declarations, checks types and
ownership, lowers to control flow and emits Sierra. Rust's `hc compile-cairo`
uses the same front end via `hc-hs` and then performs its own CASM lowering.
The Rust driver can also run the pinned compiler as a separate process.
Neither backend links it.

**Experimental.** The native front end can give a program other gas charges than
the official compiler, so a program could succeed with one and run out of gas
with the other. Older versions did this on some test programs. The checks of
`make conform` found no difference on the corpus in the last run, at the gas
budgets that they try. That is a test and not a proof.

The corpus was used to develop this front end. On 113 random programs with a lot of nested field arithmetic, it
did worse: its Sierra used more gas than the official one in all 226 runs, 24% more in total and 63% more in the
worst run. The results were the same. That was an ad hoc test on 24 December 2026, whose generator is not in this
repository. For gas-sensitive builds, select `--frontend upstream` and then use the
optimizer, as in [Which front end to use](../guide/optimize-off-chain.md#which-front-end-to-use). See the
[measured transitions](../../bench/portfolio/README.md#metered-compatibility).

The [metered backend benchmarks](../../bench/backend/README.md) include repeatable
compiler timings, bytecode and hint checks, and contract entry budgets.

This compiler is experimental. The [benchmark board](../../bench/board/BOARD.md) has the off-chain measurements.
