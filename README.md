# hairy-cairo

A Cairo compiler with a native Haskell front end, two independent Sierra to
CASM backends in Rust and Haskell, and a Lean certificate checker. The
supported target is Cairo 2.22.0, the default profile and the only profile in the
release gate (`make check`, `make production-preflight`). Cairo 2.19.6 is legacy:
`--target-cairo 2.19.6` still works, but it is no longer part of the release gate
and is pending removal. Its 2.19.6-only checks run only under the opt-in
`make legacy-2.19.6`. See the [contract results](bench/ecosystem/README.md)
and the [execution benchmarks](bench/board/README.md) for measured coverage.

## Install

The tools are built from source. From the root of this repository, run

```sh
make install
export PATH="$PWD/build/bin:$PATH"
```

`make install` first checks that the right versions of Python, Rust, GHC, cabal
and Lean are present. If one is missing, it prints how to get it and builds
nothing. Then it builds the tools, puts them in `build/bin`, and tries them on one
program. It does not build the test suites. `make doctor` runs only the check.

Installation has been tested only on macOS with Apple silicon. See
[Install hairy-cairo](docs/install.md) for the versions, the options, the time and
disk space to expect, and help with errors.

## Check a program

```sh
hc certify program.cairo
```

This compiles the program, runs every check of this build, and prints what is
proved, what the proof assumes and what it does not cover. It also takes a Scarb
project or a contract class. Exit code 0 means certified, 1 not certified and 2 an
error. A certified program is not audited. For most programs the proof starts at
Sierra and does not cover the Cairo source. [Check a program](docs/certify.md)
describes the claims, the options for CI and the JSON report.

## Find where gas goes

```sh
hc gas path/to/package --run
hc gas diff path/to/old path/to/new --max-increase 1%
```

The first command gives the gas of your Starknet Foundry tests to source lines,
also the gas that a call pays for lines that it did not run. The second one names
the edits behind each change, and can fail in CI. Every total is compared with the
gas report of Foundry. These are measurements and not proofs.
[Find where gas goes](docs/gas.md) describes the reports.

```sh
hc advise path/to/package --run --measure
```

This lists changes to the source that save gas in those tests, each with a patch,
the expected saving and the assumption under which it is safe. `--measure` builds
each patch on a copy and runs your tests with it. No file of yours is changed.
The rules read the source text and are not proved.
[Make a contract cheaper](docs/advise.md) describes them.

```sh
hc bound target/dev/shop_Shop.contract_class.json --entry checkout
```

This gives an upper limit of the gas of an entry point for all inputs, and the
path behind it. A loop without a known end or an unknown contract is a named
parameter and never a guess. Lean checks the gas that the program itself takes.
How often a loop runs is computed and not proved.
[Limit the gas of an entry point](docs/bound.md) says exactly which part is which.

## What hairy-cairo is and is not

hairy-cairo is a **certifying compiler with a verified validator**. The compilers
are not proved correct. Each compilation emits certificates, and a validator
proved sound in Lean checks them against the meaning of the input.

- **Does:** for each program the validator accepts, give a kernel-checked proof
  that the compiled artifact matches that meaning, within the stated scope and
  the [trusted base](docs/spec/02-trust-base.md). Optimizers and both backends
  stay untrusted.
- **Does not:** prove the compiler correct for every input. A program outside
  the supported fragment is refused, not certified. Opt-in contracts in the
  trusted base are assumptions until they are proved. No receipt is
  production-ready yet (`production: false`).

## Honest runs and accepted runs

A VM shows what an **honest** run does. A proof about compiled code must cover
**every run a prover could get accepted**, which can include runs no VM would
produce. So we use three models of the Cairo machine:

| Model | What it describes | How we use it |
| --- | --- | --- |
| The published CPU relation of [Avigad et al.](https://arxiv.org/abs/2109.14534) | Which CPU steps the proof system allows, over field elements | The target for claims about compiled code |
| `Casm.Step` | Our own machine model | Internal proofs. For checked code, steps of the published relation are proved to be steps of it. |
| [cairo-vm-lean](https://github.com/starknet-innovation/cairo-vm-lean) | What an honest VM does | An independent cross-check. Its successful runs are proved to be runs of `Casm.Step`. |

> **Example.** A cell holds the plain number `21`, and other data sits at
> address 21. cairo-vm-lean refuses to read through that cell, because a number
> is not an address. The proof system sees only field elements, where the number
> 21 and the address 21 are the same, so the read is a valid step. A proof about
> honest runs alone would miss it.

Neither model is wrong: they answer different questions. The published relation
does not cover builtins or the newer Blake2s and QM31 instructions. For those we
rely on our own clauses and on named assumptions. No claim here covers a deployed
verifier. See [the machine models](docs/spec/23-machine-models.md) for the exact
theorems and limits.

The historical [compatibility report](docs/milestones/BREADTH-status.md) tracks what runs,
which results agree with Cairo 2.19.6, and which claims the checker can prove.
The [release status](docs/spec/release-status.md) lists what the release gate still finds open.
The [feature completeness plan](docs/spec/16-feature-completeness.md) lists
the remaining work and acceptance tests for Haskell, Rust and Lean.
The [source assurance specification](docs/spec/17-source-assurance.md) defines
the release obligations. For a small, unmetered language of closed comparisons,
the [independent Lean checker](docs/spec/18-independent-assurance.md) reads the
original Cairo file and validates either compiler through a modeled VM return.
The [open addition harness](docs/spec/18-independent-assurance.md#open-overflowing-addition)
also validates two-input `overflowing_add` for every operand pair at widths
8, 16, 32, 64 and 128 on the exact source templates and compiled layouts.
All current source receipts are experimental. Run `make test-assurance` for
the proof, regression, mutation and stateful replay gates. For a second
execution model, [replay the same bytecode in cairo-vm-lean](docs/spec/cairo-vm-lean.md)
with `make test-cairo-vm-lean`. Adding the OCaml VM checks every recorded
register triple and populated memory cell on plain runs across the two engines.

The native front end parses source, resolves declarations, checks types and
ownership, lowers to control flow and emits Sierra. Rust's `hc compile-cairo`
uses the same front end via `hc-hs` and then performs its own CASM lowering.
The Rust driver can also run the pinned compiler as a separate process.
Neither backend links it.

**Experimental.** For gas-sensitive builds, select `--frontend upstream`.
The native front end matches ordinary corpus results but can change whether a
program succeeds under a tight gas budget. See the [measured transitions](bench/portfolio/README.md#metered-compatibility).

The [metered backend benchmarks](bench/backend/README.md) include repeatable
compiler timings, bytecode and hint checks, and contract entry budgets.

## Run a program

[Install the tools](#install) and put them on your `PATH`. Then run these commands
from the repository root. The example uses the native compiler, compares gas
amounts with a wallet solved from the pinned local cost table, then runs in the
pinned VM.

```sh
mkdir -p build/example
hc compile-cairo conformance/corpus/loop_sum/program.cairo \
  -o build/example/main.sierra.json
hc-oracle gas-costs build/example/main.sierra.json \
  -o build/example/costs.json
hc compile build/example/main.sierra.json -o build/example/main.casm.json \
  --require-complete --costs build/example/costs.json --receipt build/example/receipt.json \
  --o2-ir build/example/main.ir.json --cert-v1 build/example/proof.json --gas-meta build/example/gas.json
hc-check sierra-casm-complete build/example/main.sierra.json \
  build/example/main.casm.json build/example/proof.json \
  --costs build/example/costs.json --meta build/example/gas.json --json
o2-run run build/example/main.sierra.json --casm build/example/main.ir.json --available-gas 1099511627776
```

## Choose a front end

| Rust `hc` option | What happens |
| --- | --- |
| `--frontend native` (default) | Compile with `hc-hs`, independently of the upstream compiler. |
| `--frontend upstream` | Compile with the pinned oracle for the selected profile. |
| `--frontend compare` | Run both. Emit the native bytes only if the Sierra documents agree after renumbering concrete declarations. |

For example, to require agreement on the program above, run

```sh
hc compile-cairo conformance/corpus/loop_sum/program.cairo \
  --frontend compare -o build/example/compared.sierra.json
```

Comparison preserves declaration order, user type hashes, debug names,
variables, all statement operands and targets, function entries and signatures.
A difference reports `OBL-FRONTEND` and withholds all output. Both front
ends must accept the same source. Use an unchanged source tree during the
build. The policy applies to `compile-cairo`, `optimize` and `verify`. Request
it again when replaying a bundle. Gas costs and receipts bind to the native
Sierra bytes. Agreement with the pinned compiler is a compatibility check.
It provides no proof of the source semantics.

## Choose the verification policy

For a build that must pass verification, use Rust's `hc compile --require-complete`
with versioned Sierra JSON, or `hc compile-cairo --casm FILE --require-complete`.
The driver compares the Rust and Haskell lowerings, including hints and certificates.
It withholds all new output until the Lean kernel accepts every statement and returns
a [receipt](docs/adr/0025-receipts.md) matching the exact input and output bytes.
Metered builds need trusted `--costs` for the precise Sierra input. For unmetered
off-chain code, select `--no-gas`. Ordinary compilation permits partial certificates.

The guarantee starts at Sierra. A complete proof can depend on runtime contracts.
The driver prints the scope counts and records them when given `--receipt FILE`.
Add `--reject-external` to refuse the scopes named `external_*`, including
syscalls and host diagnostics. [Typing, memory and range-check assumptions](checker/README.md#soundness)
still apply. Trust the selected executables and cost authority. Re-run the checker
on the original inputs to confirm any unsigned receipt.

For the [automatic typing fragment](docs/spec/automatic-typing.md), add
`--require-typed --receipt FILE --cert-v1 FILE` and save `--gas-meta FILE`
for metered programs. This also requires `--require-complete`. The stronger
check proves progress and eliminates the failed-precondition alternative
for admitted Sierra inputs. Machine execution still has explicit premises.

For an unmetered field function, add `--prove-entry NAME --proof-id ID`
and `--proof-receipt FILE` to a typed `compile-cairo` build with `--casm FILE`.
The [automatic proof workflow](docs/spec/automatic-proofs.md) constructs
executions for every field input and checks the returned cell against
the supplied source. It refuses when a rule or obligation is missing.

Run `make test-products` to check both native products against the independent
Lean semantics. The [whole-unit workflow](docs/spec/product-proofs.md) can also
compare compiler revisions or require fewer VM steps for every input.

To check a **closed source** and a concrete execution, supply a new directory
and the original file. The second command works with the checker alone.

```sh
src=conformance/probes/equality/runtime.cairo
hc compile-closed "$src" --target-cairo 2.22.0 -o build/example/closed
hc verify-closed build/example/closed --against "$src" --target-cairo 2.22.0
```

Use `--pipeline upstream` on both commands with a separate directory to
audit the pinned compiler. The [verdict table](docs/spec/18-independent-assurance.md#evidence-levels)
separates semantic correctness, compatibility and provenance. There is
no production receipt for general Cairo.

Use `compile-sierra` on either CLI for a textual `.sierra` or versioned
`.sierra.json` input. Add `--claims registry` to request the full set of
available claims for Sierra. `--o2-ir` writes structured instructions for
[off-chain optimisation](bench/o2/README.md) when the format can represent
the program. Rebuild bytecode from a structured document with
`hc assemble-ir build/example/main.ir.json -o build/example/rebuilt.casm.json`.
This checks the instruction encoding, layout and hint structure. A separate
checker replay establishes whether an optimisation is accepted.
The [benchmark board](bench/board/BOARD.md) measures checked
rewrites and records their limits.

## Build and verify optimized code

For off-chain use, the Rust driver can run the Haskell optimizer and require
a Lean check on every selected rewrite. Choose a new output directory for each
build. The driver refuses to replace an existing one.

```sh
src=bench/o1/workloads/felt_loop.cairo
hc optimize "$src" --no-gas --require-complete --require-rewrite -o build/loop
hc verify build/loop --against "$src" --no-gas --require-complete --require-rewrite
o2-run run build/loop/base.sierra.json --casm build/loop/output.ir.json --arg 1000
```

The executable is `output.casm.json`. The runner uses the same instructions in
`output.ir.json`. The [bundle format](docs/adr/0020-checked-builds.md)
records every accepted pass and each lowering's proof scope. Replay needs
the checker, the compiler and your own trusted source. Pass `--sierra` to
both commands to start from versioned Sierra JSON, or `--frontend upstream`
to explicitly use the pinned Cairo front end.

For each complete lowering, both commands ask the Lean checker for a
fresh receipt bound to the exact Sierra, CASM and certificate bytes. The
driver compares the hashes with its private snapshots and prints the
proof scopes to stderr. Add `--reject-external` together with
`--require-complete` to refuse lowerings that rely on an external
scope. Replay recreates receipts, including for older v1 bundles. It
needs no optimizer executables. The rewrite checks remain separate from
the proof of each Sierra lowering.

To compare several checked algorithms on a workload, use the
[portfolio driver](bench/portfolio/README.md). It builds candidates with
`hc optimize --through`, replays each one, checks outputs against upstream
and selects one static build for the supplied input distribution. A short
loop can favor simpler code even when powering wins on large inputs.

A [guarded integer fold](docs/adr/0023-guarded-integer-folds.md) can replace
the entry to a checked sum, paired quotient and remainder sum or modular
recurrence. A [two-limb sum](docs/adr/0028-wide-fold.md) keeps separate
low and high products so its result can exceed the Cairo field.
The program retains the original lowering for inputs outside
the proved bounds. These rewrites can change range-check consumption,
including on fallback, and can increase bytecode size. Their checker
assumes the typed input ABI and trusts its Sierra and CASM interpretation.

The [sorting rule](docs/adr/0031-sorting.md) recognizes an unsigned
adjacent sweep repeated until it makes no swaps. It copies already
ordered values in one traversal and switches to merge sort at the
first inversion. An empty input keeps the source panic behaviour. The
Lean list proof covers arbitrary inputs and duplicate values. The
recognizer and the executable CASM template remain trusted.

The [private transfer rule](docs/adr/0033-private-transfers.md) checks the
data flow of a mirrored transfer batch, including its final observations.
A runtime funding check selects the constant-time calculation or the
original implementation. Even without metering, the rule preserves the
returned gas refund. The complete base proof lists external dictionary,
arena and squash conditions. `--reject-external` therefore refuses it.

For a wide product with a constant u64 factor the [narrow verifier](docs/adr/0024-narrow-product.md)
can reduce nine range checks to three. It checks both output limbs, including
the high limb that signals overflow. This optimization also starts from
the original unmetered lowering. The checker reconstructs every affected
range-check, stack access, branch and hint operand.

The [final CASM pass](docs/adr/0030-checked-superopt.md) checks loop
simplifications and combines adjacent stack reservations. It may also
run when there is no loop. This stage must preserve builtin usage and
cannot increase bytecode size in a bundle. To omit it, set
`--through product` on both commands.

In unmetered mode, omitting `--require-complete` permits a partial
certificate with unproved statements as assumptions. In both modes,
omitting `--require-rewrite` allows the driver to keep the original code,
including for programs with constant data segments or extended opcodes
that lack structured IR.

### Optimize metered code

The [metered route](docs/adr/0042-metered-compaction.md) keeps the Sierra
program and its charges. It requires complete lowering evidence, then
checks CASM stack scheduling and direct branch layout. This example compiles its
input with the pinned upstream compiler.

```sh
src=build/amm.sierra.json
costs=build/amm-costs.json
hc-oracle compile conformance/corpus/amm_swap/program.cairo -o "$src"
hc-oracle gas-costs "$src" -o "$costs"
hc optimize "$src" --sierra --preserve-gas --costs "$costs" \
  --require-rewrite -o build/amm
hc verify build/amm --against "$src" --sierra \
  --preserve-gas --costs "$costs" --require-rewrite
o2-run run "$src" --casm build/amm/output.ir.json --available-gas 448920
```

The example takes 2,984 VM steps compared with 3,116 upstream. Both runs
consume 384,120 gas and return the same data. Both panic given 448,919
gas. Always supply the trusted source and matching costs separately
when verifying. For constrained Sierra, pass the same `--entry-costs`
file to cost generation, optimization and replay. These are off-chain
outputs. This measurement gives no evidence of lower transaction fees.

Add `--compact-products` to both commands to try the
[alternative product verifier](docs/adr/0043-metered-products.md).
It uses six range checks per verification in place of nine and
requires a second complete lowering receipt for changed products.
Use `--compact-arithmetic` on both commands to combine that verifier with
[short singleton division](docs/adr/0044-metered-division.md). This keeps
all three range checks, with six instructions per eligible division.
The [contract suite](bench/contracts/README.md) compares step counts,
builtin use and VM effects on real class entry points.

## What verification covers

Use `hc-check sierra-casm-complete` with the same arguments as
`hc-check sierra-casm` to refuse partial certificates. This policy also
runs inside `hc verify --require-complete` for every included lowering.
A single unproved Sierra statement makes the program partial. The Rust
driver reports the number of gaps and the first eight zero-based statement
indices with their libfunc IDs. A diagnostic beginning with `#3`
points to the fourth statement in the Sierra JSON. A loop counts
once per static statement regardless of its runtime iteration count.
The [typed refinement decision](docs/adr/0022-typed-refinement.md) explains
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

The pinned regression floor requires **100 complete programs** covering
**26,612 statements**. Of those programs, 37 use explicit external contracts.
For instance, the [BLAKE proof](docs/adr/0034-returned-word-guarantees.md)
checks callers that consume the returned word guarantees. Direct callers
outside the program still need to enforce the documented bounds.

After `make check`, use `make readiness` to inspect that run’s proof receipts,
native source comparisons, gas probes and optimized replays. The report
links each input to the hashes recorded during the run. Inspect an individual
case with `python3 -I tools/check_readiness.py --program loop_sum`.
Use `--require complete` to fail on partial lowerings across those suites,
`--require gas` for the measured gas comparisons, `--require sierra` for
agreement after declaration renumbering, or `--require all` for all three.
The last two compatibility criteria remain open. This report summarizes
local evidence and cannot replace rerunning the checker.

**Read the scope in the checker verdict.** The whole-program Lean theorem
[`check_sound`](checker/HairyCairoChecker/SierraCasm/Kernel.lean) applies to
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

The 2.22.0 and legacy 2.19.6 reference oracles use pinned `cairo-lang` dependencies
in separate Cargo workspaces. The release gate uses only the 2.22.0 oracle: `make setup`
and `make rs` no longer resolve or build the legacy one. `make setup-legacy` and
`make rs-legacy` (pulled in by `make legacy-2.19.6`) build it until 2.19.6 is removed.

## Where to read next

- [SPEC.md](SPEC.md): engineering specification, goals, non-goals, chapter map, glossary.
- [REQUIREMENTS.md](REQUIREMENTS.md): numbered requirements with verification methods and milestones.
- [docs/spec/](docs/spec/): the specification chapters (00 to 15).
- [docs/adr/](docs/adr/): architecture decision records.

## Layout

```
hairy-cairo/
  README.md  SPEC.md  REQUIREMENTS.md  Makefile
  docs/spec/      numbered specification chapters
  docs/adr/       architecture decision records
  spec/           Lean package HairyCairoSpec (semantics; depends on nothing in the repo)
  checker/        Lean package; depends only on spec/; builds the hc-check executable
  libfuncs/<id>/  per-libfunc data: signature, upstream source, cost, lower bound, proof module
  hs/             cabal project (hc-core, hc-sierra, hc-casm, hc-compile, hc-cert, hc-opt, hc-front, hc-cli)
  rs/             cargo workspace (hc-core, hc-sierra, hc-casm, hc-compile, hc-oracle, hc-conform, hc-bench, hc-cli)
  conformance/    corpus (sources + pinned oracle outputs) and forgeries (must be rejected)
  bench/          benchmark programs, versioned cost tables, scoreboard results
  tools/          lint and structure checks (python3 -I, stdlib only)
```

The dependency rules between these trees are in
[docs/spec/11-layout-and-dependency-rules.md](docs/spec/11-layout-and-dependency-rules.md)
and are enforced by `tools/`.

## Build and check a change

This section is for people who change hairy-cairo. To use it, [install](#install) it.

```
make setup   # download missing dependencies, verify corelib and prepare offline builds
make check   # the gate: structure lint, fmt/clippy, Lean build + axiom audit, Haskell and Rust
             # builds and tests, conformance (oracle byte equality, Rust/Haskell differential,
             # certificates accepted, forgeries rejected)
make bench   # oracle scoreboard in bench/results/ (cost estimates are UNCALIBRATED)
```

`make doctor` checks the toolchains. [Install hairy-cairo](docs/install.md#what-you-need)
lists their versions. On macOS the Makefile links Haskell with the Command Line Tools
(see `hs/README.md`).

Setup uses the committed Cabal freeze file and all three Cargo lockfiles needed
by the gate. The first run may need network access. Every check verifies both
the Cairo source archive and the paths and contents of every corelib file.
If verification fails, move the damaged cache entry under
`~/.cache/hairy-cairo/` aside and repeat `make setup`. A custom `HC_CORELIB`
for the gate must point to the same pinned tree's absolute `corelib/src` path.
The O1 and O2 regression tests use the locally built runners by default.
Set `C0_PYTHON` to a Cairo 0 environment for live historical remeasurement.

## Qualify a local preview

Run `make setup` and then `make -j3 ci` in a clean checkout. The second
command runs the full gate and produces a host-specific, unsigned archive
under `build/packages/`. For a packaging-only check use `make package`.
The package keeps the compiler, checker and optimizers together.
The [preview instructions](docs/preview.md) include example commands and the
assumptions behind them. The archive excludes the oracle, corelib and VM.

The packaging test moves the tools outside the repository, clears the tool
search path and uses an empty home directory. It checks metered and unmetered
receipts, replays an optimized bundle, executes four inputs in the pinned VM
and requires a changed executable to fail replay. `preview.json` records the
commit, archive digest and smoke test results. A separate check with a trusted
digest reads every archive member without executing any packaged binary.

```sh
python3 -I tools/package_preview.py verify "$ARCHIVE" --sha256 "$EXPECTED_SHA256"
```

## Status

This compiler is experimental. See the [checkpoint](docs/milestones/BREADTH-status.md)
for current coverage, the [benchmark board](bench/board/BOARD.md) for off-chain
measurements and the [roadmap](docs/spec/13-roadmap.md) for later stages.
