# Contract compatibility and backend speed

The 18 December 2026 snapshot covers [OpenZeppelin](https://github.com/OpenZeppelin/cairo-contracts),
[Vesu](https://github.com/vesuxyz) and [Provable Games](https://github.com/Provable-Games).
Cairo 2.22.0 and the independent Rust backend emitted the same signed CASM
words and the same ordered hints on **741 distinct inputs**. Both refused
the remaining two. On the 256 distinct release inputs every comparison
passed.

The data measures lowering of decoded Sierra under Starknet entry-point
constraints. Scarb produced the Sierra. This leaves native frontend
equivalence, deployment, transaction fees and proving time unmeasured.

## What counted

We looked for Cairo sources or Scarb manifests across 263 public repository
trees from the three organizations. Seven Dojo projects and one nested
Dojo package were excluded. This excludes Death Mountain itself. The
[standalone renderer](https://github.com/Provable-Games/death-mountain-renderer)
has no such dependency and is included. The 32 retained source snapshots
contain 1,650 Cairo files and 109 manifests. Workspace members belong to
their root, giving 36 independent projects. Two additional source trees
contain legacy sources without a Scarb project.

| Scarb builds | Succeeded | Outputs |
|---|---:|---:|
| Selected project versions, unchanged manifests | 30/36 | 290 |
| Dependency or version repairs on three failed projects | 3/3 | 29 |
| 2.22.0, unchanged manifests | 17/36 | 113 |
| 2.22.0, version or allowlist retry | 8/9 | 151 |
| 2.22.0, dependency or manifest retry | 4/5 | 9 |
| 2.22.0 release, all successful class-emitting projects | 26/26 | 273 |

Three successful builds on each version track only produce libraries or
examples without a class. The 2.22.0 retries leave four older projects
with removed APIs or unresolved symbols, alongside two empty wizard
templates and a Nile fixture missing its library root. The first build
of each wizard template on the older profile failed during dependency
extraction. No Cairo source was patched. [Source pins and attempts](sources.json)
include the failures, exact version choices and the edits made on copies.

There are 297 distinct module paths and 865 [class observations](outputs.jsonl).
A module can occur in several workspaces, versions or profiles. We group by
the SHA-256 of the compact, sorted-key JSON pair of Sierra felts and
entry points. We exclude debug data and the ABI from this identity.
We count a workload only once for timing when both its decoded Sierra and
entry cost file are identical. This leaves 738 workloads. The 444 observations
with a case-insensitive literal `mock` in their module path are tracked
separately. Other paths still include tests and examples.

## What matched

| Project group | Outputs | Distinct inputs | Matched | Words | Hint locations |
|---|---:|---:|---:|---:|---:|
| OpenZeppelin | 360 | 334 | 332 | 3,711,274 | 95,130 |
| Provable Games | 356 | 285 | 285 | 4,329,491 | 102,229 |
| Vesu | 149 | 124 | 124 | 2,024,273 | 55,100 |
| **All** | **865** | **743** | **741** | **10,065,038** | **252,459** |

The 741 accepted [inputs](inputs.jsonl) contain 8,263,365 statements and
11,729 distinct entry statements summed across classes. All 741 needed the
entry constraints to reproduce class bytecode. Ordinary Sierra lowering
gave different bytecode on every one.

OpenZeppelin's Falcon512ShakeDirectAccountUpgradeable development
inputs overflowed a reference offset at statements 34,261 and 34,247.
Cairo, Rust and Haskell refused at the same positions. The 2.22 release
build passed with 37,663 words. It was kept separate from those failures.

We also compared the packaged bytecode and hint lists whenever Scarb
provided a compiled class. All 470 classes packaged by Cairo 2.22 agreed
on both. All 267 older packaged classes agreed on words, with 142 different
hint lists across compiler versions. A further 128 outputs supplied only
Sierra. The main comparison always uses a fresh Cairo 2.22 reference
on the same Sierra as Rust, even for older inputs.

The [metered receipts](receipts.jsonl) are a separate, stricter check.
The initial run accepted 559 of 566 inputs. Six more passed after the
inversion verification change. The final case now passes as well. The
56,825-statement Beast Mode contract discards both results of a division
before verifying its outstanding product. The checker now requires evidence
for both drops. All 566 inputs in that first group and all 175
additional inputs passed. The **741 complete receipts** cover 8,263,365
Sierra statement occurrences across the distinct classes, including
2,665,485 across the 256 distinct release classes. The same code may
appear in several classes. Of the 741 receipts, 693 include at least
one `external_*` scope. These receipts refer to
Sierra-to-CASM refinement under the recorded assumptions. They exclude
the ABI, entry selection and class packaging. A receipt records the
digests, verifier verdict and scopes. Independent verification requires
regenerating its linked artifacts and running the checker.

## Compare the builds

`hc diff` lists what differs between two builds of a class. [diff.py](diff.py) runs it on all pairs of builds of one
module in one project, in both directions. No run failed, and both directions gave the same answers.

| Builds | Modules | Entry points | Equal | Equal after renaming | Changed |
|---|---:|---:|---:|---:|---:|
| 2.10.1 to 2.16.1, and 2.22.0 | 72 | 1,630 | 0 | 0 | 1,630 |
| 2.18.0, and 2.22.0 | 125 | 1,605 | 6 | 486 | 1,113 |
| 2.20.0, and 2.22.0 | 64 | 858 | 122 | 536 | 200 |
| 2.21.0, and 2.22.0 | 5 | 50 | 12 | 30 | 8 |
| 2.22.0, dev and release | 266 | 4,143 | 1,142 | 0 | 3,001 |

The source is the same in each pair. Some of the older builds have other versions of their dependencies. "Changed"
means other Sierra and not another behaviour: a newer compiler or another profile writes other code for the same
source. The command names the compiler version as a likely cause for 183 of the 266 pairs with an older compiler, and
the build profile for 178 of the 266 pairs of profiles. In 86 pairs of profiles, both classes have the same program.

`hc diff` proves nothing, so `hc same` tried to prove its answers for the classes that are not the same. It proved the
same behaviour for all 140 entry points that are equal, and for 1,021 of the 1,052 that are equal after renaming. The other
31 are not decided.

The [counts](diff-results.json) are from 24 December 2026:

```sh
export HC_ORACLE="$PWD/build/bin/hc-oracle" HC_CHECK="$PWD/build/bin/hc-check"
python3 -I bench/ecosystem/diff.py build/bin/hc "$work/artifacts" -o bench/ecosystem/diff-results.json --prove
```

`"$work/artifacts"` has a directory for each id of the [class observations](outputs.jsonl) with the file
`input.contract_class.json`.

## Timing evidence

The [preflight](preflight.jsonl) used two warmup pairs and one measured
pair per input. It predates the last three dependency-repaired 2.22
classes and all release builds. The bulk comparison uses decoded inputs
in process. Loading, reference class generation and certificate checking
are outside the timed interval. The first position in each stored pair
is stock Cairo, the second is Rust. Every pair is retained.

| Group | Inputs | Stock ms | Local ms | Less time | Faster inputs |
|---|---:|---:|---:|---:|---:|
| OpenZeppelin | 238 | 6,581.109 | 4,505.468 | 31.54% | 237 |
| Provable Games | 224 | 5,364.026 | 2,855.421 | 46.77% | 224 |
| Vesu | 101 | 2,797.869 | 1,501.992 | 46.32% | 100 |
| **All** | **563** | **14,743.004** | **8,862.881** | **39.88%** | **561** |
| Mock paths | 297 | 3,738.333 | 2,068.700 | 44.66% | 297 |
| Other paths | 266 | 11,004.671 | 6,794.182 | 38.26% | 264 |

Vesu's AvnuMiddleware and OpenZeppelin's Falcon512PoseidonAccount were
slower in this pass. Single pairs are sensitive to host load and
measurement order. They give no confidence interval or guarantee on
an individual invocation.

## Read the saved run

Run `python3 -I bench/ecosystem/report.py` from the repository root.
It validates the recorded inventories, checks receipt bindings and
recalculates the tables without building, downloading or compiling
anything. Passing `--timings FILE --rounds 20` additionally requires
all 738 distinct workloads and 20 positive pairs per workload.

## Rebuild or replay

Use Python 3.11 or newer. The data report and its controls need only the
standard library. Run all commands from the repository root.

```sh
python3 -I bench/ecosystem/test_ecosystem.py
work="$PWD/build/ecosystem"
python3 -I bench/ecosystem/prepare.py fetch --work "$work"
python3 -I bench/ecosystem/prepare.py validate --work "$work"
python3 -I bench/ecosystem/prepare.py build --work "$work" --toolchains "$SCARB_TOOLCHAINS"
```

The fetch step downloads only the pinned source commits. Two OpenZeppelin
projects need complete trees for macros. Other projects use sparse Git
checkouts. The validator checks all materialized files, the Cairo and
Scarb inventory separately, and the absence of Dojo dependencies. A
checkout with extra files fails validation.

Supply the recorded Scarb distributions at
`$SCARB_TOOLCHAINS/<version>/bin/scarb`. Scarb builds can fetch dependencies
and execute compiler plugins and project build scripts. Use a disposable
environment for external code. The tool runs builds sequentially in copies,
with separate caches per Scarb version. It reproduces successful attempts.
Earlier unsuccessful builds stay in the inventory with their reason.

The five supplementary [lockfiles](locks/) keep the dependency resolution
where a project lacked a matching lock. When an Ekubo ABI or oracle
dependency is unavailable at the original URL, two process-local Git
aliases supply the original locked objects from mirrors. The revisions
are checked before use. No global Git configuration changes. The changes
behind the build labels are as follows.

* `stock` uses the selected project toolchain, based on the repository
  version records or a compatible fallback. `current` uses Scarb 2.22.0.
* `pinned` restores the manifest version for the vault kit, exact
  OpenZeppelin 2.0.0 for Golden Token, and two contemporaneous Git
  revisions for Beast Mode's floating dependencies.
* `compatible` selects the audited libfunc list in place of the retired
  experimental list or passes the recorded version override.
* `ported` combines the recorded repairs. Where the old manifest used
  `commit`, it uses the matching lockfile revision as `rev`.

To limit the workload, pass the same `--project` key to each command,
for example `--project Provable-Games__death-mountain-renderer`. The
Scarb build also supports `--build` and `--profile` selectors. Replay
expects all listed outputs for the selected project. Use the 2.22.0
build of hairy-cairo with the parity-only backend option.

```sh
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
python3 -I bench/ecosystem/replay.py check --work "$work"
python3 -I bench/ecosystem/replay.py prove --work "$work" --out "$work/proofs.jsonl"
python3 -I bench/ecosystem/replay.py time --work "$work" --out "$work/pairs.jsonl" --rounds 20
python3 -I bench/ecosystem/report.py --timings "$work/pairs.jsonl"
```

`check` verifies the complete artifact inventory, re-lowers each input
with Cairo, compares all packaged CASM, checks Rust parity and exports
decoded inputs. It also requires both local compilers and Cairo to refuse
the two overflow cases at the recorded statements. `prove` compares the
three producers and verifies the complete receipt and artifact digests.
It stops at the first refusal. `--missing` restricts that step to inputs
without a published receipt. Only `time` runs the timed benchmark. Pass
`--rest SECONDS` for a pause between inputs. Both output modes require
a new file and retain each completed row on interruption.
