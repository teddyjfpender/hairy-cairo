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
inversion verification change. The remaining original case was a division
whose caller discarded both ordinary results. These receipts refer to
Sierra-to-CASM refinement under the recorded assumptions. They exclude
the ABI, entry selection and class packaging. A receipt records the
digests, verifier verdict and scopes. Independent verification requires
regenerating its linked artifacts and running the checker.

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
