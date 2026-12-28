# Documentation

Find your question, and read one page. You do not need the rest. If you are new and have a contract, follow
[the path for a contract](guide/README.md): six short steps from nothing to a class that is
checked in CI. One step looks for a cheaper class, which often saves little or nothing.

## I want to get started

| I want to | Page |
| --- | --- |
| Get the tools on a Mac without a build | [Download](guide/download.md) |
| Build the tools | [Install](guide/install.md) |
| Check a small program and run it | [Certify your first program](guide/first-program.md) |
| Know which command answers my question | [Which command do I need?](guide/README.md) |

## I want to work on a contract

| I want to | Page |
| --- | --- |
| Know what is proved about the compiled code | [Certify a contract](guide/certify-a-contract.md) |
| Know if there is a cheaper class without a change of the source | [Look for a cheaper class](guide/optimize.md) |
| Look for edits of the source that save gas in my tests | [Get patches from `hc advise`](advise.md) |
| See which source lines use the gas, and why a version is dearer | [Find where gas goes](gas.md) |
| Know the most gas that a call takes, for all inputs | [Limit the gas of an entry point](bound.md) |
| Fail a build when a proof is lost | [Use hc certify in CI](guide/ci.md) |
| Prove in Lean what one call does | [State a property of a contract](guide/properties.md), then [keep it after the optimizer](guide/keep-a-property.md) |
| Use the theorems in a Lean project of my own | [A small project on our theorems](guide/lean-project.md) |

## I want to compare two versions

| I want to | Page |
| --- | --- |
| See everything about a pull request on one page | [Review a pull request](guide/review-a-pull-request.md) |
| Know which entry points behave the same | [Compare two versions](same.md) |
| List changed entry points, the ABI and the size | [See what changed](diff.md) |
| Know if the new storage fits what the deployed version wrote | [Check the storage of an upgrade](upgrade-check.md) |

## I want to understand or trust a result

| I want to | Page |
| --- | --- |
| Look up a word in a report, or a refusal | [Read a report](guide/read-a-report.md) |
| Look up a message or an error code | [Troubleshooting](guide/troubleshooting.md), [Errors with a code](errors.md) |
| Know what the proofs assume | [Assumptions](assumptions.md). No independent expert has reviewed them. |
| Know why a checked result needs no trust in the compiler | [How it works](how-it-works.md), without Lean |
| Know why honest runs are not enough | [Honest runs and accepted runs](honest-runs.md) |
| Know which command is ready, and what is open | [What is ready, command by command](reference/command-status.md) |
| See how much is covered today | [What verification covers](reference/coverage.md) |
| List what each entry point can write, call and replace | [See what each entry point can do](facts.md) |

## I want to look something up

<a id="look-something-up"></a>

| I want to know | Page |
| --- | --- |
| All options, checks, claims and JSON fields of `hc certify` | [Check a program with `hc certify`](certify.md) |
| Exit codes, options, JSON fields and words that all commands share | [Conventions](reference/conventions.md) |
| How a script or an agent should act on each answer | [Use hc from a script or a coding agent](guide/agents.md) |
| Single compiler steps, the choice of the front end, strict builds | [Compiler commands and policies](reference/commands.md) |
| Each rewrite of the optimizer, its check and its limits | [Optimizer reference](reference/optimizer.md) |
| How to look for fewer steps in an off-chain program | [Optimize an off-chain program](guide/optimize-off-chain.md) |
| How to connect one fresh class to named storage fields | [Storage layout](reference/storage-layout.md) |
| What the claim `storage-safe` covers | [Check intermediate types](reference/storage-safe.md) |
| What the package of `make package` says about itself | [Local package](preview.md) |

## I want to work on the compiler or the proofs

| I want to | Page |
| --- | --- |
| Build, test and propose a change | [Contributing](../CONTRIBUTING.md) |
| Test and price a new Sierra operation | [Operation workbench](operation-workbench.md) |
| Try a rewrite rule | [Optimization lab](optimization-lab.md) |
| Find my way in the Lean code, and know what to read to trust a result | [Map of the Lean code](reference/lean-map.md) |
| Build a part of the proofs, or add an operation | [Work on the proofs](reference/proofs.md) |
| Know why something is as it is | [Decisions](adr/README.md) |
| Read the exact definitions | [Specification](../SPEC.md), with a map of the numbered chapters. The table below has the most used ones. |
| See the numbered requirements | [Requirements](../REQUIREMENTS.md) |
| Let agents test the tools as different users | [Persona loops](reference/persona-loops.md) |
| Publish a release | [Release checklist](release-checklist.md), [release notes of v0.2.0](release-notes.md), [changes](../CHANGELOG.md) |

These chapters describe the present state:

| Subject | Chapters |
| --- | --- |
| What is trusted | [Trust base](spec/02-trust-base.md), [machine models](spec/23-machine-models.md), [what stands behind each claim of a command](spec/30-claims-of-commands.md) |
| From Sierra to CASM | [Certificates](spec/04-certificates.md), [the Lean specification](spec/05-lean-spec.md), [automatic typing](spec/automatic-typing.md), [whole programs](spec/21-target-progress.md) |
| From the Cairo source | [Front end](spec/15-front-end.md) and [its invariants](milestones/native-invariants.md), [Cairo semantics](spec/20-cairo-source-semantics.md), [source to Sierra](spec/24-source-to-sierra.md), [what is missing](spec/source-frontier.md) |
| Contracts | [Calls on Starknet](spec/26-starknet-host.md), [never dearer](spec/25-improvement.md), [the same behaviour](spec/29-same-behaviour.md), [metered calls](spec/metered-calls.md), [compare one Payment class in Rust and Lean](spec/payment-comparison.md) |
| Optimizer | [Rules, search and certificate](spec/27-optimizer.md), [results](spec/28-results.md) |

## I want to see measurements

| Report | Content |
| --- | --- |
| [Contract experiments](../bench/contracts/README.md) | Steps, builtins and [recomputed gas](../bench/contracts/REPRICE.md) |
| [Real contracts](../bench/ecosystem/README.md) | Compatibility and speed on public contracts |
| [Benchmark board](../bench/board/BOARD.md) | Steps of optimized programs off-chain |
| [Release status](spec/release-status.md) | What the release gate found open on 23 December 2026 |
| [First causes of `hc gas diff`](research/gas-diff.md) | How often the command names the right cause, on 20 public commits |

## History

These pages are kept because others link to them. **Do not take a number, a command or a plan from them.** Each one says at the top what
it is, and most are about Cairo 2.19.6, which is no longer supported.

| Kind | Pages |
| --- | --- |
| Plans | [Roadmap M0 to M6](spec/13-roadmap.md), [feature completeness](spec/16-feature-completeness.md), [first plan of the optimizer](spec/07-optimiser.md) with its [addendum](spec/07-optimiser.addendum.md) |
| Pilots of the optimizer | Certificates of [O1](spec/04-certificates.o1-addendum.md) and [O2](spec/04-certificates.o2-addendum.md), [design of O2](spec/07-optimiser.o2-addendum.md) |
| Status reports | [M1](milestones/M1-status.md), [O1](milestones/O1-status.md), [O2](milestones/O2-status.md), [compatibility](milestones/BREADTH-status.md), [completeness](milestones/completeness-baseline.md) and [its progress](milestones/completeness-progress-310dc2b/README.md) |
| Lists of open proofs | [Obligation frontier](spec/obligation-frontier.md), [needs of each program](spec/semantic-needs.md), [an unfinished integration](spec/in-progress/README.md) |
| Research | [Prior work](research/prior-art.md), [the gap to Cairo 0](research/cairo0-gap.md), [overhead](research/overhead-census.md) |
