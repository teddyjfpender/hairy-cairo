# Documentation

Start with the [README](../README.md) if you are new. [Which command do I need?](guide/README.md) leads each kind of
user to a command.

## Use it

| Page | What you can do after it |
| --- | --- |
| [Install](guide/install.md) | Build the tools, and know the platforms, versions and disk space |
| [Download](guide/download.md) | Use the tools on a Mac without a build |
| [Certify your first program](guide/first-program.md) | Check a program, run it, and read a refusal |
| [Certify a contract](guide/certify-a-contract.md) | Build a contract class with Scarb and check it |
| [Read a report](guide/read-a-report.md) | Understand every claim, strength, state and refusal |
| [Optimize for gas](guide/optimize.md) | Get fewer steps off-chain or a cheaper contract, and know what "never dearer" means |
| [State a property of a contract](guide/properties.md) | Prove in Lean what one call does, and get it for the compiled code |
| [Use the theorems in your own Lean project](guide/lean-project.md) | Build a small project on our theorems, at a fixed commit |
| [Find where gas goes](gas.md) | See the gas of your tests by source line, and why a version is dearer |
| [Make a contract cheaper](advise.md) | Get patches that save gas in your tests |
| [Limit the gas of an entry point](bound.md) | Know the most gas that a call takes, for all inputs |
| [See what each entry point can do](facts.md) | List writes, calls, class replacements, checks of the caller and panics |
| [Check the storage of an upgrade](upgrade-check.md) | Compare the declared storage of the deployed and the new version |
| [See what changed between two versions](diff.md) | List changed entry points, ABI changes and the size before an upgrade |
| [Compare two versions of a contract](same.md) | Know which entry points behave the same after a change |
| [Review a pull request with one page](guide/review-a-pull-request.md) | Get the behaviour, the interface, the storage and the gas of a new version together |
| [Use hc certify in CI](guide/ci.md) | Fail a build when a proof is lost |
| [Use hc from a script or a coding agent](guide/agents.md) | Act on each answer, and repeat no more than it says |
| [Troubleshooting](guide/troubleshooting.md) | Find out what a message means |
| [Errors with a code](errors.md) | Look up a code such as `stale-class`, and read errors in a program |

## Understand it

| Page | Content |
| --- | --- |
| [How it works](how-it-works.md) | The pipeline and what is trusted, without Lean |
| [Assumptions](assumptions.md) | Each fact that the proofs use and do not prove. No independent review yet. |
| [Honest runs and accepted runs](honest-runs.md) | Why a proof must cover more than the runs of a virtual machine |

## Look something up

| Page | Content |
| --- | --- |
| [Check a program with `hc certify`](certify.md) | All options, checks, claims and JSON fields |
| [What is ready, command by command](reference/command-status.md) | State, evidence, test and open points of every command |
| [Conventions](reference/conventions.md) | Exit codes, options, JSON fields and words that all commands share |
| [Compiler commands and policies](reference/commands.md) | The single steps, the choice of the front end, strict builds |
| [Storage layout](reference/storage-layout.md) | Connect one fresh class to named fields and observed cells |
| [Optimizer reference](reference/optimizer.md) | Each rewrite, its check and its limits |
| [Operation workbench](operation-workbench.md) | Test and price a new Sierra operation with `hc op` |
| [Optimization lab](optimization-lab.md) | Try a rewrite rule for Sierra with `hc rule` |
| [What verification covers](reference/coverage.md) | How the project measures its proofs, and the status reports |
| [Map of the Lean code](reference/lean-map.md) | What each folder is for, its main theorems, and what to read to trust a result |
| [Work on the proofs](reference/proofs.md) | Build a part, add an operation, and the checks before a pull request |
| [Persona loops](reference/persona-loops.md) | How agents use the tools as different users, compare them with others and improve them |
| [Local package](preview.md) | The text that ships in the package of `make package` |

## Work on it

| Page | Content |
| --- | --- |
| [Contributing](../CONTRIBUTING.md) | Build, test and propose a change |
| [Changes](../CHANGELOG.md) | What changed for users |
| [Specification](../SPEC.md) | Goals, limits and the [chapters](spec/00-overview.md) |
| [Requirements](../REQUIREMENTS.md) | Numbered requirements and how each is checked |
| [Decisions](adr/README.md) | Why things are as they are |
| [Release status](spec/release-status.md) | What the release gate still finds open |
| [Release checklist](release-checklist.md) | What to do and to decide before a download is published |
| [Release notes](release-notes.md) | Draft text for the first release |

## Reports and history

These are long, and some describe older versions. Each one names its date or commit.

| Report | Content |
| --- | --- |
| [Compatibility report](milestones/BREADTH-status.md) | An older report, for a version of Cairo that is no longer supported |
| [Milestones](milestones/M1-status.md) | Status at [M1](milestones/M1-status.md), [O1](milestones/O1-status.md) and [O2](milestones/O2-status.md) |
| [Real contracts](../bench/ecosystem/README.md) | Compatibility and speed on public contracts |
| [Contract experiments](../bench/contracts/README.md) | Steps, builtins and [recomputed gas](../bench/contracts/REPRICE.md) |
| [Benchmark board](../bench/board/BOARD.md) | Steps of optimized programs off-chain |
| [Research notes](research/prior-art.md) | [Prior work](research/prior-art.md), [the gap to Cairo 0](research/cairo0-gap.md) and [overhead](research/overhead-census.md) |
