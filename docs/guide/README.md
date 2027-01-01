# Which command do I need?

Find the question that you have. Each command prints a text report, and says for each part whether it is
proved, measured or only estimated. `hc --help` has the same groups.

## I am new to this

| Question | Start with |
| --- | --- |
| How do I install it? | [Install](install.md) |
| What does it prove about my Cairo file? | `hc certify total.cairo`, in [Certify your first program](first-program.md) |
| What does my program return? | `hc run total.cairo`, in [Run it](first-program.md#run-it). One run proves nothing. |
| Does my program do what I want? | Your own tests, with `scarb test` or `snforge test`. No command of `hc` can know what you want. |
| What does the report mean? | [Read a report](read-a-report.md) |
| What does this message mean? | [Troubleshooting](troubleshooting.md) |

## I write contracts

| Question | Command |
| --- | --- |
| What is proved about my contract? | [`hc certify`](certify-a-contract.md) |
| Which lines use the gas of my tests? | [`hc gas`](../gas.md) |
| Which edits make my contract cheaper? | [`hc advise`](../advise.md). It proposes patches, and you review them. |
| How do I discover workloads, resume a search or compare gas and size? | [`hc campaign`](campaign.md) |
| Which combinations of edits save gas on my workload? | [`hc explore`](optimize.md#search-a-trusted-cairo-package-with-hc-explore) |
| What is the most that an entry point can use, for all inputs? | [`hc bound`](../bound.md) |
| How do I prove in Lean what my contract should do? | [State a property of a contract](properties.md). For people who write proofs. |
| Can the compiled contract get cheaper without an edit? | [`hc optimize --contract`](optimize.md#contracts-and-never-dearer), and `hc verify` to check the result |

## I change or upgrade a contract

| Question | Command |
| --- | --- |
| What changed in the code, the ABI and the size? | [`hc diff OLD NEW`](../diff.md). A quick list, and no proof. |
| All of the next ones, on one page for a pull request | [`hc review OLD NEW`](review-a-pull-request.md) |
| Does it still behave the same? | [`hc same OLD NEW`](../same.md) |
| Does it use more gas, and which edit is the cause? | [`hc gas diff OLD NEW`](../gas.md#compare-two-versions) |
| Did I lose a proof? | [`hc certify --require CLAIM`](ci.md) |

## I review or audit

| Question | Start with |
| --- | --- |
| What do I have to trust? | [Assumptions](../assumptions.md), and the list in each report of [`hc certify`](read-a-report.md) |
| What can each entry point write, call and replace, and who may do it? | [`hc facts`](../facts.md) |
| Does the storage of my new version fit what the deployed one wrote? | [`hc upgrade-check`](../upgrade-check.md) |
| How can a call fail? | [`hc panics`](../facts.md#panics) |
| What does this pull request change, on one page? | [`hc review OLD NEW`](review-a-pull-request.md) |
| Which entry points changed in this upgrade? | [`hc diff`](../diff.md) |
| Is a difference between two versions intended? | [`hc same`](../same.md). It shows an input for a difference. |
| Is the new text of an error the only change? | [`hc same --ignore-panic-data`](../same.md#a-version-with-other-error-texts) |
| Did the new Cairo version change the behaviour? | [`hc same --ignore-out-of-gas`](../same.md#a-version-from-another-compiler) |
| Is the certified code the code on the network? | The compiled class hash in the report of [`hc certify`](certify-a-contract.md#compare-the-compiled-class) |
| Does the checker accept each change of an optimized program? | [`hc verify`](optimize.md), with a source that I choose |

No command says that a contract is safe or does what you want. [What is ready](../reference/command-status.md) lists the
state, the evidence and the open points of every command.

## I write a script, a CI job or an agent

[Use hc from a script or a coding agent](agents.md) says how to act on each answer. Use `--json`, or `--report FILE`
to get the text and the JSON. Exit codes, options, JSON fields and words are the
same in all commands: [Conventions](../reference/conventions.md). [Use hc certify in CI](ci.md) has a workflow.

## I work on a compiler

| Question | Command |
| --- | --- |
| Is my new Sierra operation right, and what does it cost? | [`hc op`](../operation-workbench.md) |
| Is my rewrite rule right, and does it save gas? | [`hc rule`](../optimization-lab.md) |
| Does my compiler pass keep the behaviour? | [`hc same`](../same.md#for-compiler-engineers) |
| How do I run one step of the compiler? | [Compiler commands](../reference/commands.md) |

[All documents](../README.md) are in the index.
