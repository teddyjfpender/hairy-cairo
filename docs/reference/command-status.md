# What is ready, command by command

This page lists every command of `hc`, what its answer rests on, which test guards it, and what is still open. It is for people
who decide whether to rely on a command, and for people who choose what to work on next.

**All commands are experimental.** Nobody outside the project has audited them, and no receipt is
production-ready (`production: false`). A state on this page is about the command and not about your program.

| State | Meaning |
| --- | --- |
| `usable` | The command has a user page, the [common options and exit codes](conventions.md), and a test in `make check` with wrong inputs or forged answers. |
| `partial` | The same, but it often answers `unknown` or `not decided`, or a part that users expect is missing. |
| `internal` | A single step for people who work on the compiler. It has its own output and exit codes, and some have no test of their own. |

[What each command claims](../spec/30-claims-of-commands.md) explains every word of the reports.
`tools/test_docs.py` fails if a command has no row here.

## Know what a program or a change does

| Command | State | What the answer rests on | Test | Open |
| --- | --- | --- | --- | --- |
| [`hc certify`](../certify.md) | `usable` for Sierra to CASM, `partial` for the source | **Proved:** `hc-check` decides, and its theorems are in Lean. **Compared:** names and files of the source, the compiled class of `--casm` | `test_certify.py`, `certify_coverage.py`, `test_source_frontier.py`, `check_class_files.py` | Most programs have no proof from the Cairo source: see [the list of gaps](../spec/source-frontier.md). A class never has one. Our front end refuses some valid Cairo. With `--frontend upstream` the [official one](../certify.md#the-official-front-end) takes its place, and then no claim is about the source. Calls of a contract: only on request, only calls that end, no L1 handlers, many refusals for loops that use storage, and nothing compares the model of a call with the network. |
| [`hc run`](../guide/first-program.md#run-it) | `usable` | **Measured:** one run in the official Cairo VM | `test_run.py` | It takes the programs that `hc certify` can compile, and no contract. One run proves nothing. |
| [`hc diff`](../diff.md) | `usable` | **Compared:** the code, the ABI and the size of two classes, with a limit for CI (`--max-casm`) | `check_diff_command.py` | It proves nothing. It does not compare storage variables, because a class has only their addresses: `hc upgrade-check` does. |
| [`hc upgrade-check`](../upgrade-check.md) | `usable` for sources that Cairo 2.22.0 compiles, `partial` for older ones | **Compared:** the storage that two sources declare, as the official compiler reads them, and their ABIs. **Estimated:** computed addresses, and with `hc facts` the ways to replace the class | `check_upgrade_command.py`, which writes with the old class and reads with the new one | It proves nothing. It needs both sources, and does not show that the old one is deployed. A type with a packing of its own that changed is `unknown`. It does not know the values that older versions left. |
| [`hc same`](../same.md) | `partial` | **Proved:** `same`, for all inputs, with the assumptions in the report, and three weaker answers on request, such as `same apart from running out of gas`. **Compared:** two equal programs. **Measured:** `different`, by an input that shows it. `not decided` is neither. | `check_same.py`, `check_same_values.py`, `check_same_command.py` | Some entry points stay `not decided`, mostly after a change of arithmetic, of a loop, or of the compiler version. In some large functions the compiler joins paths in another order, and the proof loses the link between equal values. A search that finds no difference is no evidence that there is none. Gas is not compared. |
| [`hc review`](../guide/review-a-pull-request.md) | `partial` | One page from `hc same`, `hc diff`, `hc upgrade-check` and `hc gas diff`. Each line keeps the word of its command, such as **Proved** or **Measured**, and nothing adds them up. | `check_review_command.py` | It says no more than its parts. It does not include `hc facts`. One change can have a line in three parts. Nobody has run the example for GitHub Actions on GitHub. |
| [`hc facts`](../facts.md) | `usable` | **Proved** for the Sierra program: which kinds of system calls an entry point never makes. **Estimated:** everything else, such as variables, targets and checks of the caller | `check_facts_command.py`, with many runs in the official runner | It reads one class. A computed address or code of another class gives `unknown`. A condition in the report does not say that the check is enough. |
| [`hc panics`](../facts.md#panics) | `usable` | **Estimated:** the panics on all paths of this class, with their texts and lines | `check_facts_command.py` | A line can be that of other code nearby. Panics of called contracts are not listed. |
| [`hc explain`](../errors.md) | `usable` | It prints the tables of [Errors with a code](../errors.md), [Read a report](../guide/read-a-report.md) and [Troubleshooting](../guide/troubleshooting.md), built into `hc`. It reads no program and checks nothing. | `test_run.py` | It has no `--json`. It knows a message only if a table has a part of it. |

## Use less gas

| Command | State | What the answer rests on | Test | Open |
| --- | --- | --- | --- | --- |
| [`hc gas`](../gas.md), [`hc gas diff`](../gas.md#compare-two-versions) | `usable` | **Measured:** traces of Starknet Foundry. **Compared:** the sums agree with the report of Foundry. | `test_gas.py` | Only what your tests run. Fuzz tests have no trace. Calls that end with a panic, such as those of a `should_panic` test, count for `--max-increase` like the others, unless you give them a limit of their own (`panics=`). |
| [`hc advise`](../advise.md) | `usable` | **Estimated:** each patch and its saving. **Measured:** with `--measure`, your tests with the patches | `test_advise.py`, `gen_core_pure.py --check` | A patch has no proof of its own. Check it with `hc same`, which leaves some kinds `not decided`. It finds only the patterns on its page, so a change by hand can save much more. |
| [`hc bound`](../bound.md) | `usable` | **Proved** for the Sierra program: the gas without repetitions, and the most that one repetition adds. **Estimated:** how often a loop runs, and the size of events and calldata. **Reported:** the prices of Starknet | `test_bound.py`, with proposals that are too low | A limit is for the dearest path, so it can be far above a usual call. A loop without a known end needs a value from you (`--set`), which nothing checks. No theorem joins the limit with the CASM. |
| [`hc optimize`](../guide/optimize.md) | `partial` | **Proved** for `--contract`: each change keeps the meaning of the Sierra and never costs more gas. **Measured** or estimated: the saving | `check_engine.py`, `check_improvement.py`, `check_versions.py`, `check_optimized.py`, `check_metered.py` | Typical calls of contracts save little or nothing. `never dearer` stops where the old program runs out of gas. **No command joins this proof with the one for the compiled code.** Programs that are not contracts get CASM that Starknet cannot deploy. A new class can lose the claim `contract-class`. |
| [`hc verify`](../guide/optimize.md) | `usable` | **Proved:** the checker accepts each change again, from the source that you name. **Compared:** the class that you will declare | `check_engine.py`, `check_optimized.py`, `check_class_files.py` | The same limits as `hc optimize` |

## Work on the compiler

| Command | State | What the answer rests on | Test | Open |
| --- | --- | --- | --- | --- |
| [`hc op`](../operation-workbench.md) | `usable` | **Proved** by Lean, if the goal is closed. **Measured:** runs on cairo-vm. **Compared:** signature and price | `test_operation_workbench.py`, with planted mistakes | An operation is never part of the compiler, and a program that uses it has no certificate. The automatic proof closes code that only adds and compares: 44 of the 64 shipped samples. Prices do not cover builtins other than range checks. |
| [`hc rule`](../optimization-lab.md) | `usable` | **Proved:** `hc-check` accepts each use, or Lean the law. **Measured:** runs before and after, aimed at each branch. **Reported:** the answer of an SMT solver, if you name one | `test_optimization_lab.py`, with forged uses | Whole programs take long: minutes for each large class. A use with arrays does not run. Prices are exact only for a program with its list of entry points. |

## Single steps

[Compiler commands](commands.md) shows how to use them. They print other forms of output, and every error has the exit code 1.

| Command | State | What it does | Test | Open |
| --- | --- | --- | --- | --- |
| `hc os` | `internal` | Inspect, replay or verify one OS archive with the source tools | `test_os_evidence.py` | Local execution evidence only. See [OS replay](../spec/os-replay.md) |
| `hc build` | `internal` | Build a Scarb workspace without network | - | No test of its own. `check_scarb.py` tests the same reader of projects with other commands. Library targets without plugins only, so no Starknet contract |
| `hc compile` | `internal` | Sierra to CASM, with a certificate | `check_strict.py`, `check_gas.py`, the differential test | Without `--require-complete` the certificate can be partial. |
| `hc compile-cairo` | `internal` | Cairo to Sierra, and to CASM | `check_cairo.py`, `check_native.py`, `check_compare.py` | The native front end does not read all of Cairo. |
| `hc compile-closed`, `hc verify-closed` | `internal` | One program without inputs, from its source to a run | `check_closed.py`, `check_publication.py` | Only programs of the forms in [Independent assurance](../spec/18-independent-assurance.md) |
| `hc closed-witness` | `internal` | The memory of such a run, for a checker that does not trust it | - | No test of its own |
| `hc assemble-ir` | `internal` | Structured CASM to bytecode | `check_ir.py` | It checks no optimization. |
| `hc sierra-text` | `internal` | Print Sierra as text | - | Only used by other tests |
| `hc sierra-sections` | `internal` | Sizes of the parts of a Sierra text | the differential test | - |
| `hc decode`, `hc version` | `internal` | One instruction word, and the versions of the programs for a bug report | - | No test of their own |

## Not a command yet

- **A download for Linux or Intel.** There is one only for [macOS on Apple silicon](../guide/download.md).
