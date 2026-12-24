# Compare two versions of a contract with `hc same`

`hc same` tells for each entry point whether two versions of a contract behave in the same way. Use
it after a refactoring of audited code, after a Cairo upgrade, or to test a new compiler pass.

```sh
hc same old/target/dev/app_Vault.contract_class.json new/target/dev/app_Vault.contract_class.json
hc same old/target/dev new/target/dev
```

[`hc diff`](diff.md) is quicker and lists what changed, without an answer about the behaviour.

With two directories it compares all `*.contract_class.json` files that have the same name. The
command sends no transaction and needs no network.

It compares class files, not sources. If a source next to a class file is newer, it stops unless a new build gives
the same class. [Errors with a code](errors.md#a-class-file-that-is-older-than-its-source) says how, and what
`--allow-stale` does.

## The answers

| Answer | Basis | Meaning |
| --- | --- | --- |
| `same` | proved | A checker proved in Lean 4 accepts a proof for this entry point: for all arguments and all states, both versions make the same system calls with the same data in the same order, end in the same way and return the same data |
| `different` | measured | The official Cairo runner showed other behaviour on the input in the report |
| `not decided` | none | There is no proof, and the search found no difference. This says nothing about the behaviour |
| `no counterpart` | compared | Only one version has the entry point |

The exit code is 0 if all entry points are the same, 1 if a difference was shown, 2 on an error, and 3
if something is not decided or has no counterpart.

**Gas is not compared.** One version can run out of gas where the other does not, and it can give the contracts that
it calls another amount. The proof is about the
Sierra programs in the classes, not about the machine code that the network makes of them.
[Chapter 29](spec/29-same-behaviour.md) has the exact claim and what you have to trust.

## A difference

```
  different      measured  external    set_limit
      What differs: whether the call panics. The input:
        value = 0x64
        caller = 0xca11
        storage at 0x2 = 0xca11
      old: returns nothing, changes 1 storage value, 1 event or call
      new: panics with 0x746f6f206d756368 ('too much')
      The search chose the storage. Check that the contract can come into this state.
```

The runs see the same arguments, storage, caller, block and answers of other contracts. The search
chooses all of them and then makes the input as simple as it can. All storage that the report does
not list is 0. If a state cannot occur in your contract, neither can the difference. Contract calls get
an answer from the search too, so other contracts do not have to exist.

These things count as a difference: the returned data, the panic data, the storage after the call, the events,
the messages to L1 and the calls in their order, and the storage at the time of a call, which the called
contract can see.

## Not decided

```
  not decided    -         external    settle
      The proof stopped: different operations: withdraw_gas and a return
      old: src/vault.cairo:41 (statement 1530)
      new: src/vault.cairo:44 (statement 1498)
      measured: no difference on 2000 of 2000 inputs (official runner)
      This is not evidence of equal behaviour: many inputs can end before the new code.
```

The two places are the first ones that the proof could not match. The cause is often there or shortly
before. Common causes are:

- system calls, storage accesses or events in another order. A check that moves over a storage read is
  one of them. The claim fixes the order, so there can be no proof;
- a loop in another form;
- two multiplications in another order.

If you make a refactoring in small steps and compare after each one, the obstacle points at the step.

To see source lines instead of function names, add this to `Scarb.toml` at the root of the workspace and build
both versions again. It changes only debug data. For a release build, write `release` in place of `dev`:

```toml
[profile.dev.cairo]
unstable-add-statements-code-locations-debug-info = true
```

## Options

| Option | Effect |
| --- | --- |
| `--entry NAME` | Compare only this entry point, by name or selector. Can be given more than once |
| `--json`, `--report FILE` | The report as JSON, on standard output or also in a file |
| `--allow-unknown` | Exit code 0 instead of 3. The report still names what is not decided. |
| `--no-search` | Only prove. Nothing is run, so no answer is `different` |
| `--inputs COUNT` | Inputs to try for each entry point without a proof (2000) |
| `--timeout SECONDS` | Time for each entry point, once for the proof and once for the search (30) |
| `--seed NUMBER` | Another seed tries other inputs. The same seed tries the same ones |
| `--jobs COUNT` | Programs that run at the same time |
| `--expect FILE` | The entry points that you mean to change. See [In CI](#in-ci) |
| `--markdown FILE` | Also write a short summary for a pull request to this file |
| `--allow-stale` | Accept a class file that is older than its source, with a warning |

If the time runs out, the entry point is `not decided`. Entry points that check long signatures can
need more than the default.

## In CI

```sh
hc same main/target/release pr/target/release --report same.json --markdown same.md
```

Exit code 1 means a shown difference. Exit code 3 needs a reader. The Markdown file has a table with every entry
point that is not `same`. If the command ends with an error, both files have the error.

**To get the same report from each run**, let the number of inputs end the search and not the time, for example with
`--inputs 300 --timeout 600`. A busy computer tries fewer inputs in the same time. The report says when the time ended
a search.

**A pull request that changes behaviour on purpose** says so in a file, which a reviewer sees in the same pull
request:

```text
# expected-changes.txt
Vault.set_limit                  # the limit may be 200 now
Vault.settle = not decided       # a loop in another form, read by hand
OldVault                         # this contract is gone
```

```sh
hc same main/target/release pr/target/release --expect expected-changes.txt --markdown same.md
```

| Line | It expects |
| --- | --- |
| `Contract.entry_point` | Any answer but `same`. Instead of a name you can write the selector |
| `Contract.entry_point = ANSWER` | Only this answer: `different`, `not decided` or `no counterpart` |
| `Contract` | A class that only one version has. It does not cover entry points of a class in both versions |

The name of the package before the contract, as in `app_Vault`, can be left out if only one contract fits. With
this option the exit codes 0, 1 and 3 are about entry points that the file does not expect. The answers do not
change: an expected difference is still `different`. Prefer `= not decided` for code that you did not mean to
change. Then a difference that a later run finds is not hidden. Lines that fit no answer are listed and do not
fail. The entry point can be the same now, have another answer, or be gone. Remove or correct such a line, or it
hides a later change.

The JSON has the format `hc-same/v1`:

| Field | Content |
| --- | --- |
| `result` | `same`, `different` or `not decided` for all classes together |
| `next` | What to do with the answer, or `null` if all are the same |
| `counts` | Number of entry points for each answer |
| `expected` | Null without `--expect`. Else the `file`, and the `accepted`, `unexpected` and `unused` lines or entry points |
| `classes[].abi` | Whether the two ABIs are equal (compared) |
| `classes[].source_check` | For `old` and `new`, [whether the file still belongs to its source](errors.md#a-class-file-that-is-older-than-its-source) |
| `classes[].entry_points[]` | `kind`, `selector`, `name`, `result` and `basis` |
| `...obstacle` | The `reason`, and for each version `statement`, `function`, `file` and `line` |
| `...search` | How many inputs were tried, how many `agreed`, why others showed nothing, and what the search was `ended_by`: `inputs`, `time` or `difference` |
| `...difference` | `what` differs, the whole `input`, and what the `old` and the `new` version did |

A field can be added within a version. The meaning of a field does not change within a version.
[Conventions](reference/conventions.md) has the codes, fields and words that all commands share, also for an error.

## For compiler engineers

Compile the same source with two compilers or two sets of options and compare the classes. An entry point
that is not decided shows where the new pass does something that the checker does not know. `hc-check
sierra-same OLD NEW I:J` compares functions of two plain Sierra programs, and with the word `explain` at the
end it prints what both programs hold at the obstacle. `hc-oracle class-differ` runs only the search.

## Programs that it needs

`hc same` starts `hc-check`, the checker, and `hc-oracle`, which wraps the official Cairo 2.22.0
libraries. It looks for them next to `hc` and in the search path. Set `HC_CHECK` and `HC_ORACLE` to
use others.
