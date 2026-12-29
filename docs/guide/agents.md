# Use hc from a script or a coding agent

This page is for a program that writes or improves Cairo, and for the person who has to trust the result. It says which
command answers which question, where the next step is, and what each answer allows you to say.

## One form for all answers

Add `--json`. A report and an error then both come on the standard output. Read these fields first:

| Field | Meaning |
| --- | --- |
| `format` | Which report it is. `hc-error/v1` is an [error](../errors.md) without a report. |
| `result` | The answer in one word |
| `exit_code` | [The exit code](../reference/conventions.md#exit-codes): 0 yes or complete, 1 no, 2 error, 3 unknown |
| `next` | What to do now, or `null` if nothing is left to do |
| `code` | For an error, a word that does not change. `hc explain CODE` prints its row of [the table](../errors.md). |

The JSON has every detail, and with many source lines or calls it is long. If you have little room, let the command write it to a
file and read the text. It has the next step after `next:`, if there is one, and the code of an error after `code:`:

<!-- not run: it names a file of yours -->
```sh
hc gas path/to/package --lines 0 --report gas.json
```

`hc gas diff OLD NEW --lines 0` prints one line for each entry point: how many calls changed, with the smallest and the largest change.

`hc gas`, `hc gas diff`, `hc advise`, `hc bound`, `hc same`, `hc diff`, `hc upgrade-check`, `hc review`, `hc facts` and `hc panics` have
`--report`.

Do not take silence or exit code 0 of another tool for an answer. If the field `format` is missing, there is no answer.

## After each edit

| Question | Command |
| --- | --- |
| Is the compiled code right for its Sierra? | [`hc certify`](../certify.md) |
| Which entry points did the edit reach, and does it break callers? | [`hc diff`](../diff.md) |
| What can an entry point write, call or replace, and is there a check of the caller? | [`hc facts`](../facts.md) |
| Does the storage of a new version fit the deployed one? | [`hc upgrade-check`](../upgrade-check.md) |
| All of this for two versions at once | [`hc review`](review-a-pull-request.md) |
| Did the behaviour change? | [`hc same`](../same.md) with the class from before the edit |
| Where does the gas go, and why is a version dearer? | [`hc gas`](../gas.md), `hc gas diff` |
| What can be cheaper? | [`hc advise`](../advise.md), then apply `together.patch` |
| What can a call cost at most? | [`hc bound`](../bound.md) |

If the source does not compile, correct what `scarb build` says first. No command here finds a typo better.

Keep the class from before the edit outside of `target`, and build before you ask:

<!-- not run: it names a file of yours -->
```sh
cp target/dev/app_Vault.contract_class.json before.contract_class.json
# edit the source
scarb build
hc same before.contract_class.json target/dev/app_Vault.contract_class.json --json
```

If you forget to build, the commands that read a class stop with
[`stale-class`](../errors.md#a-class-file-that-is-older-than-its-source). `snforge test` does not renew that file.

## What you may say

Repeat the label of the report, and its conditions:

| Label | You may say | You may not say |
| --- | --- | --- |
| proved | "proved for all inputs, under the assumptions in the report" | "the contract is correct" or "safe". The claim is only the one that the report names. |
| measured | "in these tests" or "on this input" | anything about other inputs |
| compared | "equal" or "different", for these files or programs | how a program behaves |
| estimated | "calculated" or "expected" | "proved" |
| reported | "the input says" or "the protocol says" | that it was checked |
| not decided, unknown | "there is no answer" | "nothing changed" or "no problem found" |

These sentences are easy to get wrong:

* `hc same` does not compare gas, and its proof ends at Sierra.
* `changed` in `hc diff` does not say that the behaviour changed, and `equal` there compares Sierra and not gas.
* `only if caller == …` in `hc facts` says that a check is there, and not that it is enough. A line without it has no check that the
  command knows. Only `never … (proved)` is proved.
* `no difference` on many inputs is not a proof. A wrong branch that no input reached looks the same.
* An entry in `conditions_one_way` of `hc same` with `in_other_version: false` is a new condition that no input fulfilled. A line
  `= not decided` in a file for `--expect` accepts the entry point with it, so check that this list is empty, or read each line.
* A limit with `conditional: true` holds only below the values of `--set`.
* `hc same` needs an old version that is right. For a new contract, write its properties as fuzz tests in Starknet Foundry first.
* A certificate says that the compiled code does what its Sierra does. It does not find a fault in your logic. Write tests for that.
* A patch of `hc advise` with `breaks-stored-data` is not for a deployed contract.
* A removed storage read is a visible change for `hc same`, so a patch of `hc advise` that removes one is `not decided`. `next` then
  has the command with `--ignore-reads`. Its answer `same apart from reads` is proved too, but it assumes that a storage
  read succeeds and changes nothing. Repeat this assumption with the answer.
* `same apart from panic data` leaves out what a panic says. Name the entry points that have this answer, and look at the new texts yourself.
* `same apart from running out of gas` is about calls with enough gas. Say so when you report it, because one version can fail with less gas than the other.
* `different` with `state: chosen` is a fact about a state that the search chose. With `state: made by calls` the contract came
  into the state by the calls in the report.

## What a reader needs to check it

Give the reader the reports as files, the commit of the source, the class files, and the output of `hc version`. The
reader builds the class from the commit and runs the same commands. The checker, and not the program that wrote the
code, then gives the answer.

The reports of `hc certify`, `hc same`, `hc diff`, `hc facts`, `hc bound`, `hc gas` and `hc advise` name the class hash. It has to be the same in all
reports about one version, and it is the hash that the network shows. If the hash of `hc gas` is another one, the tests ran
another class than the one that you want to declare, and the measured gas is not the gas of that class.
