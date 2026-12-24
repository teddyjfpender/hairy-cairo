# Make a contract cheaper with `hc advise`

`hc advise` reads the traces of your Starknet Foundry tests and lists changes to the source that
save gas. Each one has the line, the reason, the expected saving, the assumption under which it is
safe, and a patch.

```sh
hc advise path/to/package --run
hc advise path/to/package --measure
hc advise path/to/package --patches advice
```

It never changes a file of your project. Review each patch before you apply it.

[Prepare the package](gas.md#prepare-a-package) as for `hc gas`.

## What the words mean

| Word | Meaning |
| --- | --- |
| `estimated` | A rule on the source text found the place and decided that the edit is safe. The saving comes from the measured gas of the lines in your tests. |
| `measured` | With `--measure`: a copy with the patch was built, your tests ran, and their gas was compared |

Nothing in this report is proved. A saving holds for the calls that your tests make. A path that no
test runs has no gas, so `hc advise` only counts such places. A saving in a call that fails does not
count either.

For `paid-not-run`, `hc advise` computes again what the compiler charges at each choice of the traced
calls, as if the block withdrew its own gas. It leaves out a saving of less than 2 000 gas for each
choice: such an edit can change what the compiler inlines, and that can cost more than it saves.

The comparison after `measured` is with whole tests. A test that calls functions of your package in
its own code saves gas there too, which the estimate does not have. A fuzz test has no single gas number, so it only
counts as passed or failed. In published projects, estimates
for storage and system calls were near the measurement. Estimates for `repeated-address` were up to
a third too low, because the edit also saves the work around the hash.

`--measure` builds the project and runs all its tests once for each suggestion shown, and once for all
together. Use `--test` and `--limit` for a large project.

## Apply the patches

Each suggestion has a patch for the source as it is now. After one of them, the lines around another can differ, so
they do not apply one after the other. For that reason there is one more patch, with all suggestions that go together:

```sh
hc advise path/to/package --measure --patches advice
git apply advice/together.patch
```

With `--patches`, the text report names the files and does not repeat their content. It has the common patch under
`Together`, with the estimated saving, the measured one, and the suggestions that are not in it:

* one that changes the same text as a dearer one. Both name each other. Ask again after the patch.
* one that breaks stored data. That is your decision. The name of its patch file ends with `BREAKS-STORED-DATA`, and the
  file starts with a warning.

If two suggestions declare a variable with one name, the second gets another name in the common patch.

## What it finds

| Kind | Edit | Safe if | No edit if |
| --- | --- | --- | --- |
| `repeated-read` | Use the value that was read or written before | Nothing in between can change it | A write to a variable with the same name, a call of another contract, or code that is not known comes in between. The value cannot be copied. |
| `read-in-loop` | Read before the loop | Nothing in the loop can change it. A loop that runs zero times pays for one read more. | As above, for the whole loop |
| `repeated-call` | Keep the result of a function that only reads | As for `repeated-read`, for all that the function reads | The function can write or call another contract |
| `repeated-address` | Keep the storage path of a map entry | The key does not change | A variable in the key gets a new value |
| `repeated-info` | Ask for the caller, the block or the time once | Always, within one call | |
| `paid-not-run` | Let a dear branch withdraw its own gas | The gas limit is high enough. With too little gas the call fails later than before. | The branch withdraws gas already |
| `pack-struct` | Put small members of a stored struct in one slot | **New storage only.** Code with the new layout cannot read old data. | Some line reads or writes one member alone, or a member has a type of unknown size |
| `wide-product` | Multiply two small numbers with `wide_mul`, not as `u256` | The declared types have at most 128 bits. The compiler checks that. | A type is not declared nearby |
| `divide-twice` | Get quotient and remainder from one division | The value is an unsigned integer and does not change | The value can change |
| `needless-clone` | Give the value away | No later line uses it. The compiler checks that. | A later line uses it, or the clone is in a loop |

A place that looks like one of these and gets no edit is listed under `Not suggested` with its gas
and the reason. Small storage variables that one function reads together are listed there too. They
can become members of a packed struct, but that changes the storage layout and needs your decision.

The same list names a storage variable, an entry of a map, or the execution info, that several functions of one
measured call read. You can often read it once and pass it on. `hc advise` does not check whether
the value can change between the functions, so check that yourself. For a map, such as `self.schedules[..]`, the list
has the key of each function as the source spells it. Whether the keys are equal is for you to check, too. The gas is
what one read for all of them would save at most. The dearest place comes first.

### Calls of other contracts

Another contract can call yours again before it returns. A value that you read before such a call
may be old after it. So every call through a dispatcher, every system call that runs other code,
and every function that can reach one ends what `hc advise` knows about storage.

### Limits of the rules

- Functions and storage variables are compared by name. If two functions have one name, the rules
  assume that a call can do what either of them does.
- A function that is neither in the project, nor in a dependency with source, nor in the known part
  of the core library can do anything.
- An operator such as `+` that writes storage turns off all suggestions about repeated values.
- Types come from declarations. The rules do not infer them.
- A read that two functions repeat gets no edit, unless one function calls the other twice.

## New storage slots

A transaction pays 402 000 L2 gas and 32 L1 data gas more for each slot that was empty before
(Starknet 0.14.2 to 0.14.5). The gas report of Foundry does not have this in the gas of a call, but
the gas of a test has it. `hc advise` shows it on a line of its own for `pack-struct`, and
`--measure` estimates how many of them the tests no longer fill. It divides what the estimate leaves over by
that price and rounds.

## JSON and exit codes

`--json` prints `hc-advise/v1`, and `--report FILE` writes it to a file. `result` is `complete` or `unknown`. Each suggestion has `kind`, `file`, `line`, `title`, `reason`,
`assumes`, `safety`, `saving`, `patch`, `overlaps` and `measured`. `safety` is `same-value`,
`gas-only` or `breaks-stored-data`. `together` has the common patch: the `numbers` of its suggestions, `left_out` with a
`reason` for each other one, `saving`, `measured` and `patch`. With `--patches`, `patch_file` is the path of the file. `together` is `null` if fewer than two suggestions go together.
In `measured`, `l2_gas_saving` and `l1_data_saving` are what the tests showed, and `saving` is the first one without the
price of the estimated `new_slots_saving`. `next` is one step as text, or `null`.

| Code | Meaning |
| --- | --- |
| 0 | The report is complete. It can have suggestions. |
| 2 | An error, without a report. One is that the source changed after the tests ran: the patches would not fit |
| 3 | Unknown: some calls or tests could not be measured. `--allow-unknown` turns this into 0. |

[Conventions](reference/conventions.md) has the codes, fields and words that all commands share.
