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

**Use it only on projects whose build you would run.** With `--run` or `--measure` it builds the project and runs its tests, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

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
a third too low, because the edit also saves the work around the hash. It can be too high as well: for two calls of a function
that reads and then writes a whole struct in a map, 8 500 gas were estimated and 6 240 measured. Use `--measure` before
you repeat a number.

`--measure` builds the project and runs all its tests once for each suggestion shown, and once for all
together, and a few times more if the common patch has to be made smaller. Use `--test` and `--limit` for a large project. With `--run` or `--measure`, `--test` also says which tests
Foundry runs.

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
* one that removes a variable that a dearer one uses, or the other way round.
* one that breaks stored data. That is your decision. The name of its patch file ends with `BREAKS-STORED-DATA`, and the
  file starts with a warning.

If two suggestions declare a variable with one name, the second gets another name in the common patch. This also holds
for each name in `let (quotient, remainder)`.

The rules look at each place alone, so edits that are right alone can be wrong together. For that reason the common patch is
tried where that is possible:

| You gave | What is done | What the report says |
| --- | --- | --- |
| `--measure` | The copy with the patch is built, and all your tests run. | `measured:` |
| `--run` | The compiler (`scarb check`) reads the copy with the patch. No test runs. | `compared: the compiler accepts` |
| neither | Nothing | `not tried` |

If the patch does not build, or breaks a test, the command looks for the suggestions that cause it, takes them out and names them.
So with `--run` or `--measure`, a common patch in the report has passed. A suggestion that was measured alone and failed is
not in it, and `next` never tells you to apply such a patch. The compiler is the Scarb in `HC_SCARB` or in the search path.

**If the contract is not deployed yet, decide about `pack-struct` first.** The common patch can read one member of a struct alone,
and then the struct cannot be packed any more. `next` says so if there is such a suggestion.

Tests can miss a change of behaviour. So keep the old class, build again, and compare the two with
[`hc same`](same.md):

```sh
hc same old.contract_class.json target/dev/shop_Shop.contract_class.json --ignore-reads
```

It proves that an entry point is the same, or runs both versions with many inputs to find a difference. A patch that
removes a read can end in `not decided`, which says nothing about the behaviour. With `--ignore-reads` the command
can prove [a weaker claim](same.md#a-version-that-reads-less) for `repeated-read`, `read-in-loop` and `repeated-info`,
and names it `same apart from reads`. A patch for `unused-members` or
`unchanged-members` stays `not decided`, because the old code also checks the members that it does not use.

Foundry writes only the classes of the tests. If `target/dev` has no class of your contract, run `scarb build` first.

## The inlining setting

`hc advise` changes your source and never the settings of the compiler. Starknet Foundry 0.62.1 has a command for the
setting `inlining-strategy`. It builds with several values, runs one test that you name, and can write the cheapest value
to `Scarb.toml`:

```sh
snforge optimize-inlining --exact MODULE::TEST --contracts PATH::TO::CONTRACT --gas
```

Use it after the patches, because each edit can change the best value. Take the setting that `hc gas` needs for source
lines out of `Scarb.toml` first. It makes the classes larger, and then every value can fail with `exceeds limit`.

## What it finds

| Kind | Edit | Safe if | No edit if |
| --- | --- | --- | --- |
| `repeated-read` | Use the value that was read or written before | Nothing in between can change it | A write to a variable with the same name, a call of another contract, or code that is not known comes in between. The value cannot be copied. It was written, and its type has its own form in storage. |
| `read-in-loop` | Read before the loop | Nothing in the loop can change it. A call that never gets to the line pays for one read more. If the type can refuse the content of an empty slot, such a call can also panic. The report says when. | As above, for the whole loop. The key can panic, such as `n - 1` or `x / step`. |
| `unused-members` | Read only the members of a stored struct that the function uses | The other members hold values of their types, as the code of the contract writes them. If one does not, only the old code panics. | The function uses the whole struct, for example as an argument, or the type has its own form in storage |
| `unchanged-members` | Write only the members of a stored struct that the function changes, and read only those that it uses | As for `unused-members`. And nothing between the read and the write can change the struct. | As for `repeated-read` and `unused-members`. Or a new value reads the struct again. |
| `repeated-call` | Keep the result of a function that only reads | As for `repeated-read`, for all that the function reads | The function can write, call another contract, emit an event or send a message to L1 |
| `repeated-address` | Keep the storage path of a map entry | The key does not change | A variable in the key gets a new value |
| `repeated-info` | Ask for the caller, the block or the time once | Always, within one call | |
| `paid-not-run` | Let a dear branch withdraw its own gas | The gas limit is high enough. With too little gas the call fails later than before. | The branch withdraws gas already |
| `pack-struct` | Put small members of a stored struct in one slot | **New storage only.** Code with the new layout cannot read old data. | Some line reads or writes one member alone, also through a variable that holds the path, or a member has a type of unknown size |
| `wide-product` | Multiply two small numbers with `wide_mul`, not as `u256` | The declared types have at most 128 bits. The compiler checks that. | A type is not declared nearby |
| `divide-twice` | Get quotient and remainder from one division | The value is an unsigned integer and does not change | The value can change, or a variable with one of its names is declared in between, also by the first division |
| `needless-clone` | Give the value away | No later line uses it. The compiler checks that. | A later line uses it, or the clone is in a loop |

A place that looks like one of these and gets no edit is listed under `Not suggested` with its gas
and the reason. Small storage variables that one function reads together are listed there too. They
can become members of a packed struct, but that changes the storage layout and needs your decision.

Storage variables of the type `u256` are listed for each file. A `u256` takes two slots, and a `u128` takes one. The
gas is half of what the reads and writes of these variables cost in the measured call that pays most for them. Checks
and conversions change the gas a little more. A `u128` cannot hold all values of a `u256`, so this is your decision,
and only for a new contract.

The same list names a storage variable, an entry of a map, or the execution info, that several functions of one
measured call read. You can often read it once and pass it on. `hc advise` does not check whether
the value can change between the functions, so check that yourself. For a map, such as `self.schedules[..]`, the list
has the key of each function as the source spells it. Whether the keys are equal is for you to check, too. The gas is
what one read for all of them would save at most. The dearest place comes first.

### Structs in storage

`self.pools.read(id)` reads all slots of the struct, and `self.pools.write(id, pool)` writes all of them. This code
changes two members:

```cairo
let pool = self.pools.read(id);
if pool.updated == now {
    return 0;
}
let interest = pool.debt * 3;
self.pools.write(id, Pool { debt: pool.debt + interest, updated: now, ..pool });
```

The patch reads each member where the function needs it, so a call that returns early pays for one:

```cairo
let pool_entry = self.pools.entry(id);
let pool_updated = pool_entry.updated.read();
if pool_updated == now {
    return 0;
}
let pool_debt = pool_entry.debt.read();
let interest = pool_debt * 3;
pool_entry.debt.write(pool_debt + interest);
pool_entry.updated.write(now);
```

A read moves down only over a statement that can end the call early, and only if no statement before the new place can
change the struct. A write is replaced only if the struct was not written since the read. If a function in
between can change it, the old write sets all other members back to the values of the read. The place is then listed
under `Not suggested`, because only you know whether that is wanted.

### Branches

If every way through an `if` or a `match` reads the same variable, and a later line reads it again, the edit reads it
once before the `if`. There is no edit if

- only some of the ways read it. Then the other ways would pay for a read that they do not need.
- one way ends early, with `return` or a panic.
- something changes the variable before one of the reads.

The later line is then listed under `Not suggested`, with the lines that already have the value.

### Types with their own form in storage

A type can have its own `StorePacking` or `Store`, for example to put small numbers into one slot. Such code can round
a value or leave out a part. So `hc advise` does not put the value that was written in the place of a read. It does so
only for the types of the core library, and for structs and enums that derive `starknet::Store` and hold only such
types. Two reads after each other still give the same value.

### Calls of other contracts

Another contract can call yours again before it returns. A value that you read before such a call
may be old after it. So every call through a dispatcher, every system call that runs other code,
and every function that can reach one ends what `hc advise` knows about storage. A dispatcher that comes straight from
storage, as in `self.token.read().transfer(to, amount)`, counts too, although the line begins with `self`.

An event or a message to L1 does not change storage. But two of them are not the same as one, so a function that can
reach one is not a function that only reads.

### Limits of the rules

- Functions and storage variables are compared by name. If two functions have one name, the rules
  assume that a call can do what either of them does.
- If a function declares another variable with the name of the contract state, the rules do not know what that name
  stands for, and list no saving for reads through it.
- A function that is neither in the project, nor in a dependency with source, nor in the known part
  of the core library can do anything. The known part has all functions without generic parameters that cannot reach
  storage or another contract, and the usual generic ones. A program finds the first group in the source of the core
  library, by names.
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
`gas-only`, `review-arithmetic` or `breaks-stored-data`. Arithmetic specializations
for bitmaps, packed fields, bounded products and fixed-trip loops need separate
review of their assumptions. They are excluded from the common patch. Use
[`hc explore`](guide/optimize.md#search-a-trusted-cairo-package-with-hc-explore)
to measure them together on a trusted project. The `together` object includes
the `numbers` of its suggestions, `left_out` with a
`reason` for each other one, `saving`, `builds`, `measured` and `patch`. `builds` is `true` if the compiler accepted the patch, and `null` if nobody tried it. With `--patches`, `patch_file` is the path of the file. `together` is `null` if fewer than two suggestions go together.
In `measured`, `l2_gas_saving` and `l1_data_saving` are what the tests showed, and `saving` is the first one without the
price of the estimated `new_slots_saving`. `next` is one step as text, or `null`.

| Code | Meaning |
| --- | --- |
| 0 | The report is complete. It can have suggestions. |
| 1 | A test does not pass. `failed_tests` names it. The report has suggestions from the other tests. |
| 2 | An error, without a report. One is that the source changed after the tests ran: the patches would not fit. Another is that the saved traces came with a copy of the directory: they name the files of the original. Run with `--run`. |
| 3 | Unknown: some calls or tests could not be measured. `--allow-unknown` turns this into 0. |

[Conventions](reference/conventions.md) has the codes, fields and words that all commands share.
