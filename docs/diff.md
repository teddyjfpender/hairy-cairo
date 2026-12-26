# See what changed between two versions with `hc diff`

`hc diff` lists what changed between two versions of a contract: the code that each entry point reaches, the
ABI and the size. It takes seconds. Use it first in a review of an upgrade, and then ask [`hc same`](same.md) about
the behaviour of the entry points that changed.

```sh
hc diff old/target/dev/app_Till.contract_class.json new/target/dev/app_Till.contract_class.json
hc diff old/target/dev new/target/dev
```

With two directories it compares all `*.contract_class.json` files that have the same name. The command sends no
transaction and needs no network.

**Use it only on projects whose build you would run.** If a class file is older than its source, it builds the project again, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

**This is a comparison and not a proof.** It says that code is equal or that it is not. It does not say what a change
does, or that it is right.

```
till_Till
  6 entry points: 3 equal, 3 changed
    changed: fee
        till/src/lib.cairo:54: store_temp<u128> is now dup<u128>
    changed: pay
        till/src/lib.cairo:44: store_temp<GasBuiltin> is now dup<u32>
    changed: repeat
        till/src/lib.cairo:68: the constant 3 is now 5
  ABI, for users of the old one: 2 breaking
    breaking: function fee results changed
        old: (u128)
        new: (u256)
        callers: result: 2 values are written, and the reader expects 1
    breaking: event Paid data changed
        old: ()
        new: (payer: ContractAddress)
        readers of events: 1 value is written, and the reader expects 0
  Size in felts: Sierra 821 (+31), CASM of Cairo 2.22.0 1,864 (+123), which is 2.3% of
  what Starknet 0.14.5 takes (81,920)
```

## Entry points

| Answer | Meaning |
| --- | --- |
| `equal` | Both versions reach the same Sierra. Only numbers of variables, types and functions can differ. |
| `renamed` | Equal after a renaming of your types, or of operations by a newer compiler. `enum_match` of Cairo 2.21 is `enum_match_v2` in Cairo 2.22, for example. |
| `changed` | Something differs. The report has the first difference in each function that the entry point reaches. |
| `added`, `removed` | Only one version has the entry point |

- `changed` says nothing about the behaviour. A new name for a variable changes nothing, but another order of two
  independent lines already gives other Sierra.
- `equal` is about Sierra. The gas can still differ for `renamed`, because the compiler translates the new
  operations in another way.
- After a difference, the command does not compare the rest of that function, or functions that only this rest calls.
  Look at the whole function in the source and not only at the line in the report.
- One shared function can change many entry points. They share one row if they changed for the same reasons.

The report can name source lines only if the class has them. Add this to `Scarb.toml` before the build. It changes
debug data only:

```toml
[profile.dev.cairo]
unstable-add-statements-code-locations-debug-info = true
```

## ABI

Each change has an effect on programs that still use the old ABI. It follows from how `Serde` in the core library
writes the types:

| Effect | Meaning | Example |
| --- | --- | --- |
| `breaking` | A caller or a reader of events can fail, or read a wrong value | A result is `u256` and was `u128` |
| `unknown` | The ABI does not say how a type is written | A struct that the ABI does not define |
| `renamed` | The values are the same, and a name is another one | An argument is `to` and was `recipient` |
| `compatible` | Old programs still work | An argument is `u128` and was `u64`, or a new function |

- For arguments, an old caller writes and the new class reads. For results and events, the new class writes and an old
  program reads. So one change of a type can be compatible as an argument and breaking as a result.
- The report lists structs and enums with other parts, and the functions and events that use them. If the debug data names
  such a type in storage, the report says so: values that the old class wrote may not fit the new type.
- A type with a `Serde` of its own can write other values than the ABI says. The command cannot see that.
- The command does not compare the storage variables of the contract. They are not in the ABI.

## Which classes

The report has the class hash of both versions, by which Starknet knows a class, and the JSON also has the SHA-256 of each file.
Compare the hash with the one that you declare. The class hash covers the ABI, so it is another one after a change of a name there.

## If most entry points changed

The two files are often not from the same kind of build. The report then has likely causes. They are estimated:

| Cause | The report compares |
| --- | --- |
| `compiler version` | The version that each class names |
| `build profile` | The number of functions, and the directories `dev` and `release` |
| `gas setting` | Whether the code counts gas |
| `shared code` | A difference that all entry points reach |
| `one package` | The package of all changed functions |

Build both versions with one compiler and one profile to see only the changes of your source.

## Size

`Sierra` is the length of the program in the class. `CASM` is the length of the machine code from the official compiler
2.22.0, which `hc-oracle` contains. A network can use another version. The limit is that of the Starknet version in the
report. If the official compiler refuses a class, the report gives its reason. From 95% of the limit on there is a line `WARNING:`
with what is left, because a class above the limit cannot be declared.

In CI you can stop before that:

```sh
hc diff deployed/target/release target/release --max-casm 98%
```

With this option the exit code is about the size and not about the changes: 0 if no class of the new version is larger, 1 if one is, and 3
if a size is unknown. It also counts a class that only the new version has, and with `--entry` still all classes. `--max-casm 80000` is a number of felts.

## Options

| Option | Meaning |
| --- | --- |
| `--entry NAME` | Only this entry point, by name or selector. You can repeat it. A name that no compared class has is an error. |
| `--limit COUNT` | Rows to print for each list, 20 if you say nothing. The JSON always has all of them. |
| `--max-casm LIMIT` | The largest CASM that you accept: `98%` of the limit, or felts. The exit code is then [about the size](#size) |
| `--markdown FILE` | Also write a short summary for a pull request |
| `--json`, `--report FILE`, `--allow-unknown`, `--allow-stale` | As in [all commands](reference/conventions.md#options) |

Without `--max-casm` the exit code is 0 if nothing changed or only names did, 1 if something changed, 2 on an error, and 3 if there is no other
change and an ABI cannot be read.

## JSON

The format is `hc-diff/v1`. It has the [common fields](reference/conventions.md#json) and:

| Field | Meaning |
| --- | --- |
| `counts` | The number of entry points for each answer |
| `classes[].entry_points[]` | `kind`, `name`, `selector` and `result`, then `differences`, `definitions` or `renamed` |
| `classes[].entry_points[].differences[]` | `what`, the `calls` that lead there, and for both versions `text`, `function`, `statement`, `file` and `line` |
| `classes[].entry_points[].definitions` | Types with the same name and other parts |
| `classes[].abi` | `result`, `effect` (the worst one), `changes`, `types` and `interfaces` |
| `classes[].functions` | Changed, added and removed functions by name, or `null` if a class has no names |
| `classes[].identity` | `class_hash` and `file_sha256` of each version |
| `classes[].size` | `sierra_felts`, `statements`, `functions` and `casm_felts` for both versions, and `casm_limit` |
| `max_casm` | Null without `--max-casm`. Else the accepted `felts`, the classes that are `over` it, and those whose size is `unknown` |
| `classes[].causes` | The likely causes, with `evidence` and `next` |
| `classes[].next` | The `hc same` command for the changed entry points |

Rows have a fixed order, so the same two files always give the same report.

## How it was tested

`tools/check_diff_command.py` changes a contract in known ways: edits of its source, single statements and numbers in
the program at random, and parts of the ABI. The command must find each change in the entry points that reach it and
in no others.
[The ecosystem set](../bench/ecosystem/README.md#compare-the-builds) has the answers for real contracts that were built with
several compiler versions and profiles, and what [`hc same`](same.md) could prove about them.
