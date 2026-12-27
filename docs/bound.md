# Limit the gas of an entry point with `hc bound`

A test shows what one call costs. `hc bound` gives an upper limit for all inputs, and the path
that reaches it. It reads only the compiled contract class. It needs no test and sends nothing.

**Use it only on projects whose build you would run.** If a class file is older than its source, it builds the project again, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

```sh
hc bound target/dev/shop_Shop.contract_class.json --entry checkout
hc bound target/dev/shop_Shop.contract_class.json --entry checkout --max 2000000
```

Without `--entry` the report has every entry point. To see source lines and not only function
names, use the setting for `Scarb.toml` from [Prepare a package](gas.md#prepare-a-package). A class of the `release`
profile has no names of functions. This setting adds them. Both change only debug data, and the class hash stays the same:

<!-- not run: a part of Scarb.toml -->
```toml
[profile.release.cairo]
unstable-add-statements-code-locations-debug-info = true
sierra-replace-ids = true
```

## Prices

Starknet versions have different prices for system calls and storage. `hc bound` uses the newest version that it
knows. Starknet Foundry uses the version that it was built with, so a measured call can cost more than a limit with
other prices. If the package has a saved test run, the report has a warning and names the version to use:

```sh
hc bound target/dev/shop_Shop.contract_class.json --entry checkout --prices 0.14.3
```

The report names its version in the first line. For a limit on a network, use the version that this network runs.

## Read the report

```
fixed_choice  (external)
  at most 98 910 gas for all inputs, if the call returns (estimated)
           10 000  reported  entry charge
           12 110  proved    the program without repetitions of loops
           76 800  estimated repetitions of loops, events and payloads
           25 600  of that: event-data@src/lib.cairo:50, 5 felts of 5 120 gas
           51 200  of that: event-keys@src/lib.cairo:50, 5 felts of 10 240 gas
```

A limit is as strong as its weakest part, so the limit of an entry point with loops, events or calls of other contracts
is `estimated`. For other entry points the first line ends with `(proved, if the prices are right)`: the theorem covers
the program, and the entry charge and the prices of system calls are constants of the Starknet version.

If the limit depends on something that the program does not decide, there is no limit yet:

```
open_count  (external)
  no limit yet: 76 150 gas and the parameters below that have no value
                ?  unknown   loop@src/lib.cairo:276: 68 900 gas for each of the repetitions ...
```

Give the parameter a value that you know to be right, for example because the contract checks it:

```sh
hc bound CLASS --entry open_count --set loop@src/lib.cairo:276=40
```

The limit then holds only for calls that stay within this value. `hc bound` does not check it, so the report no
longer says `for all inputs`:

```
open_count  (external)
  at most 2 832 150 gas (estimated), but only for calls that stay within the values set below. Nothing checked them
```

A name with a line changes when lines move. The report gives a second name for a parameter that does not, such as
`loop@limits::Limits::LimitsImpl::open_count.loop1`: the first loop in the text of `open_count`. An edit inside the loop does
not change it, but a new loop before it does. Use that one in scripts. A class without names of functions has no
such names, and the report then says which setting adds them. A loop of a library, such as `loop@core:src/array.cairo:347`, comes
with the lines that call it. A name that does not exist is an error, which lists
the names that do.

| Parameter | Meaning of its value, for the whole call |
| --- | --- |
| `loop@PLACE` | Repetitions of the loop, or calls of a recursive function by itself. A loop over n elements repeats n times. |
| `call@PLACE` | Gas that the contracts called here use. The call's own price is in the limit. |
| `event-keys@PLACE`, `event-data@PLACE` | Felts in the keys or the data of all events from here |
| `keccak@PLACE` | Rounds of Keccak, each with 17 words of 64 bits |
| `felts@PLACE` | Felts in the messages to L1, or in the constructor calldata, from here |

The limit also has one run of the loop that does not repeat, at most the gas that the report names below the
parameter:

```
                ?  unknown   loop@src/rewards.cairo:149: 2 032 820 gas for each of the repetitions ...
                            besides these, the part above has one run without a repetition, 2 003 740 gas at most. ...
```

The limit allows for one more run of the body that ends with a panic, for example when `i += 1` overflows. So the
limit of a loop that repeats n times is about n + 1 bodies, and a call that returns a value often costs one body less.
`hc bound` does not give a separate limit for calls without a panic.

Two loops on one line, and one function for several types, share a parameter. Its value is then the
sum, and its price the higher one.

## Compare two classes

`--compare OLD` gives one line for each entry point: the limit in the other class, the limit in this one, and the
change. Use it after `hc optimize`, or for two versions of a contract:

```sh
hc bound cheaper.contract_class.json --compare target/dev/shop_Shop.contract_class.json --allow-unknown
```

```
            old           new       change  entry point
      2 301 300     2 286 410      -14 890  swap, and 2 parameters
      1 508 120       926 630     -581 490    each of the repetitions of loop@pool::Pool::PoolImpl::swap.loop1
         55 990        55 590         -400  total_shares
```

A loop has a row below its entry point: the gas of one repetition in both classes.
An entry point that only one of the classes has gets `-` on the other side, and `only in the old class` or `only in the
new class`. With `--entry` the list has only the entry points that you name, and this class must have them.

These are limits without the parameters, and not the gas of a call. A call that does not take the dearest path can
change by another amount. [`hc gas diff`](gas.md) measures calls.

## What is proved and what is estimated

| Part | Basis |
| --- | --- |
| Gas that the program takes from its counter on any path, without repetitions of loops: steps, builtins, and the price of each system call | **Proved** in Lean, for the Sierra program |
| Gas that one repetition of a loop adds at most | **Proved** in Lean, for the Sierra program |
| How often a loop with a known end repeats | **Estimated** |
| The number of felts in an event, a message or calldata, and rounds of Keccak | **Estimated** |
| `estimated_limit` in the JSON, and the path in the report | **Estimated** |
| The entry charge, and the prices of system calls and builtins | **Reported**: constants of the Starknet version in the report |

The theorem is `HairyCairoChecker.Gas.Limit.Capped.sound`. `hc bound` proposes the numbers, and
`hc-check gas-limit` checks them for each class. It uses the composed gas ledger of this repository.
It says: for every run of the Sierra program that returns, the counter falls by at most the limit of
the function, the price of each repetition that the run made, and the extra gas of its system calls.

The report lists what the theorem assumes:

* The run uses the listed builtin prices.
* The counter stays below 2^64.
* `STARKNET-SYSCALL-GAS-HOST`: a system call never gives back more gas than it was given.
* `SEGMENT-ARENA-VALIDATED`, for programs with dictionaries. See the
  [trust base](spec/02-trust-base.md).

The theorem is not joined to a theorem about the CASM of the class, or to the Cairo source.

If the composed ledger refuses a class, the report says `nothing is proved` with the reason, and
marks each number as estimated. If the reason names a statement, the next line has its function, its place in the
source and the entry points that can call it. The check is about the whole class, so one such function takes the
proof from all entry points. One known cause is a loop that carries a dictionary. It also happens
with `--no-check`, or without `hc-check`. `HC_CHECK` and `HC_ORACLE` can name the programs.

`estimated_limit` is lower than `limit` when the program cannot take the dearest path, for example
because a condition has a known result. No proof covers this difference.

## What is not in the limit

* The transaction around the call: validation, the fee transfer, calldata, signature and data gas.
* The gas for a storage slot that was empty before. The transaction pays it, not the call. The
  report estimates how many slots the code of this contract writes at most, and gives the price of each. It does not
  count what called contracts write.
* A call that runs out of gas. The limit is for a call that returns, with a value or a panic.

The entry point pays for a panic too, so a call that ends with a panic is below the limit.

## Test of the limits

`tools/test_bound.py` is part of `make check`. It compares the limits with calls that Starknet
Foundry measured, and with random calls on the Cairo runner. The runner says how often each loop
repeated, so limits with parameters are tested too. A run above a limit fails the gate.

Measured on 2026-12-24 with class files of public contracts, for Cairo 2.22.0. The first column has
classes as the Cairo compiler wrote them. The second has variants of about 30 contracts, from
experiments that change Sierra, so many of them are alike.

| Result | 27 classes | 242 variants |
| --- | --- | --- |
| Classes for which `hc-check` accepted the proved part | 27 | 242 |
| Entry points | 490 | 7,709 |
| Entry points with a limit and no parameter | 280 | 4,322 |
| Entry points that need a value only for called contracts | 99 | 747 |
| Random calls | 11,220 | 99,660 |
| Random calls that did not panic | 4,288 | 43,257 |
| Random calls above a limit | 0 | 0 |

How loose the limits are: take for each entry point the random call that came nearest to
`estimated_limit`. In the median class of the first column, half of the entry points came to 97% of
it or more, and in the worst class to 35%. For the variants this is 95% and 9%. Random input often
misses the dearest path, so the limits can be nearer than that. `limit` and `estimated_limit` differ
by less than 0.1% in 19 of 20 entry points without a parameter. Where a loop costs less at its end
than in the middle, `limit` can be twice as high.

These runs had no other contract to call, and used the prices of the runner, which charges nothing
for the felts of an event. They do not prove a limit.

## Use it in CI

| Exit code | Meaning |
| --- | --- |
| 0 | Every entry point has a limit, and none is above `--max`. |
| 1 | A limit is above `--max`, or already the part without parameters is. |
| 2 | An error: a file is damaged, an option is wrong, or `hc-check` gave an unexpected answer. |
| 3 | Unknown: a parameter has no value, or the class has an operation that this version does not know. |

| Option | Effect |
| --- | --- |
| `--entry NAME` | Name or selector. Can be repeated. |
| `--set NAME=VALUE` | Give a parameter a value. Can be repeated. |
| `--max GAS` | The highest limit to accept |
| `--compare FILE` | [Compare](#compare-two-classes) with the limits of another class. Not with `--set`. |
| `--prices VERSION` | Starknet 0.14.0 to 0.14.5, or a file with one price table. The newest is the default. |
| `--runs COUNT` | Follow a loop with a known end for at most this many repetitions. A longer loop is a parameter. |
| `--no-check` | Do not run `hc-check`. Nothing is then proved. |
| `--allow-stale` | Accept a class file that is [older than its source](errors.md#a-class-file-that-is-older-than-its-source), with a warning. |
| `--allow-unknown` | Exit code 0 instead of 3. The report still names the parameters. |
| `--lines COUNT` | Lines of text for each path |
| `--json`, `--report FILE` | All data as JSON, on standard output or also in a file |

`--max` does not look at `proof`. A gate that needs the proved part must also require
`proof.status` to be `proved`.

## JSON

The format is `hc-bound/v1`. New fields can be added. A field that is removed or changes its meaning
gives a new version. All amounts are integers in units of L2 gas. [Conventions](reference/conventions.md) has the
fields and words that all commands share, also for an error.

| Field | Meaning |
| --- | --- |
| `result` | `complete`, `finding` or `unknown` |
| `next` | What to do with the report, with the names of the parameters that it is about, or `null` |
| `conditional`, `entries[].conditional` | True if a limit depends on a value of `--set`. It is then not a limit for all inputs. |
| `class` | The `file` with its `sha256`, and the `class_hash` or null for a class without an ABI |
| `class.source_check` | [Whether the class file still belongs to its source](errors.md#a-class-file-that-is-older-than-its-source) |
| `proof` | `status` is `proved`, `refused` or `not_run`, with the `reason` and `refused_at` (`statement`, `function`, `place`, `entries`), or with the `theorem`, the `assumptions` and the `receipt` |
| `prices` | The Starknet version of the price table and its source |
| `entries[].limit`, `.fixed` | The limit or null, and the part of it without parameters |
| `entries[].limit_basis` | The weakest basis of the parts: `estimated`, or `reported` if only the constants of the Starknet version are not proved |
| `entries[].estimated_limit`, `.estimated_fixed` | The same without paths that `hc bound` finds impossible |
| `entries[].parts[]` | `what`, `gas` and `basis`: `reported`, `proved` or `estimated` |
| `entries[].counted[]` | Known repetitions and lengths: `name`, `unit`, `count`, `gas_each`, `gas` |
| `entries[].parameters[]` | `name`, `steady_names` without lines, `unit`, `meaning`, `gas_each`, `value` or null, `gas`, `includes`: what each repetition contains, `called_from`: the lines that call a library function, and for a loop `last_run`: gas of the run that does not repeat, which is a part of `fixed` |
| `entries[].path[]`, `.path_not_run` | Gas on each line of the dearest path that was found, and gas on it that pays for other paths |
| `compared` | Null, or with `--compare` the `class` and `proof` of the other class, and `entries[]` with `old`, `new` and `change` of the limit without parameters, and the parameters of both. The fields of one class are null if only the other one has the entry point. |
| `entries[].loops[]` | `name`, `gas` and `lines` of the dearest repetition of each loop |
| `entries[].new_slots` | `at_most` (or null), `gas_each`, `gas`, and the `basis`, which is always `estimated` |
