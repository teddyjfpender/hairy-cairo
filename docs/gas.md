# Find where gas goes with `hc gas`

Starknet Foundry prints how much L2 gas each call of a test uses. `hc gas` shows which source
lines use it. `hc gas diff` compares two versions of a package and names the edits behind each
change.

```sh
hc gas path/to/package --run
hc gas diff path/to/old path/to/new --max-increase 1%
```

[`hc advise`](advise.md) reads the same traces and suggests edits. [`hc bound`](bound.md) needs no
test: it limits the gas of an entry point for all inputs.

Both commands read what Foundry saves. They run no tests of their own and never send a transaction.

## Prepare a package

1. [Install hairy-cairo](guide/install.md). You also need Starknet Foundry 0.53.0 or newer.
2. Let the compiler write source places into the test classes. Add this to `Scarb.toml`, at the
   root of the workspace:

   ```toml
   [profile.dev.cairo]
   unstable-add-statements-code-locations-debug-info = true
   ```

3. Run the tests. `hc gas --run` does it, or you can do it yourself:

   ```sh
   mkdir -p snfoundry_trace
   snforge test --save-trace-data --gas-report > snfoundry_trace/gas-report.txt
   ```

The setting changes only debug data. Keep the class files in `target` until `hc gas` has run,
because the traces refer to them. If you save the report yourself, set
`tracked_resource = "sierra-gas"` if your package uses another value.

## Read the report

```
Till.fee  (2 calls)
  gas for one call (mean)         18 025
  ...
           gas    with calls      not run  line
```

| Part | Meaning |
| --- | --- |
| `computation` | Steps and builtins, also the steps that prepare a system call |
| `storage` | Reads and writes of storage |
| `events` | The system call that emits an event, and its keys and data |
| `hashes` | Pedersen, Poseidon, Blake, Keccak and SHA |
| `syscalls` | All other system calls |
| `calls` | Everything that a called contract used. That contract also has its own entry. |
| `lines that did not run` | Gas that a call pays for lines that it did not run |
| column `gas` | Gas of the line itself, without functions that it calls |
| column `with calls` | Gas of the line and of all that it calls |
| column `not run` | Gas that calls paid for this line when it did not run |

A call that ends with a panic stops early, so it says little about what a call costs. The mean, the kinds and the
lines have only the calls that succeed:

```
Pool.swap  (7 calls, 2 of them end with a panic)
  mean of 5 that succeed       3 202 712
  ...
  not in it: calls that end with a panic, 454 820 to 969 360 gas
```

If every call of an entry point ends with a panic, the numbers are of those calls.

### Gas for lines that did not run

A Cairo function withdraws gas for the dearest way that can follow. If a call then takes a cheap
branch, it has already paid for the dear one. Foundry's total includes this gas, and nothing in a
normal profile shows it. The `not run` column puts it on the lines that made the other way dearer.
A negative number belongs to a line that did run, and that the other way does not have. To save this
gas, make the dear branch cheaper or put a loop or a function with its own withdrawal in it.

### What the numbers rest on

| Word in the report | Meaning |
| --- | --- |
| `compared` | The number is equal to the number in Foundry's gas report. |
| `measured` | The number follows from the machine trace. The parts of each call add up to its total. |
| `estimated` | A rule about the source text or a name suggests this cause. It can be wrong. |
| `unknown` | The command does not know. |

Nothing here is proved, and the report never says so.

For each call the command adds up the gas of all lines and compares the sum with Foundry's total.
If one unit is missing it prints no report and ends with exit code 2. The prices come from the
Cairo compiler library and from the published constants of Starknet. `hc gas` picks the newest
price table that gives every total of your gas report.

Some gas has no certain line. A trace counts the words of calldata only as a sum, so if two calls
on different lines share it, the report says `(no single line)`.

Each access to a dictionary pays as if its key were new. The end of the dictionary gives gas back
for every repeated key. The trace shows how often, and the report subtracts this gas on the line
where the dictionary ends. That line can have a negative number.

## Compare two versions

```sh
git worktree add ../before main
hc gas diff ../before . --run --max-increase 1%
```

The two versions must be two directories. Calls are matched by test, contract, entry point and
position. New and removed calls are listed and not compared. If a test makes another number of
calls than before, a pair can be two different calls, and the report has a warning. There is also a warning if a
call succeeds in one version and ends with a panic in the other.

A test that fails has no gas, so its calls cannot be compared. If a test fails in the new version, the report names
it, and the exit code is 1 with or without a limit. `--allow-unknown` does not change that. Less gas is no success if
the tests do not pass. A test that fails only in the old version is unknown.

Tests can miss a change of behaviour. [`hc same`](same.md) compares the two contract classes for all inputs.

Each change has a cause:

| Label | Meaning |
| --- | --- |
| `measured: on the edited lines` | The gas is on lines that you edited, or in functions that these lines call. |
| `measured: the called contract costs another amount` | The report names the entry points that changed, and the largest cause in the first of them, over all its calls. |
| `estimated: an edited condition decides about this line` | The line is the same and an edited `if`, `match` or loop decides if it runs. |
| `estimated by name: this line uses an edited declaration` | The line is the same and it names a constant, type, field or function whose declaration was edited. |
| `estimated: this line chooses between branches with an edit` | The compiler makes branches equally dear, and this gas is on the line of the condition. |
| `unknown` | None of these. |

The causes of an entry point always add up to its change. Comments, white space and new names for
local variables are no edits. The edits come from the parser of the Cairo compiler.

How often is the first cause right? [A test on 20 commits](research/gas-diff.md) of public projects
lists the results and the misses.

The report also has the size of each class before and after, next to the limit of the network.

## Use it in CI

| Exit code | Meaning |
| --- | --- |
| 0 | Every call was measured, and no call is over the limit. |
| 1 | A test does not pass (`diff`: in the new version), or at least one call is over `--max-increase`. |
| 2 | An error: the sums differ from Foundry's report, a file is damaged, or an option is wrong. |
| 3 | Unknown: a call or a test could not be measured, or the saved test run was stopped. The report names it. |

| Option | Effect |
| --- | --- |
| `--run` | Run Foundry first. `SNFORGE` can name the program. |
| `--test TEXT` | Only tests whose name contains the text. With `--run`, Foundry runs only these. |
| `--entry NAME` | Only this entry point: `transfer` or `Token.transfer` |
| `--max-increase LIMIT` | `diff` only: `5000` for gas, or `1%` of the old total |
| `--allow-unknown` | Exit code 0 instead of 3. The report still names what is unknown. |
| `--lines COUNT` | Lines of text for each entry point |
| `--json`, `--report FILE` | All data as JSON, on standard output or also in a file |

Foundry saves no trace for fuzz tests. They are unknown, so a package with fuzz tests needs `--test`
or `--allow-unknown`.

In a large project, `--run --test TEXT` takes seconds where all tests take minutes. The saved run then has only these
tests. A later command without `--test` says how many are missing.

## JSON

The formats are `hc-gas/v1` and `hc-gas-diff/v1`. New fields can be added. A field that is removed
or changes its meaning gives a new version. All amounts are integers in units of L2 gas. [Conventions](reference/conventions.md) has the fields and words that all
commands share.

| Field of `hc-gas/v1` | Meaning |
| --- | --- |
| `result` | `complete`, `finding` (a test does not pass) or `unknown` |
| `basis` | What each number rests on |
| `prices` | The Starknet version of the price table and its source |
| `entries[].calls[]` | `test`, `number` (which call of this entry point in the test), `total`, `failed` (it ended with a panic, or null if that is not known), `gas` by kind, `unknown` (the reason) |
| `entries[].gas`, `entries[].lines[]` | Sums over `measured_calls` calls. These are the calls that succeed or, if `of_failed_calls` is true, those that end with a panic. A line has `file`, `line`, `text`, `gas` by kind with `not_run`, `inclusive`. |
| `failed_tests[]` | Each `test` that does not pass |
| `untraced[]` | Tests without a usable trace, with the `reason` |
| `warnings[]` | For example, a source file that is newer than the traces |

| Field of `hc-gas-diff/v1` | Meaning |
| --- | --- |
| `result` | `complete`, `finding` or `unknown` |
| `entries[].calls[]` | `test`, `number`, `old`, `new`, `change`, `over_limit`, `unknown`, `failed` (`old` and `new`: it ended with a panic) |
| `entries[].causes[]` | `basis`, `estimated`, `known`, `change`, `gas` by kind, `calls`, `edit` (`old` and `new` lines), `name` (the edited declaration or the called entry points), `line` (the line that did not change), `through` (the largest cause in the called contract) |
| `classes[]` | `contract` with the `old` and `new` size in felts |
| `failed_tests[]` | Each `test` that does not pass, with the `version`: `new` or `old` |
| `new_calls[]`, `removed_calls[]` | Calls that exist in only one version. `test_failed` is true if the test does not pass in the other one. |

## Limits

* Only L2 gas. L1 gas, L1 data gas, and fees are not part of the traces.
* Only what your tests call. A test is not a measurement of the network.
* A test class is compiled with the settings of the test profile. Its size can differ from the class
  that you declare.
* Mocked calls and classes from a fork have no trace. A mocked call is missing in Foundry's report
  too.
* The operations `coupon_buy`, `coupon_refund`, `coupon_call`, `gas_reserve_create` and
  `gas_reserve_utilize` keep gas for later. They are refused by name, like every operation and
  system call that this version does not know.
* Prices are known for Starknet 0.14.0 to 0.14.5. `tools/gen_gas_prices.py` writes the table.
