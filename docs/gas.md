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

**Use them only on projects whose build you would run.** With `--run` they build the project and run its tests, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

## Prepare a package

1. [Install hairy-cairo](guide/install.md). You also need Starknet Foundry 0.53.0 or newer.
   A new Foundry refuses an old Scarb. For example, Foundry 0.62.1 needs Scarb 2.13.1. For a project with an older Scarb, take
   an older Foundry and set `SNFORGE` to its program. Foundry 0.55.0 takes Scarb 2.11.4 with the package `snforge_std_deprecated`.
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

### Measure the profile that you declare

Foundry builds tests with the Scarb profile `dev`. If you declare the release build, measure that one. Its
gas can be very different, above all if `dev` turns off inlining. Put the setting of step 2 below
`[profile.release.cairo]` too, and run

```sh
hc gas path/to/package --run --release
```

The first line of each report names the profile. If you run Foundry yourself, use `snforge test --release`.

### Run the tests again after an edit

Traces belong to the source that was compiled. If a source file, `Scarb.toml` or `Scarb.lock` of a package
in use changed later, the command prints no report, names the file and ends with exit code 2 and the
[code](errors.md) `stale-traces`. `--allow-unknown` does not change that. `hc gas --run` saves a digest of each file, so a new checkout or a
restored cache with the same content is no change. For traces that you saved yourself only the time of
the file counts.

A package is in use if a call ran its code, or if a manifest in use names it with `path`, also through a workspace, a
patch or another such package. So an edit in a package that has only constants or types counts too. `dev-dependencies`
count for the tested package. If such a package is not there, the command ends with an error.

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
| column `gas` | Gas of the function or the line itself, without functions that it calls |
| column `with calls` | Gas of the function or the line and of all that it calls |
| column `not run` | Gas that calls paid for this line when it did not run |

If an entry point runs more than one function of your project, a list by function comes before the lines:

```
           gas    with calls  function
       923 765     7 696 600  borrow  src/market.cairo:174
     1 943 360     3 696 470  check_health  src/market.cairo:371
     1 519 980     1 609 547  accrue_interest  src/market.cairo:288
```

The rows overlap: `borrow` calls the other two, so its second number has their gas, too. Look there first, because many
cheap lines of one function can cost more than the dearest line. The list has no gas for lines that did not run. It has
at most 12 functions, and `functions` in the JSON report has all of them.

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

A test can call an entry point that does not exist, for example to see that it fails. Then no code
runs, Foundry reports 0 gas, and so does this report. That is no unknown call.

Nothing here is proved, and the report never says so.

For each call the command adds up the gas of all lines and compares the sum with the total that the trace gives.
Foundry's gas report has no number for a single call. So the command also compares, for each test and entry point,
the number of calls and the least and greatest total, which must be equal, and the mean, which can differ by 1 because
of rounding. If one unit is missing it prints no report and ends with exit code 2. The prices come from the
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

A change can be dearer on purpose. Then give this entry point a limit of its own, and keep the common one for
all others:

```sh
hc gas diff ../before . --max-increase 1% --max-increase Vault.deposit=15%
```

A call that ends with a panic stops early, so its change says little about what a call costs. The text marks such
calls with `ENDS WITH A PANIC`, and in the Markdown table they have a row of their own. The limit holds for them
too, because a user pays for a call that fails. `--max-increase panics=20%` gives them another limit, if they end with a
panic in both versions.

`--report gas.json --markdown gas.md` writes the JSON report and a short table for the pull request next to the
text. If the command ends with an error, both files have the error. A test that fails has no gas, so the table cannot show it. Its
name is above the table, and the title counts it.

The two versions must be two directories. Calls are matched by test, contract, entry point and
position. New and removed calls are listed and not compared. If a test makes another number of
calls than before, a pair can be two different calls, and the report has a warning. There is also a warning if a
call succeeds in one version and ends with a panic in the other.

A test that fails has no gas, so its calls cannot be compared. If a test fails in the new version, the report names
it, and the exit code is 1 with or without a limit. `--allow-unknown` does not change that. Less gas is no success if
the tests do not pass. A test that fails only in the old version is unknown.

Tests can miss a change of behaviour. [`hc same`](same.md) compares the two contract classes. It proves
for all inputs that an entry point is the same, or it says that it cannot decide.

### Without the old version

The old version can be a saved report. Then its tests do not run again:

<!-- not run: the two commands need two versions of a package -->
```sh
hc gas . --run --report base.json                    # on the main branch
hc gas diff base.json . --run --max-increase 1%      # on the branch of the change
```

All totals, limits and exit codes are the same as with two directories. A saved report has no source, so the
command does not say why a total changed, and there are no class sizes. Compare two directories for that. Save the
report again after an update of Starknet Foundry or of the compiler: if the prices are of another Starknet version,
the result is `unknown`, and a change of the compiler is not visible in the report.

### Another class of the same source

`hc optimize` makes a new class, and its report only has an estimate. Run your own tests with this class:

<!-- needs: hc gas diff --replace -->
```sh
hc gas diff . --run --replace Vault=cheaper.contract_class.json --max-increase 0
```

The command runs the tests as usual, and then again in a copy of the package. There, the file is in place of the class
that Scarb made for the contract `Vault`. All totals, limits and exit codes are the same as with two directories, and a
test that fails with the new class is a finding. The new class has no source lines, so the report has no causes. Your
package does not change.

Without `--run` the first version is the saved run. If Scarb now makes another class of your source, for example after
an update, the command stops, because the difference would have two reasons.

### Causes

Each change has a cause:

| Label | Meaning |
| --- | --- |
| `measured: on the edited lines` | The gas is on lines that you edited, or in functions that these lines call. |
| `measured: the called contract costs another amount` | The report names the entry points that changed, and the largest cause in the first of them, over all its calls. |
| `estimated: an edited condition decides about this line` | The line is the same and an edited `if`, `match` or loop decides if it runs. |
| `estimated by name: this line uses an edited declaration` | The line is the same and it names a constant, type or function whose declaration was edited, or a field of an edited struct. With `through`, it names something that depends on the edited declaration. |
| `estimated: this line chooses between branches with an edit` | The compiler makes branches equally dear, and this gas is on the line of the condition. |
| `unknown` | None of these. |

A new field in a `Storage` struct can make every access through that struct dearer, also to the other
fields. The report then names `Storage` and the line of the new field. A name counts only if the
text around it fits: a parameter with the name of an edited field is no cause.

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
| 2 | An error, without a report: the source changed after the tests ran, the sums differ from Foundry's report, a file is damaged, an option is wrong, or no call has the name in `--entry`. |
| 3 | Unknown: a call or a test could not be measured, or the saved test run was stopped. The report names it. |

| Option | Effect |
| --- | --- |
| `--run` | Run Foundry first. `SNFORGE` can name the program. |
| `--release` | With `--run`: use the release profile of Scarb |
| `--test TEXT` | Only tests whose name contains the text. With `--run`, Foundry runs only these. |
| `--entry NAME` | Only this entry point: `transfer` or `Token.transfer`. Can be given more than once. In `diff` the new version must have a call of it. |
| `--max-increase LIMIT` | `diff` only: `5000` for gas, or `1%` of the old total. `NAME=LIMIT` is for one entry point and comes before the limit for all. `panics=LIMIT` is for the calls that end with a panic in both versions and comes before the others. |
| `--allow-unknown` | Exit code 0 instead of 3. The report still names what is unknown. |
| `--lines COUNT` | Lines of text for each entry point. In `diff`, `--lines 0` prints one line for each: how many calls changed, with the smallest and the largest change. |
| `--json` | All data as JSON |
| `--report FILE`, `--markdown FILE` | Also write the JSON report, or a short summary for a pull request, to a file |

Starknet Foundry saves no trace of a fuzz test. Such tests are counted in a line `not measured`, and listed in `fuzz_tests`.
They do not change the result, so a gate works in a package that has some. An entry point that only fuzz
tests call is not in the report. If there are no other tests, the result is `unknown`.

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
| `profiles` | The Scarb profiles of the test classes |
| `classes[]` | `contract` and `class_hash` of each class that ran. [`hc same`](same.md#which-files) and `hc bound` name a class by the same hash, so you can see that two reports are about the same code. Null for a class without an ABI |
| `entries[].calls[]` | `test`, `number` (which call of this entry point in the test), `total`, `ran` (false if no code ran), `failed` (it ended with a panic, or null if that is not known), `gas` by kind, `unknown` (the reason) |
| `entries[].gas`, `entries[].lines[]` | Sums over `measured_calls` calls. These are the calls that succeed or, if `of_failed_calls` is true, those that end with a panic. A line has `file`, `line`, `text`, `gas` by kind with `not_run`, `inclusive`. |
| `failed_tests[]` | Each `test` that does not pass |
| `untraced[]` | Tests without a usable trace, with the `reason` |
| `fuzz_tests[]` | Names of the fuzz tests, which are not measured |
| `warnings[]` | For example that a filter left out tests of the saved run |

| Field of `hc-gas-diff/v1` | Meaning |
| --- | --- |
| `result` | `complete`, `finding` or `unknown` |
| `entries[].limit`, `entries[].limit_of_panics` | The limit of the calls, and that of the calls that end with a panic in both versions |
| `entries[].calls[]` | `test`, `number`, `old`, `new`, `change`, `over_limit`, `unknown`, `failed` (`old` and `new`: it ended with a panic) |
| `entries[].causes[]` | `basis`, `estimated`, `known`, `change`, `gas` by kind, `calls`, `edit` (`old` and `new` lines), `name` (the edited declaration or the called entry points), `uses` (what the line names, if that only depends on the edited declaration), `line` (the line that did not change), `through` (the largest cause in the called contract) |
| `profiles` | The Scarb profiles of the `old` and the `new` test classes |
| `saved_report` | True if the old version is a saved report. `causes` and `classes` are then empty. |
| `classes[]` | `contract` with the `class_hash` and the size in felts of the `old` and the `new` class |
| `failed_tests[]` | Each `test` that does not pass, with the `version`: `new` or `old` |
| `new_calls[]`, `removed_calls[]` | Calls that exist in only one version. `test_failed` is true if the test does not pass in the other one. |

## Limits

* Only L2 gas. L1 gas, L1 data gas, and fees are not part of the traces.
* Only what your tests call. A test is not a measurement of the network.
* A test class is compiled for the tests. Its size can differ from the class that you declare, and with
  another profile its gas differs too.
* Mocked calls and classes from a fork have no trace. A mocked call is missing in Foundry's report
  too.
* The operations `coupon_buy`, `coupon_refund`, `coupon_call`, `gas_reserve_create` and
  `gas_reserve_utilize` keep gas for later. They are refused by name, like every operation and
  system call that this version does not know.
* Prices are known for Starknet 0.14.0 to 0.14.5. `tools/gen_gas_prices.py` writes the table.
