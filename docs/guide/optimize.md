# Optimize for gas

`hc optimize` looks for a cheaper form of a compiled program. It keeps a change only if the checker accepts
it. `hc verify` checks the result again, for somebody who does not trust the optimizer.

**Use them only on projects whose build you would run.** For a Scarb project they start Scarb, and that [can start programs](../reference/conventions.md#projects-from-somebody-else) that the project
names.

Read this first, because the word "cheaper" has two meanings:

| | Steps | Gas |
| --- | --- | --- |
| What it is | What the Cairo virtual machine (VM) does, one instruction at a time | What the program charges to its own gas counter |
| Who pays | Whoever proves the run | The caller of a contract |
| What `hc optimize` can lower | Steps, for programs that run **off-chain** | Gas, for [contracts](#contracts-and-never-dearer), with `--contract` |

Off-chain means that you run and prove the compiled code yourself. Starknet compiles a contract from its
Sierra and ignores other CASM. So the output of the next two sections **cannot be deployed**, and it does not
lower a transaction fee. [Contracts](#contracts-and-never-dearer) have their own section.

## A program without gas

Run these commands from the root of the hairy-cairo checkout or of the unpacked [download](download.md):

```sh
export PATH="$PWD/build/bin:$PATH"
mkdir -p build/guide
hc optimize bench/o1/workloads/felt_loop.cairo --no-gas --require-complete --require-rewrite \
  -o build/guide/loop 2> /dev/null
```

```text
hc optimize: optimized, written to build/guide/loop
  proved     the CASM of the original program follows its Sierra, under the assumptions of the checker
  unknown    whether the new CASM does the same: a checker accepted each change, and no theorem covers a whole change
  size       98 words of CASM
  rules      loop (checked by o1-loop), o2 (checked by casm-o2), power (checked by casm-power)
Check it with hc verify and your own source. docs/reference/optimizer.md says what each check covers.
next: run your own inputs with both programs, because no check compares the steps
```

The [program](../../bench/o1/workloads/felt_loop.cairo) has one loop. Compare the steps before and after:

```sh
o2-run run build/guide/loop/base.sierra.json --arg 1000 | grep -o '"status.*'
o2-run run build/guide/loop/base.sierra.json --casm build/guide/loop/output.ir.json --arg 1000 \
  | grep -o '"status.*'
```

```text
"status":"success","steps":8011,"values":["1186455801316998552436353814639304052132229156694150005755800560588816111555"]}
"status":"success","steps":372,"values":["1186455801316998552436353814639304052132229156694150005755800560588816111555"]}
```

This loop is a very good case. Other programs can gain much less, or nothing. The new code is also longer, so for
a small input it can take *more* steps. Measure with your own inputs.

Check the result with the original source, which you choose yourself:

```sh
hc verify build/guide/loop --against bench/o1/workloads/felt_loop.cairo \
  --no-gas --require-complete --require-rewrite 2> /dev/null | head -n 1
```

```text
hc verify: build/guide/loop passes, optimized
```

`hc verify` ends with exit code 1 if a check refuses the files. `--json` prints the full report of both commands.

| Option | What it does |
| --- | --- |
| `--no-gas` | Compile without a gas counter. You must say so, because it is another program. |
| `--require-complete` | Fail if a step from Sierra to CASM is not proved completely |
| `--require-rewrite` | Fail if no change was accepted |
| `--reject-external` | Fail if a proof uses an assumption named `external_*` |

Use the same options for `hc optimize` and `hc verify`. With another source or other options, `hc verify` stops with
[`other-input`](../errors.md) and says what differs.

## A program that keeps its gas

With `--preserve-gas`, the Sierra and all of its charges stay as they are. Only the CASM gets shorter. You
give the table of gas costs, because the checker must not take it from the optimizer:

```sh
hc-oracle compile conformance/corpus/amm_swap/program.cairo -o build/guide/swap.json
hc-oracle gas-costs build/guide/swap.json -o build/guide/costs.json
hc optimize build/guide/swap.json --sierra --preserve-gas --costs build/guide/costs.json \
  --require-rewrite -o build/guide/swap > /dev/null 2>&1
hc verify build/guide/swap --against build/guide/swap.json --sierra --preserve-gas \
  --costs build/guide/costs.json --require-rewrite > /dev/null 2>&1 && echo verified
o2-run run build/guide/swap.json --available-gas 448920 \
  | grep -oE '"(gas_consumed|status|steps)":[^,]*'
o2-run run build/guide/swap.json --casm build/guide/swap/output.ir.json --available-gas 448920 \
  | grep -oE '"(gas_consumed|status|steps)":[^,]*'
```

```text
verified
"gas_consumed":"384120"
"status":"success"
"steps":3116
"gas_consumed":"384120"
"status":"success"
"steps":2984
```

The gas is the same and the steps are fewer. With one unit of gas less, both programs panic.

## Which front end to use

A front end turns the Cairo source into Sierra. `hc` has its own one, and it is the default for a Cairo file. **If gas
matters to you, start from the official front end, and then use the optimizer.** On random programs with much
arithmetic, our front end used about a quarter more gas than the official one, and it was never cheaper. The
optimizer does not promise to win that back. [The reference](../reference/coverage.md#status-reports) has the
numbers.

| Your input | What to do |
| --- | --- |
| A contract | Build it with Scarb, and optimize the Sierra of its class, as [below](#contracts-and-never-dearer). Scarb uses the official front end. |
| A Cairo file or a Scarb project with one target, with `--no-gas` or `--preserve-gas` | Add `--frontend upstream` to `hc optimize` and to `hc verify` |
| A program that our front end refuses | The same. Without the option, `hc optimize` stops and prints the command to use. |
| A Cairo file with `--contract` | This always starts from our front end, and "never dearer" compares with the output of *that*. The option `--frontend` is refused. |
| A Sierra file from `hc-oracle compile` | This is already from the official front end |

## What is checked, and what is not

* The step from Sierra to CASM of the *original* program is proved as in [`hc certify`](read-a-report.md#claims).
* Each change has its own check. Some of these checks compare the code with a fixed pattern. The pattern itself
  is trusted and not proved. [The optimizer reference](../reference/optimizer.md) says which.
* Nothing proves that the new program takes fewer steps. That is a measurement on your input.
* Some changes for programs without gas use more range checks, which also cost something to prove.

## When nothing changes

Without `--require-rewrite`, the command keeps the original code if it finds nothing better, and exits with 0. The
report then says `unchanged`. With the option it fails with exit code 1. Both are normal. The optimizer knows a
limited set of patterns, and your program may not have one of them.

## Contracts and "never dearer"

A contract can only get cheaper if its *Sierra* changes, because the network compiles the Sierra. The
[example](examples/vault/src/lib.cairo) is a small vault. It takes a fee with a division by a constant, and it
reads and writes the balance of the same caller. Build it with Scarb:

```sh
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
cp -R docs/guide/examples/vault build/guide/vault
cd build/guide/vault
"$HC_SCARB" --quiet build
```

Then optimize its class. `hc` takes the Sierra and the entry points from that file. Check the result against the class that
you chose yourself:

<!-- needs: hc optimize --contract -->
```sh
hc optimize target/dev/vault_Vault.contract_class.json --contract -o cheaper > /dev/null 2>&1
hc verify cheaper --against target/dev/vault_Vault.contract_class.json --contract
```

```text
hc verify: cheaper passes, optimized
  proved     in the meaning of Sierra, 2 entry points with the same results and requests and never more gas, until the old program runs out of gas
  estimated  111482 -> 100208 gas: each charge times an estimate of how often it runs. This ranks versions and predicts no call
  compared   1381 -> 1366 words of CASM, 874 -> 938 Sierra statements
  unknown    no class file was compared. Give the one that you will declare with --class
  rules      divisions 1, narrow 1, refund 1, reuse 1
next: measure your own calls with `hc gas diff DIR --run --replace CONTRACT=FILE`, because the gas here is an estimate
```

The line `proved` is the verdict of the checker for these entry points, and says where it stops. With `--json` it is
the field `never_dearer`. If you give Cairo source in place of Sierra, a line `unknown` (`not_compared`) names the
entry points that the verdict leaves out, because they need a builtin before they first withdraw gas. The line
`estimated` (`estimated_gas`) is not a measurement.

### Check the file that you declare

Put the new Sierra into a class with the same interface. This is the file that you could declare:

```sh
hc-oracle class-repack target/dev/vault_Vault.contract_class.json cheaper/program.sierra.json \
  --pass-gas --compute -o cheaper.contract_class.json
```

**The verdict above is about the bundle `cheaper`, and not about this file.** If somebody gives you a class and a bundle, the
class can have another program in it. So give the class to `hc verify` with `--class`:

<!-- needs: hc verify --class -->
```sh
hc verify cheaper --against target/dev/vault_Vault.contract_class.json --contract \
  --class cheaper.contract_class.json | grep "original class"
```

```text
  compared   cheaper.contract_class.json is the original class with this program: the program, the entry points, the ABI and the versions are equal
```

The command fails and names the difference if the class has another program than the bundle, or another ABI, another entry
point or another function behind a selector than the original. With `--json` this is the field `class`.

Four commands look at four different things, and none replaces another:

| Command | What it answers | What it does not know |
| --- | --- | --- |
| `hc verify cheaper --against OLD --contract --class NEW` | Is `NEW` the old class with the verified, never dearer program? | The CASM |
| `hc certify NEW` | Does the CASM follow the Sierra of `NEW`? | The old contract. **It also accepts a class with other behaviour.** |
| `hc certify NEW --original OLD` | Does the CASM of `NEW` do what the Sierra of `OLD` does, for no more gas? | What happens after `OLD` has run out of gas. The use of builtins and the ABI. |
| [`hc same OLD NEW`](../same.md) | Does each entry point behave as before? It needs nothing from the optimizer. | Gas, and entry points that it cannot decide |

```sh
hc certify cheaper.contract_class.json --original target/dev/vault_Vault.contract_class.json \
  --require finished-calls-listed | grep -e CERTIFIED -e Claims
hc same target/dev/vault_Vault.contract_class.json cheaper.contract_class.json | grep external
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm, finished-calls-listed, optimized-to-original
  not decided    -         external    share
  same           proved    external    deposit
```

`share` is not decided, because `hc same` cannot prove the change that the optimizer made to its arithmetic. For this entry
point you have the evidence that `hc verify` prints, and the claim `optimized-to-original`.

The claim `sierra-to-casm` is about the new class alone. `optimized-to-original` compares its CASM with the Sierra of
the class that you built, in one theorem. Its meaning is the promise [below](#what-the-promise-says), for the machine
code. `hc verify` compares only the two Sierra programs. It also checks each step of the optimizer.

The report lists the entry points at the end. `open_types 3x` under one of them means: it can reach three statements
at which the claim [assumes a type](../assumptions.md#original). Typical ones are the length of an array and the data about the
current call. In [our measurement](../spec/25-improvement.md#entry-points) no public class had another kind.

**The claim is about your two files, and not about a contract at an address.** Before you replace a contract, compare the
[compiled class hash](certify-a-contract.md#compare-the-compiled-class) in the report with the one on the network. [What is
missing](../spec/25-improvement.md#what-is-missing-for-a-deployed-contract) lists what the claim leaves open even then.

If your package has tests with Starknet Foundry, run them with the new class. This is the only number here that is
measured and not a limit or an estimate:

<!-- not run: it names a file of yours -->
```sh
hc gas diff path/to/package --run --replace Vault=cheaper.contract_class.json
```

It prints the old and the new gas of [each call in your tests](../gas.md#another-class-of-the-same-source), and a test
that fails with the new class.

To see each entry point, compare the [upper limits](../bound.md) of the two classes:

```sh
hc bound cheaper.contract_class.json --compare target/dev/vault_Vault.contract_class.json | grep -A 3 "^compared"
```

```text
compared: the limits of cheaper.contract_class.json (new) with those of target/dev/vault_Vault.contract_class.json (old)
            old           new       change  entry point
        386 210       380 650       -5 560  deposit
         27 190        17 320       -9 870  share
```

A limit is for the dearest call, so another call can save less, or nothing.

The class can come from an older Scarb, if that has Sierra 1.5 or newer (`scarb --version` shows it). `hc optimize`
refuses an older one, because the network compiles it with other settings. The new class keeps the version of the old
one, so the network compiles both by the same rules. If the optimizer used an operation that the older version does not
have, `class-repack` refuses, and you need a class from a newer Scarb.

With this option the old class has the claim `finished-calls`, and the new one only
[`finished-calls-listed`](read-a-report.md#a-call-of-a-contract-was-refused). The optimizer replaced a division by an
operation that the check of calls that end does not know yet, so one of the two entry points loses that claim. The rest of
the report lists it.

### Calls on constants

The official compiler does not compute everything that it could. `SCALE * SCALE` with two `u256` constants, for example, is
a product with an overflow check at run time, about 11,000 gas each time. One more command computes such calls. Run
it **before** `hc optimize`:

<!-- not run: it names a file of yours -->
```sh
hc-oracle class-inputs OLD.contract_class.json -o inputs
hc-opt known-calls inputs/input.sierra.json -o known.sierra.json
hc-oracle class-repack OLD.contract_class.json known.sierra.json --pass-gas --compute -o known.contract_class.json
hc optimize known.contract_class.json --contract -o cheaper
hc-oracle class-repack OLD.contract_class.json cheaper/program.sierra.json --pass-gas --compute -o NEW.contract_class.json
hc certify NEW.contract_class.json --original OLD.contract_class.json --require optimized-to-original
```

The second command prints the calls that it replaced. If the list is empty, use `hc optimize` alone. **The last command is
the check.** `hc verify` compares with `known.contract_class.json` and not with your original.

Few contracts have such calls. [We found](../../bench/contracts/REPRICE.md#calls-on-constants) them in three of the 12 measured classes.

### What to expect

On contracts that we did not use to tune the optimizer, the typical successful call saved **nothing or very little**.
Large savings came from a few contracts with much wide arithmetic. The code usually gets longer, in the worst case that
we saw by more than a tenth. So measure your own calls as above, and compare the size with the limit of the network.
[The results](../spec/28-results.md) have the numbers.

### What the promise says

"Never dearer" means: take any run of the new program. At every request to Starknet and at the end, it has at
least as much gas left as the old program has at the same place. This holds on every path, and not only for the
runs that somebody measured. A change that makes one path dearer is refused, even if it saves gas on others.

**The promise stops where the old program runs out of gas.** This means that the old program cannot pay for its
next part, or that a contract which it calls reports that it ran out of gas. The new program can have more gas
left there, so it can run on. After that point it can

* succeed where the old program failed,
* make calls that the old program never reached,
* fail later, and use *more* gas than the old program did.

So "never dearer" does not say that a failing call costs less. If your contract or its callers rely on a call
that fails for lack of gas, keep the original.

Other limits:

* The new class has another class hash. For the network it is another contract, with other limits for the gas
  that a call needs.
* `hc verify` gives the promise for the meaning of the Sierra. For the CASM, use `hc certify` with `--original`. That
  claim has [more assumptions](../assumptions.md#original).
* The option `--allow-dearer` turns the comparison off. Then there is no such promise.
* It takes the prices of the official compiler as given.
* It assumes that a contract that you call with more gas answers the same and gives the extra gas back. A
  contract that reads its own gas can break this.
* A program that reads its remaining gas itself is refused.
* The gas of a program is not the whole fee of a transaction.

### Keep a property that you proved

This is for people who prove properties of a contract in Lean. If you proved one about the **original**, you do not have to
prove it again for the optimized class. The theorems are in
[`Improve/Carry.lean`](../../checker/HairyCairoChecker/Improve/Carry.lean), and they hold for every accepted pair of classes:

| Your property | Theorem | What you get for the optimized CASM |
| --- | --- | --- |
| does not mention gas, and holds for the original whatever each gas test says, and whatever Starknet would answer to the same request at another gas level | `carry_blind` | It holds in every covered call, also after the original has run out of gas |
| mentions gas, and more gas cannot make it false, such as "costs at most 5000, for given builtin prices and a given limit on what the called contracts take" | `carry` | It holds, or the original lacks gas in that call |
| does not mention gas, and is kept by each call of the original, whatever each gas test says, and whatever Starknet would answer to the same request at another gas level | `invariant` | It holds after every finite history of calls |
| says which kinds of system calls there are | `known_calls` | No other kind than somewhere in the original program. You prove nothing. |

A **covered call** is every accepted run of a compared function that ends and meets the
[assumptions](../assumptions.md#original). The theorems are about Sierra functions. That a selector leads to the same
function in both classes is checked by `hc certify --original` and not in Lean.

A property is about what a call shows: its system calls in order, with their data and replies, and its result or panic with
the gas that is left. Storage, events and calls of other contracts are system calls.

For `known_calls`, "the original" is the whole program and not the same entry point. Calls made by library code or by other
contracts are not in this list. So the optimized contract cannot replace its class if the original has neither
`replace_class` nor `library_call`.

These do **not** carry:

* an exact amount of gas, at the end or in a request, because the new class has more left;
* "fails with this much gas", because the new class can go on where the original runs out of gas;
* anything about steps, builtins, the fee, the ABI or the size of the code;
* anything about an entry point that is not in the comparison.

[An example](../../spec/HairyCairoSpec/Improve/CarryControls.lean) has a limit of the cost, the only storage write and an
invariant. It also has four true statements about the original that are false for the optimized one. **It is a small
model that we wrote by hand, and not compiled CASM.**

[A real token](../../checker/HairyCairoChecker/Improve/Erc20.lean) has one property of `transfer`, proved once and concluded
for the CASM of the original and of the optimized class: only the balances of the caller and the recipient can be written, and if the
call returns, the caller had the amount, and the new balance of each of them was written. To check it again, run

```
make test-property
```

The OpenZeppelin ERC20 has more: complete summaries of `transfer`, `approve` and `transfer_from`, in a format without Sierra.
[State a property of a contract](properties.md) shows how to start from them.

Use this file as a pattern for your own entry point, if it has no loop. `tools/write_excerpt.lean` writes the statements of
an entry point as a Lean literal, and `Paths.explore` lists its paths. The kernel checks your property on the literal.
`Join.reads` compares the literal with your class. That check and the one of the two classes run as Lean code outside the kernel.

**What you have to bring.** Four things are your part:

* Your property must be about the meaning of the original that the theorem uses (`Join.original`): Sierra on contents and
  not on memory cells. A proof about another model of Cairo or about raw Sierra first needs a link to it. A proof about
  **all accepted runs of the CASM of the original** is enough only if the original has such a run for each of its paths that shows
  the same as an accepted run of the optimized CASM (`Optimized.Valid.from_casm`). That can fail if there are gas tests. It is proved for small programs without
  gas tests and system calls ([`Improve/Realized.lean`](../../checker/HairyCairoChecker/Improve/Realized.lean)), and for no entry point of a
  contract. So for a contract, prove the property about the Sierra. If your proof needs arguments or replies of their declared types, make that a condition inside the property.
* Lean's kernel does not run the check of the two classes. `hc-check` does, and prints a receipt. In your Lean project
  the accepted pair (`Optimized.Valid`) is a premise.
* All [assumptions of the comparison](../assumptions.md#original) stay.
* For `invariant`, you write how a call changes the world (`next`) and which calls are possible (`calls`). Nobody checks
  this against Starknet. The invariant must hold at the start. A history has finished calls of compared functions, one
  after another. Calls that come in during another call are part of the replies, so `next` must account for them.

No command and no report uses these theorems. `hc certify` claims the same as without them.

## Choose Sierra rules with Foundry

`hc tune` runs a trusted package once for the baseline. Give it the original Starknet class,
the package directory, the fully qualified target and a new output directory outside the project.
For example, run `hc tune original.contract_class.json contracts --entry Token.transfer --calls 8 --trial share --trial joins -o search`.
Use deterministic tests that assert the expected return values and effects. The package must
produce the same Sierra, class version, entry points and ABI as the original.

Each trial adds one rule or a comma-separated group to the rules already retained. Without
explicit trials the order is `share`, `joins`, `inline`. Each candidate starts from the original.
The tool repacks the Sierra and runs `hc verify` against the original with the exact candidate
class. It requires the never-dearer result for every entry point. The [contract proof
limits](#contracts-and-never-dearer) still apply. A failed check stops the run.

Use `--max-felts` to cap candidate Sierra program length and `--min-mean-saving` to set a
minimum average gas reduction against the original. The default minimum is one gas.
The tool compares calls by test, contract, function and ordinal. A regression on any measured
call disqualifies a candidate. It ranks the target by total gas, then worst observed call,
then Sierra length. The search is greedy and depends on trial order. The measured saving
applies to these calls only. Evaluate the selection with separate tests before using it.

Read `selection.json` for the selected file and digest, or the original if no trial qualified.
Numbered directories contain each bundle, class and verification report. A class that exceeds
the cap skips measurement. Program length alone does not establish Starknet acceptance.

For source exploration, `hc advise --measure` also tries chunk sizes from 8 through 128 for
a pure loop that sums a `Span<felt252>` into a zero-initialized `felt252`. The scalar loop
handles the remainder. Test small spans too, since setup can outweigh the saving. These
suggestions are experimental and have no equivalence certificate.

## Find expensive hashes

For Keccak, `hc gas --run` reports the number of syscall invocations in the Sierra walk
and the number of rounds charged by Foundry. Round gas is part of the hash total. The JSON
report includes `entries[].calls[].keccak` with the individual call's counts, round gas
and invocation counts by source location. The trace counts rounds in aggregate. When
several sites share the charge, the report leaves that gas unattributed to specific lines.
An empty input and a two-block input can have the same combined charge as two single blocks.
A price table must agree with both the Foundry summary and the reconstructed call totals.

Use `hc advise --run --measure --patches patches` in a trusted Foundry package with
statement locations enabled. The following source patterns can generate competing edits.

* Literal ASCII byte strings in fully qualified core Keccak-256 calls can become a constant
  little-endian u256. The rule rejects escape sequences.
* A loop over an immutable span parameter can cache an unchanged Keccak or Poseidon result
  at first use. A zero-trip loop still skips the hash. For the recognized pure field sum
  over a u32 range, the advisor can replace repeated additions with a field product.
  Updated spans and iteration-dependent inputs are excluded.
* Recognized byte loops can pack padded little-endian lanes, copy spans eight bytes at a
  time, specialize big-endian serialization or unroll extraction of complete digest limbs.
  `extract-word` unrolls eight division and remainder steps from a zero counter.
  `batch-rounds` groups four iterations over a 24-element u128 table, preserving
  the order. Both can increase class size. See the [SHAKE measurements](../../bench/contracts/TRANSFER.md).
  The delimiter comes from the source. No hash primitive is substituted.

These are narrow syntactic matches. Check the generated source, measure short and long
inputs separately and validate against independent vectors. Estimated loop savings can
exclude replacement overhead. Source suggestions are outside the proof for `hc tune`.

## Search a trusted Cairo package with `hc explore`

For workspace discovery, resumable searches and class comparisons, see [`hc campaign`](campaign.md).

Use this when a change to the algorithm or the representation of an intermediate
value could save more than a local instruction rewrite. Give the tool an offline,
standalone Scarb package with a release Starknet target, its artifact name and
one or more stateful ABI workloads. It builds a copy under the system temporary
directory. Build plugins still run with your permissions. Resolve dependencies
first and avoid dependencies on relative paths outside the package.

```sh
hc explore contracts --class-name exchange_Book \
  --scenario orders.json --scenario fees.json --check deep-queue.json \
  --source src/book.cairo --source src/math --entry take \
  --trials 40 --beam 2 -o search
```

Use the file stem before `.contract_class.json`. Each scenario is an
`o2-run contract` JSON file with a nonempty `calls` array. Each call needs
a name. Include calldata, expected response, caller and address. Specify
`"status":"panic"` and expected panic data for a rejection. Calls share state
within one file. A new file starts from the same empty environment. See the
[BookManager generator](../../bench/contracts/clob_search.py) for a stateful
example. The default budget is 2^40 gas per call. Supply realistic budgets
as well if callers may run close to their limits.

* The search matches source expressions and function bodies. It tries fixed
  bit slices, packed field access and sums, power-of-two lookup, de Bruijn bit
  scans, bounded fixed-point multiplication, shared quotient and remainder,
  small loops, hash packing, inlining and gas placement. Some rules have only
  one supported source shape. Check name resolution, primitive integer types
  and any custom trait implementations before adopting an edit.
* `--gas-report FILE` takes an optional `hc gas --report` file. Function costs
  order the work within a rule family. The search uses fresh release executions
  for every decision. The profile may come from a different workload.
* The beam retains several distinct scores. A later edit can replace conflicting
  edits. The trial limit counts candidate builds, including failures. Neither
  the search nor its order guarantees a global minimum.
* A candidate needs the same ABI and entry selectors. Each call must match
  status, returned values, syscall counts and ordered effects, including host
  charges. Absolute gas balances may change. Unknown effect types fail closed.
  No measured call may get dearer. Repeated `--entry` options restrict the sum
  and worst-call gas used for ranking. Remaining ties prefer fewer stock
  bytecode words and fewer serialized Sierra felts. The default word cap is
  81,920. `--max-bytes` bounds the actual Sierra class file size.
* Keep independent cases for `--check`. Only the original and final selection
  run those cases. A regression withholds the proposed class. Inspect
  `withheld` and the selected digests, since a completed search can validly
  return the original. Execution or build failures may also stop the command.

The output directory must be new and outside the package. `plan.json` lists
sites and assumptions, `order.json` gives the schedule, and `trials.jsonl`
records parents, edits, patch digests, scores and rejections. `selection.json`
binds the chosen patch and class to per-call measurements. Read
`training_totals` and `check_totals` for separate per-entry summaries including
setup calls and expected panics, even when ranking just one method. `selected.patch`
applies at the package root. `selected.contract_class.json` is the resulting
Sierra class. A class change can affect the class hash, withdrawal thresholds,
out-of-gas behavior and interactions outside the supplied tests.

```sh
# Rebuild the recipe first and repeat on another workload.
hc explore contracts --class-name exchange_Book --scenario more-orders.json \
  --recipe search/selection.json --trials 1 -o replay

# First build the recipe, then omit one edit at a time from that same recipe.
hc explore contracts --class-name exchange_Book --scenario orders.json \
  --recipe search/selection.json --ablate --trials 40 -o contributions
```

Recipes identify edits by content. Replay reconstructs the edits from the
package and checks the patch digest. Changes elsewhere in the package or
toolchain can still affect the resulting class. Use the same source filters
and compare class digests for exact reproduction. For a recipe of N edits,
budget N + 1 builds for a complete omission study. With one more build
available, the search also tries removing all edits whose individual removal
improved or tied the original recipe score. It only tries that combination if
two or more qualify. These conditional savings can overlap.

### Optional Sierra verification

`--finish-sierra all` runs the checked contract optimizer on the best rebuilt
source class. A comma-separated rule list narrows that pass. It repacks the
result, runs `hc verify` against `source.contract_class.json`, checks entry
coverage and the class digest, and remeasures the result before selection.
The final validation still compares with the original package. This workflow
edits Cairo and Sierra only. The stock compiler supplies execution code.

The receipt in `sierra/verify.json` applies to the Sierra step under the
premises in the report. It does **not** prove the preceding source changes.
Review the patch, repeat your own Foundry tests and check any storage
compatibility and gas assumptions before considering deployment.

### Choosing the next entry point

In the [BookManager experiment](../../bench/contracts/CLOB_SEARCH.md), the
runner measured a 41.69% reduction on successful `take` calls. Those calls
accounted for only 3.77% of the remaining gas across the four trading methods.
The workload included a long FIFO queue with hundreds of claims. In the
separate Foundry sample, `cancel` took a much larger share.

| Share of remaining gas on successful trades | Runner | Foundry |
| --- | ---: | ---: |
| make | 38.71% | 40.15% |
| take | 3.77% | 16.81% |
| cancel | 8.66% | 29.36% |
| claim | 48.86% | 13.68% |

For another iteration across both samples, try `--entry make` with the saved
recipe. For a queue-heavy workload, add `--entry claim`. Include setup calls
and rejections in the scenarios to keep the per-call checks active. The
[recorded totals](../../bench/contracts/clob-explore.json) separate successful
trades from expected panics. Use your own call mix when prioritizing an entry.
