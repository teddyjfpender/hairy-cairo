# Look for a cheaper class

*Step 4 of [the path for a contract](README.md). Before: [certify a contract](certify-a-contract.md).*

You find out if the optimizer can make a cheaper class from your contract, without a change of the source. If it can, you get a second
class file. `hc certify` then checks its compiled code against the class that you started from: the same calls to Starknet, the same
result and never more gas, up to the point where the old class runs out of gas. That is proved [under assumptions](../assumptions.md#original) which the report names. **How much you save depends on the contract, and
often it is nothing.** See [what to expect](#what-to-expect).

`hc optimize` has three modes, and you have to choose one:

| Your program | Option | What can get cheaper |
| --- | --- | --- |
| A Starknet contract | `--contract` | Gas. The [rest of this page](#contracts-and-never-dearer) is about it. |
| A program that you run and prove yourself, compiled without gas | `--no-gas` | Steps of the virtual machine. See [off-chain programs](optimize-off-chain.md). |
| The same, compiled with gas | `--preserve-gas` | Steps, and the gas stays as it is. See [the same page](optimize-off-chain.md#a-program-that-keeps-its-gas). |

**Use it only on projects whose build you would run.** For a Scarb project, `hc optimize` and `hc verify` start Scarb, and that
[can start programs](../reference/conventions.md#projects-from-somebody-else) that the project names.

## <a id="contracts-and-never-dearer"></a>Optimize the class

The [example](examples/vault/src/lib.cairo) is the small vault of the last page. It takes a fee with a division by a constant, and it
reads and writes the balance of the same caller. Run these commands from the root of the hairy-cairo checkout or of the
unpacked [download](download.md). They start again with a fresh copy:

```sh
export PATH="$PWD/build/bin:$PATH"
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
rm -rf build/guide/vault
mkdir -p build/guide
cp -R docs/guide/examples/vault build/guide/vault
cd build/guide/vault
"$HC_SCARB" --quiet build
```

Two commands make the new class. The first one works on the Sierra, because the network compiles that. The second one puts the
new Sierra into a class with the same interface:

<!-- needs: hc optimize --contract -->
```sh
hc optimize target/dev/vault_Vault.contract_class.json --contract -o cheaper > /dev/null 2>&1
hc-oracle class-repack target/dev/vault_Vault.contract_class.json cheaper/program.sierra.json \
  --pass-gas --compute -o cheaper.contract_class.json
```

The directory `cheaper` is the *bundle*: the new program and the evidence for each change. `cheaper.contract_class.json` is the file
that you could declare. `hc optimize` replaces nothing, so remove `cheaper` before you run it again.

For your own contract, use the `*.contract_class.json` that your build wrote into `target`. The class can come from an older Scarb if
that has Sierra 1.5 or newer (`scarb --version` shows it). `hc optimize` refuses an older one, because the network compiles it with
other settings. The new class keeps the version of the old one, so the network compiles both by the same rules. If the optimizer used
an operation that the older version does not have, `class-repack` refuses, and you need a class from a newer Scarb.

## Verify it

Check the new class against the class that **you** chose. `hc verify` runs no optimizer and trusts none:

<!-- needs: hc verify --class -->
```sh
hc verify cheaper --against target/dev/vault_Vault.contract_class.json --contract \
  --class cheaper.contract_class.json
```

```text
hc verify: cheaper passes, optimized
  proved     in the meaning of Sierra, 2 entry points with the same results and requests and never more gas, until the old program runs out of gas
  estimated  111482 -> 100208 gas: each charge times an estimate of how often it runs. This ranks versions and predicts no call
  compared   1381 -> 1366 words of CASM, 874 -> 938 Sierra statements
  compared   cheaper.contract_class.json is the original class with this program: the program, the entry points, the ABI and the versions are equal
  reported   class hash 0x07ce07b6d7c385cfdde17c51292f76b3161b486283e9f84614ca79be62bd27db
  rules      divisions 1, narrow 1, refund 1, reuse 1
next: measure your own calls with `hc gas diff DIR --run --replace CONTRACT=FILE`, because the gas here is an estimate
```

- `proved` is the verdict of the checker for these entry points, and says where it stops. If you give Cairo source in place of a class,
  a line `unknown` names the entry points that it leaves out, because they need a builtin before they first withdraw gas.
- `estimated` is not a measurement.
- For a script, `--json` prints the same as JSON. [The reference](../reference/optimizer.md#the-json-report-for-a-contract) explains the fields.
- `compared` names the class file. **Always give `--class`.** Without it the verdict is about the bundle only, and a class that somebody
  gave you could have another program in it. The command fails and names the difference if the program, the ABI, an entry point or the
  function behind a selector is another one.

`hc verify` compares two Sierra programs. Now check the compiled code of the new class against the Sierra of the old one:

```sh
hc certify cheaper.contract_class.json --original target/dev/vault_Vault.contract_class.json \
  --require optimized-to-original --report cheaper.json | grep -e CERTIFIED -e Claims -e NOT
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm, optimized-to-original
  The Cairo source is NOT covered.
```

The claim `optimized-to-original` is the promise [below](#what-the-promise-says), for the machine code. **It is about your two files,
and not about a contract at an address.** Before you replace a contract, compare the
[compiled class hash](certify-a-contract.md#compare-the-compiled-class) in the report with the one on the network. [What is
missing](../spec/25-improvement.md#what-is-missing-for-a-deployed-contract) lists what the claim leaves open even then.

The report lists the entry points at the end. `open_types 1x` under one of them means: it can reach one statement at which the claim
[assumes a type](../assumptions.md#original). Typical ones are the length of an array and the data about the current call. In [our
measurement](../spec/25-improvement.md#entry-points) no public class had another kind.

**The new class can lose the claim `finished-calls`.** Here it keeps only [`finished-calls-listed`](read-a-report.md#a-call-of-a-contract-was-refused),
if you ask for it with `--require`. The optimizer replaced a division by an operation that the check of calls that end does not know yet.

Do not leave out one of the two commands. They answer different questions:

| Command | What it answers | What it does not know |
| --- | --- | --- |
| `hc verify cheaper --against OLD --contract --class NEW` | Is `NEW` the old class with the verified, never dearer program? | The CASM |
| `hc certify NEW --original OLD` | Does the CASM of `NEW` do what the Sierra of `OLD` does, for no more gas? | What happens after `OLD` has run out of gas. The use of builtins and the ABI. |
| `hc certify NEW` | Does the CASM follow the Sierra of `NEW`? | The old contract. **It also accepts a class with other behaviour.** |
| [`hc same OLD NEW`](../same.md) | Does each entry point behave as before? It needs nothing from the optimizer. | Gas, and entry points that it cannot decide. Here it cannot decide `share`, because of the new arithmetic. |

## Measure what you save

If your package has tests with Starknet Foundry, run them with the new class. This is the only number on this page that is measured
and not a limit or an estimate:

<!-- not run: it names a file of yours -->
```sh
hc gas diff path/to/package --run --replace Vault=cheaper.contract_class.json
```

It prints the old and the new gas of [each call in your tests](../gas.md#another-class-of-the-same-source), and a test that fails with
the new class. Without tests, compare the [upper limits](../bound.md) of the entry points:

```sh
hc bound cheaper.contract_class.json --compare target/dev/vault_Vault.contract_class.json | grep -A 3 "^compared"
cd ../../..
```

```text
compared: the limits of cheaper.contract_class.json (new) with those of target/dev/vault_Vault.contract_class.json (old)
            old           new       change  entry point
        386 210       380 650       -5 560  deposit
         27 190        17 320       -9 870  share
```

A limit is for the dearest call, so another call can save less, or nothing.

### What to expect

On contracts that we did not use to tune the optimizer, the typical successful call saved **nothing or very little**.
Large savings came from a few contracts with much wide arithmetic. The code usually gets longer, in the worst case that
we saw by more than a tenth. So measure your own calls, and compare the size with the limit of the network.
[The results](../spec/28-results.md) have the numbers.

### When nothing changes

The report says `unchanged`, and the exit code is 0. That is normal, and you have nothing new to declare. The optimizer knows a limited set of patterns, and your program may
not have one of them. With `--require-rewrite` the command fails with exit code 1 instead.

## What the promise says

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

## More that you can do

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

### Entry points as one tree

For the calls of a token, one more tool saves more than `hc optimize`. It opens all calls of an entry point and removes the
work that is done twice or only passes results along:

<!-- not run: it names a file of yours -->
```sh
python3 -I tools/unfold_class.py "$(command -v hc-oracle)" "$(command -v hc-check)" "$(command -v hc-opt)" \
  OLD.contract_class.json -o NEW.contract_class.json
hc certify NEW.contract_class.json --original OLD.contract_class.json --require optimized-to-original
```

The report of the first command says which functions changed and why the others did not. **The last command is the check**,
as above. We ran it on four unfolded classes, a token, an account, an ERC721 and a multisig, and it certified all four.

The code gets much longer. For the token the CASM grows from 8,604 to 30,592 words and the Sierra from 3,402 to 18,917 felts, so look at `words` in the report and at the price of a declaration.
`--words` sets a limit. With `--words 20000` the token has 15,200 words: `transfer` is still unfolded, and only
`transfer_from` and its second name `transferFrom` go back.

Two kinds of entry points do not change: those with a loop, and those that the checker refuses. The second kind has ordinary calls too, such as `transfer_from` of an ERC721.

Use this tool or `hc optimize`, and not both. For the token we tried both orders, and `hc certify` refused both results
against the original. The combination saved little more. [The measurements](../spec/25-improvement.md#257-what-is-left-in-a-token-call) are in chapter 25.

### Keep a property that you proved

If you proved a property of the original contract in Lean, it can hold for the optimized class without a new proof. This depends on
the property. Exact amounts of gas, for example, do not carry over. [Keep a property after the optimizer](keep-a-property.md) has the
theorems, the conditions and what you have to bring.

Next: [use it in CI](ci.md), so that a change cannot lose a claim without notice.
