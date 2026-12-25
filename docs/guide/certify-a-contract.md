# Certify a contract

`hc certify` checks a *contract class*. That is the JSON file that Scarb, the Cairo package manager,
writes for each contract. This page builds a small counter contract and checks it.

What you get: a proof that the compiled code follows the Sierra that `hc` reads from the class. For many entry points
this includes whole calls, with the calldata, the system calls, the gas and the result. You trust `hc`
for the reading. A second program reads the class too, and a difference is an error. What you do not get: a proof
about the Cairo source of the contract, about a whole transaction, or that the contract is safe to deploy.

## Prepare

Run these commands from the root of the hairy-cairo checkout or of the unpacked [download](download.md). The
second one downloads Scarb 2.22.0 on the first run and names it for `hc`. Your own `scarb` stays as it is.

```sh
export PATH="$PWD/build/bin:$PATH"
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
mkdir -p build/guide
cp -R docs/guide/examples/counter build/guide/counter
cd build/guide/counter
```

The contract is in [examples/counter](examples/counter/src/lib.cairo). Its target in
[Scarb.toml](examples/counter/Scarb.toml) is `starknet-contract`.

## Build and check

```sh
"$HC_SCARB" --quiet build
hc certify target/dev/counter_Counter.contract_class.json
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm, contract-class, contract-entry-points
  The Cairo source is NOT covered.
  Input: target/dev/counter_Counter.contract_class.json (contract class)
  Versions: the class names Sierra 1.10.0 and compiler 2.22.0. The checks use the rules of
    Cairo 2.22.0.
  Class hash: 0x051c44a73a54b0e7013f849aefb804ca41b47ec77979c69c685b53be683c79fe
...
  * contract-class (whole call), by contract-class
      Take any call of the class, with any entry point, calldata, caller and gas, and any
      CASM run of it that ends and meets the assumptions. The Sierra program has a run with
      the same system calls in the same order, with the same gas, arguments and replies, and
      with the same result or panic.
      Entry points: external __wrapper__Counter__get, external __wrapper__Counter__increase
...
  * class: hc reads the Sierra program and the entry points from the class file correctly.
    hc-oracle reads the file too, and this run stops if the two differ. The checker sees
    only the result.
...
  * external_system (3x), external: Starknet gives valid replies to system calls. Their
    effects are not checked.
...
  accepted         contract-class
...
  * Whether a call ends or succeeds, and what the network does with it: other contracts,
    messages from L1, limits, validation and the Starknet operating system.
...
```

Give the class file, not the project. A contract project is refused, and the report says what to do:

```sh
hc certify . ; echo "exit code $?"
```

```text
NOT CERTIFIED
...
  Refused at Scarb project: OBL-PROJECT-PLUGIN: unsupported Scarb plugins in
      counter.starknet-contract.counter
      This command compiles library targets without plugins. For a Starknet contract, build
      it with Scarb and give the .contract_class.json file to this command.
...
exit code 1
```

## What the result covers

| Question | Answer |
| --- | --- |
| Which CASM was checked? | The one that hairy-cairo makes from the Sierra of the class. Two of our compilers must agree on it. |
| Is it the Sierra of my class? | `hc` and `hc-oracle` unpack it from the file, and both must get the same program. This is a comparison and not a proof. The report lists it as `class`. |
| Is it the CASM that the network runs? | The network compiles the Sierra with its own compiler. [Compare the two](#compare-the-compiled-class) with `--casm`. |
| Which class is the report about? | The class hash and the digest of the file are at the top, and the digests of the programs that made the report are at the end. |
| Is a whole call covered, with its calldata and result? | Yes, for the entry points under the claim `contract-class` or `contract-entry-points`. Every call that ends, and meets the assumptions, is a call of the Sierra program. |
| Does a call end, or succeed? | The report does not say. `hc certify` runs no call, so test your contract as before. |
| What about storage, events and calls to other contracts? | The compiled code makes the same system calls as the Sierra, in the same order. The proof takes the replies of Starknet as given. The report lists this as `external_system` and `class_replies`. |
| Are L1 handlers covered? | Not as whole calls. They get only the claim `sierra-to-casm`. |
| Does the network behave like the model? | We wrote the model of a call. Tests compare it with the official test runner on examples. Nothing compares it with a sequencer or with the Starknet operating system. |
| Is the Cairo source covered? | No. A class does not contain it. |
| Can I get `typed` for a contract? | Not today. These checks need names that a class does not have. They refuse with `OBL-SIERRA-FORMAT`. |

### Compare the compiled class

Scarb can write the compiled class too, with `casm = true` for the target in `Scarb.toml`. It is the kind of file that the
network runs. Compare it with the code that was certified:

```sh
hc-oracle class-casm target/dev/counter_Counter.contract_class.json -o compiled.json
hc certify target/dev/counter_Counter.contract_class.json --casm compiled.json | grep -A 2 compiled-class
```

```text
  accepted: compiled-class
      compiled.json has the certified bytecode and entry points. Its hints were not
      compared, and the claim holds for any hints.
```

Here `hc-oracle` makes the file with the official library, because the example leaves out `casm = true`. For a class that is
already deployed, use the compiled class that you got from a node.

### Refuse replies from outside

To refuse a contract that relies on replies from outside, add `--reject-external`:

```sh
hc certify target/dev/counter_Counter.contract_class.json --reject-external | head -n 3
```

```text
NOT CERTIFIED
  target/dev/counter_Counter.contract_class.json: --reject-external refuses the assumption
  external_system
```

Every contract that reads or writes storage relies on them. So this option helps for libraries, and
hardly for contracts.

## If only some entry points are covered

A larger contract often gets `contract-entry-points` and not `contract-class`. The text under the check
`contract-class` then names each entry point that was refused, with the reason. A common one is a loop that reads
or writes storage. [Read a report](read-a-report.md#a-call-of-a-contract-was-refused) explains them. To require whole
calls for every entry point, for example in CI:

```sh
hc certify target/dev/counter_Counter.contract_class.json --require contract-class | head -n 2
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm, contract-class, contract-entry-points
```

## If it is not certified

[Read a report](read-a-report.md#refusals) lists the reasons. A refusal often means that the checker has no
rule for an operation. It is not a sign of a fault in your contract. A certified contract still needs tests, a
review and an audit.
