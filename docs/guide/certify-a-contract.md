# Certify a contract

`hc certify` checks a *contract class*. That is the JSON file that Scarb, the Cairo package manager,
writes for each contract. This page builds a small counter contract and checks it.

What you get: a proof that the compiled code follows the Sierra that `hc` reads from the class. You trust `hc`
for the reading. A second program reads the class too, and a difference is an error. What you do not get: a proof
about the Cairo source of the contract, about a whole transaction, or that the contract is safe to deploy.

See [metered call evidence](../spec/metered-calls.md) for the required whole-class check, exact scope and replay commands.

## Prepare

Run these commands from the root of the hairy-cairo checkout. The last one downloads Scarb 2.22.0 on the
first run and names it for `hc`. Your own `scarb` stays as it is.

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
  Claims: sierra-to-casm
  The Cairo source is NOT covered.
  Input: target/dev/counter_Counter.contract_class.json (contract class)
  Versions: the class names Sierra 1.10.0 and compiler 2.22.0. The checks use the rules of
    Cairo 2.22.0.
  Class hash: 0x051c44a73a54b0e7013f849aefb804ca41b47ec77979c69c685b53be683c79fe
...
  * class: hc reads the Sierra program and the entry points from the class file correctly.
    hc-oracle reads the file too, and this run stops if the two differ. The checker sees
    only the result.
...
  * external_system (3x), external: Starknet gives valid replies to system calls. Their
    effects are not checked.
...
  not available    contract-class
      this build has no check for contract classes
...
  * The rules of a Starknet call. The claims are about functions, not about calls.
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
| What about storage, events and calls to other contracts? | The proof takes the replies of Starknet as given. The report lists this as `external_system`. |
| Is a whole call covered, with its calldata and result? | Only with the [opt-in metered prover](../spec/metered-calls.md#require-a-call-proof). Require `contract-entry` for one method or `contract-class` for all entries together. |
| Is the Cairo source covered? | No. A class does not contain it. |
| Can I get `typed` for a contract? | The deterministic check needs supported parameter and result shapes. A separate conditional check may establish safety. |

### Check intermediate types

Run `hc certify "$CLASS" --casm "$COMPILED" --require storage-safe --json` on
the original metered pair. This claim is off by default and conflicts with
`--reject-external`. A class can omit debug names. The checker retains
numeric identifiers and checks type arguments and every reachable table row
for every function, including helper functions. Unsupported layouts or
operations can still block the check.

Look for `sierra-casm-storage-safe` and the `hc-check/storage-safe/v1` receipt.
Its `entries` list contains every function ID and entry statement. In
`units[].entry_points`, match the selector and kind to that pair. Check the
class digest in `sha256`, the compiled file digest in `compiled-class` and the
five digests in `backend`. The comparison covers the bytecode and selector,
offset and builtin lists. It rejects repeated selectors within a kind.
It does not compare hints or segment lengths.

The result uses `AutomaticSafe.soundUnder` and `AutomaticSafe.machineUnder`.
Every function has at least one admissible input. For any such input and a
heap meeting the gas condition below, no Sierra invocation is ill-typed and
every return has the checked shapes. Admissibility alone gives no execution.
An admissible input has the parameter shapes in `AutomaticSafe.Admissible`,
including an initial gas counter at most 2^127. Some shapes, including System
and array pointers, check cell count only. The check leaves pointed-to data
and the meaning of storage open.

* To discharge `external_storage_gas`, start at the function entry with the
  actual arguments. Follow every finite Sierra prefix, including calls into
  helpers and continuations after they return. At each StorageRead and
  StorageWrite, use the gas, System pointer and arguments at that invocation.
  For every address allowed by `SystemCall.Address`, every matching reply
  must return at most the request gas, including on failure. This covers
  field-pointer wraparound. A selector literal elsewhere in code imposes no
  condition by itself. A single host log may omit permitted paths.
* The CASM result assumes `Automatic.Run` for the same memory, code, entry,
  arguments, call frame and terminating trace, including the range-check
  records, address bounds and builtin conditions of the backend receipt.
  The checker compares metered metadata against its local charge solution.
  The ordinary allocation and external system conditions still apply.
* There is no claim that execution starts, terminates, is unique up to
  allocation or follows a source program. A successful comparison leaves
  network identity and the host's dispatch behavior open.

The `storage-safe` group of `tools/test_certify.py` builds the
[storage example](../../tools/test_storage_layout.py). Its constructor and
`read_size` are checked together with six helpers. Without the extra rule
the same program loses its gas bound at statement 121. The test also tries
a changed type, cost, entry offset, duplicated selector and missing
intermediate certificate output.

[The Lean example](../../tools/check_storage_gas.lean) establishes the
condition for the helper at statement 203 on a concrete heap. Its two
StorageRead replies reduce gas from 50000 to 49000 to 48000. After
`redeposit_gas`, `machineUnder` gives a typed return with 50080 gas and the
two stored limbs 4 and 1 on the stack. Changing the second reply to 49001
and updating the stack still gives a valid CASM trace. Lean proves that this
second heap violates the condition. These examples concern one helper with
specific arguments and supplied storage contents.

### Compare the compiled class

Scarb can write the compiled class too, with `casm = true` for the target in `Scarb.toml`. It is the kind of file that the
network runs. Compare it with the code that was certified:

```sh
hc-oracle class-casm target/dev/counter_Counter.contract_class.json -o compiled.json
hc certify target/dev/counter_Counter.contract_class.json --casm compiled.json | grep -A 2 '^  accepted .*compiled-class$'
```

```text
  accepted         compiled-class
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

## If it is not certified

[Read a report](read-a-report.md#refusals) lists the reasons. A refusal often means that the checker has no
rule for an operation. It is not a sign of a fault in your contract. A certified contract still needs tests, a
review and an audit.
