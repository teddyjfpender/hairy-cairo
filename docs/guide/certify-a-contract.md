# Certify a contract

*Step 3 of [the path for a contract](README.md). Before: [certify your first program](first-program.md).*

You get a proof that the compiled code of your contract follows its Sierra, with a list of what the proof assumes. For many entry points
you can also ask for a proof about each call that ends, with its calldata, system calls, gas and result.

You do **not** get a proof about the Cairo source of the contract, about a whole transaction, that a call ends, or that the contract is
safe to deploy.

`hc certify` reads a *contract class*. That is the JSON file that Scarb, the Cairo package manager, writes for each contract.

## Build and check

This page uses a small vault, [examples/vault](examples/vault/src/lib.cairo). Run the commands from the root of the hairy-cairo checkout
or of the unpacked [download](download.md). The second one downloads Scarb 2.22.0 on the first run and names it for `hc`. Your own `scarb`
stays as it is.

```sh
export PATH="$PWD/build/bin:$PATH"
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
rm -rf build/guide/vault
mkdir -p build/guide
cp -R docs/guide/examples/vault build/guide/vault
cd build/guide/vault
"$HC_SCARB" --quiet build
```

Now check the class file that Scarb wrote:

```sh
hc certify target/dev/vault_Vault.contract_class.json --require finished-calls-listed
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm, finished-calls, finished-calls-listed
  The Cairo source is NOT covered.
  Input: target/dev/vault_Vault.contract_class.json (contract class)
  Versions: the class names Sierra 1.10.0 and compiler 2.22.0. The checks use the rules of
    Cairo 2.22.0.
  Class hash: 0x039e585994b2c15a2665655d74d46cda0ca8e625242cb63c43747861a2fa5293
...
  * finished-calls (calls that end), by finished-calls
      Take any call of the class, with any entry point, calldata, caller and gas, and any
      CASM run of it that ends and meets the assumptions. The Sierra program has a run with
      the same system calls in the same order, with the same gas, arguments and replies, and
      with the same result or panic.
      Entry points: external deposit, external share
...
  * external_system (7x), external: Starknet gives valid replies to system calls. Their
    effects are not checked.
...
  * Whether a call ends or succeeds, and what the network does with it: other contracts,
    messages from L1, limits, validation and the Starknet operating system.
...
```

The option `--require finished-calls-listed` asks for the claim about calls. Without it, the report has only
`sierra-to-casm`, which is about functions, and it lists fewer assumptions.

**For your own contract**, build it and give its file `target/dev/PACKAGE_CONTRACT.contract_class.json`. Two other inputs do not work:

- The project itself. `hc certify .` refuses a contract project, and the report says what to do.
- The file `src/lib.cairo`. `hc` can compile some contracts as a plain Cairo file, but that makes another program than the class, and
  Starknet does not run it. The report then says so at its end.

## What the result covers

| Question | Answer |
| --- | --- |
| Is the Cairo source covered? | No. A class does not contain it. |
| Which CASM was checked? | The one that hairy-cairo makes from the Sierra of the class. Two of our compilers must agree on it. |
| Is it the Sierra of my class? | `hc` and `hc-oracle` unpack it from the file, and both must get the same program. This is a comparison and not a proof, so you trust `hc` for the reading. The report lists it as `class`. |
| Is it the CASM that the network runs? | The network compiles the Sierra with its own compiler. The report has a hash that you can [compare with the network](#compare-the-compiled-class). |
| Which class is the report about? | The class hash and the digest of the file are at the top, and the digests of the programs that made the report are at the end. |
| Which calls does the proof cover, with their calldata and result? | Only calls that end, only with `--require finished-calls-listed` or `--require finished-calls`, and only for the entry points that the report lists under the claim. Each such call that meets the assumptions is a call of the Sierra program. |
| Are L1 handlers covered by `finished-calls`? | Not their calls. They get only the claim `sierra-to-casm`. |
| Does a call end, or succeed? | The claim `finished-calls` does not say. `hc certify` runs no call, so test your contract as before. |
| What about storage, events and calls to other contracts? | The compiled code makes the same system calls as the Sierra, in the same order. The proof takes the replies of Starknet as given. The report lists this as `external_system` and `class_replies`. |
| Does the network behave like the model? | We wrote the model of a call. Tests compare it with the official test runner on examples. Nothing compares it with a sequencer or with the Starknet operating system. |

Three stronger claims need more work, and most users can ignore them. `contract-entry` (one method) and `contract-class` (all entry points
together) need a [separate prover](../spec/metered-calls.md#require-a-call-proof), which is off by default. Without it the report says
`not available`. `typed` needs parameter and result types that the check supports.

### Check intermediate types

The claim `storage-safe` says that the values at each operation and at each return have the shapes that were checked, under a condition
about the gas that storage calls return. Some shapes are only a number of cells. It is off by default and needs the compiled class. [Its page](../reference/storage-safe.md) has the command and the exact scope.

## If only some entry points are covered

A larger contract often gets `finished-calls-listed` and not `finished-calls`. The text under the check
`finished-calls` then names each entry point that was refused, with the reason. A common one is a loop that reads
or writes storage. [Read a report](read-a-report.md#a-call-of-a-contract-was-refused) explains them. To fail unless every entry point
is covered, use the stronger name:

```sh
hc certify target/dev/vault_Vault.contract_class.json --require finished-calls | head -n 2
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm, finished-calls, finished-calls-listed
```

If the first line is `NOT CERTIFIED`, [Refusals](read-a-report.md#refusals) lists the reasons. A refusal often means that the checker has no
rule for an operation. It is not a sign of a fault in your contract. A certified contract still needs tests, a review and an audit.

## Compare the compiled class

The network runs a compiled class, which it makes from the Sierra with its own compiler. For each class hash its state has
one **compiled class hash**. The report has this hash for the code that was certified:

```sh
hc certify target/dev/vault_Vault.contract_class.json | grep -A 2 "Compiled class hash"
```

```text
  Compiled class hash of the certified code
    0x01a3a92ba1a62317b19eb14248d6e9f33fc40bab0a67c4ae2c5e615051466b17 (since Starknet 0.14.1)
    0x050ee48b89c0cf67e8b58b1a8de3d7b4ffb5a899f820024ec550ac5aa3e31e0f (before that)
```

To learn whether a deployed contract runs this code, compare two hashes with the network. Both must be equal:

1. The class hash at the address of the contract, from `starknet_getClassHashAt` or a block explorer.
2. The compiled class hash of that class. It is the field `compiled_class_hash` of the transaction that declared the class. For
   a class that was declared before Starknet 0.14.1 it is the second one in the report, which uses Poseidon in place of
   Blake2s.

`hc` does not ask the network. If you take the hashes from a node, you trust that node.

The hashes come from the official library. It compiles the class too, and the report has the hashes only if this gives the
certified bytecode and entry points. This is a comparison and not a proof.

You can also compare a file. Scarb writes one with `casm = true` for the target in `Scarb.toml`, and a node gives one for a
deployed class (`starknet_getCompiledCasm`). Here `hc-oracle` makes it with the official library:

```sh
hc-oracle class-casm target/dev/vault_Vault.contract_class.json -o compiled.json
hc certify target/dev/vault_Vault.contract_class.json --casm compiled.json | grep -A 2 "accepted: compiled-class"
cd ../../..
```

```text
  accepted: compiled-class
      compiled.json has the certified bytecode, entry points and segment lengths. Its hints
      and compiler version were not compared. No class hash covers them, and the claim holds
```

For `contract-entry` or `contract-class`, the [metered comparison](../certify.md#the-claim-contract-class)
also checks structured hints and the compiler version. It ignores the legacy `pythonic_hints` rendering.

## Refuse replies from outside

The option `--reject-external` refuses a program whose proof relies on replies from outside, such as those of Starknet. Every contract
that reads or writes storage relies on them. So the option helps for libraries, and hardly for contracts.

Next: [make the contract cheaper](optimize.md), and check the new class against this one.
