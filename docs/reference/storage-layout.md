# Match storage fields to a class

Use this tool to check the names and keys in a call plan. Start from one
Scarb package and the Sierra and compiled class files you want to use.
From the Hairy-Cairo checkout, after `make setup rs runners`, run

<!-- not run: it names a file of yours -->
```sh
python3 -I tools/storage_layout.py "$PACKAGE/Scarb.toml" \
  --class "$CLASS" --casm "$CASM" >layout.json
```

The tool takes a private copy and runs Scarb offline. The supplied files
must match the fresh build byte for byte. Omit both file options to inspect
a build before selecting its artifacts. To check a saved record, repeat
the command with `--check layout.json` and write the result elsewhere.
The entire record must match, including any call inputs and tool binaries.

## Single-package scope

Use the manifest shape in the [runnable test](../../tools/test_storage_layout.py).
The package must use edition `2024_07`, only Starknet `2.22.0`, and one
Starknet contract target with `casm = true`. Supply a single `src/lib.cairo`
containing one contract, one plain storage struct, and simple Starknet
imports. The tool accepts direct `felt252`, `u32`, `u128`, `u256`, `bool`
and `ContractAddress` fields. It rejects aliases, macros, custom types,
packing and user-defined implementations. The supported maps are

| Key | Value |
| --- | --- |
| `ContractAddress` or `(ContractAddress,ContractAddress)` | `u256` |
| `u32` | `felt252` |
| `felt252` | `bool` or `u32` |

Use decimal map keys without signs or leading zeros. A `u32` is below
2^32, a `ContractAddress` below 2^251, and a `felt252` below the Cairo
prime. A numeric key that fits several types still uses the declared type.

The output format is `hc-storage-layout/v1`.

- `package` names the contract and records the SHA-256 of each source file,
  including the lockfile that Scarb used. `source_sha256` covers this digest
  table as compact JSON with sorted keys. `toolchain` identifies the binaries.
- `identity` gives the Sierra `class_hash` and the two file digests
  `sierra_class_sha256` and `compiled_class_sha256`. The oracle must produce
  the same CASM JSON when it recompiles the class.
- `fields` records each declaration, its path, type, width in cells and
  `base_key`. Scarb supplies the expansion. The tool checks types and selectors
  in both generated storage traits. The trusted oracle resolves the selectors.
- `slots` gives the ordered keys at each selected path. A `u256` uses its low
  limb first and its high limb at the next key. A map's declared base key is
  the starting selector. Use `--key balances:11 --key allowances:11:22` or
  `--key by_index:0 --key active:11` for the corresponding declarations.
  The oracle applies the default Pedersen path in
  key order and reduces to a storage address at the end. The tool refuses
  overlapping cells among the selected paths.

## Check the actual operations

Add `--calls calls.json` to run the stock program. This example uses the
`Sizes` test contract. Its `size` field holds the unsigned integer with low
limb 4 and high limb 1.

```json
{"calls":[
  {"name":"constructor","address":12345,"caller":11,
   "calldata":[4,1],"expect":[],
   "storage":[["write","size","340282366920938463463374607431768211460"]]},
  {"name":"read_size","address":12345,"caller":11,
   "calldata":[],"expect":[4,1],
   "storage":[["read","size","340282366920938463463374607431768211460"]]}
]}
```

For each call give every read and write in order, including repeated ones.
For map entries use the same paths as in `--key`. Supply ABI words in
`calldata` and `expect`, and one whole integer per storage operation. Quote
wide values as decimal strings. Use 0 or 1 for a Boolean. The output uses
decimal strings for keys, addresses and values.

`observations` is null without a run. With a run, the tool checks the
selected entry, caller and address reported by the runner, successful
results, and every domain-zero read and write against the derived keys
and limb values. It accepts one contract address, empty initial storage
and successful calls only. It does not check event data or caller
authentication. It does not infer how the class behaves on other inputs.

The layout relies on Scarb, the pinned compiler, their default storage
rules and the local VM when used. It establishes neither compiler
correctness nor deployment identity. Check the class translation and
application properties separately.

## Review a multisig rotation

Use the separate `oz-multisig` profile for the OpenZeppelin Cairo Contracts
4.0.1 `MultisigAccountUpgradeable` preset. Set `OZ_ROOT` to a pristine
`OpenZeppelin/cairo-contracts` checkout at
`bba6a71b15b2cd9b9a215b145aa49af8a6043a45` from the
[source manifest](../../bench/ecosystem/sources.json). The local Scarb cache
must already contain the locked dependencies. Set `SCARB_CACHE` to use a
particular trusted cache.

<!-- not run: it names a file of yours -->
```sh
python3 -I tools/storage_layout.py "$OZ_ROOT/Scarb.toml" \
  --profile oz-multisig >registry.json
python3 -I tools/storage_layout.py "$OZ_ROOT/Scarb.toml" \
  --profile oz-multisig --check registry.json >checked.json
```

The [profile](../../tools/oz_multisig.py) checks the entire source tree
apart from top-level Git metadata and build output. On a private copy it
changes the experimental libfunc list to audited and verifies that tree
too. Scarb builds release Sierra. The oracle compiles CASM. Both files
and the Sierra class hash must match their recorded identities. Supply
`--class` and `--casm` together to require the same files. This profile
fixes the inputs and refuses `--key` and `--calls`.

The output is `hc-oz-multisig/v1`. Check `identity`, `fields` and `slots`
before using `observations.calls`. The [history](../../tools/registry_history.py)
starts from empty storage. It checks the caller, address, entry, return or
panic, ordered storage operations, context requests and events. Each
`post` gives the committed registry after that call. In this run

* A change requested by caller 11 panics. A later self-call reduces the quorum.
* The account adds a signer, removes another by moving the last entry,
  then replaces the signer at index zero. The initial and replaced
  `SignersInfo` values are both 8589934595. The signer lists differ.
* Each snapshot checks all selected indices, membership bits, reverse
  indices and both SRC5 registrations. Index zero alone cannot distinguish
  an absent key from the first signer.

The mapping relies on the reviewed `#[substorage(v0)]` declarations and
`SignersInfo` packing in this exact source. The one-cell value is the
signer count plus 2^32 times the quorum. The
[test](../../tools/test_oz_multisig.py) checks the recorded projection and
mutations. Add `--manifest "$OZ_ROOT/Scarb.toml"` to its normal
`--oracle rs/target/release/hc-oracle` arguments to run the full comparison.
The result depends on trusted local tools and the stock runner. It proves
no compiler theorem, account authorization, deployment, migration or
behavior for other keys or calls.
