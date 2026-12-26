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

## Scope

Use the manifest shape in the [runnable test](../../tools/test_storage_layout.py).
The package must use edition `2024_07`, only Starknet `2.22.0`, and one
Starknet contract target with `casm = true`. Supply a single `src/lib.cairo`
containing one contract, one plain storage struct, and simple Starknet
imports. The tool accepts direct `felt252`, `u128`, `u256`, `bool` and
`ContractAddress` fields. It also accepts `u256` maps with a
`ContractAddress` key or a pair of those addresses. It rejects aliases,
macros, custom types, packing and user-defined implementations.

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
  the starting selector. Use `--key balances:11 --key allowances:11:22` to
  resolve those entries. The oracle applies the default Pedersen path in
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
