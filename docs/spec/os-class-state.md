# December compiled class commitments

The [state check](../../tools/os_class_state.py) resolves the four differing
[segment declarations](os-class-rebuild.md) at **every block boundary** of
the [last December Core update](os-binding.md). The class tree contained the
Blake2s hash of the unsegmented rebuild for each of the four classes. A positive
singleton vector produced a different hash in each case. Preserve the raw RPC
difference when comparing artifacts.

The other 150 Sierra classes matched the Blake2s candidates in the
[class identity inventory](os-class-identity.md), including the ten for
which the inventory treats `[0]` as absent segmentation. Together the 154
classes account for 34,788 reported RPC nodes. The 194 nodes with a Cairo 0
class are outside this class tree check.

## Evidence from the Core output

1. Start with the pinned Core state and block hashes at 20,216,428 and
   20,217,928. Recompute 1,500 [Starknet 0.14.4 block hashes][header], checking
   each height, parent, state root and claimed block hash through to the final
   Core value. Use the [sequencer's count packing and gas price order][api].
   This consumes the transaction, event, receipt and state diff commitments
   in the header. It does not reconstruct those commitments from the RPC traces.
2. Query `starknet_getStorageProof` for each of the 1,501 boundaries. Check the
   proof block hash and reconstruct the [global state root][state] from the
   contracts and classes roots using `STARKNET_STATE_V0`. The class root at all
   1,501 boundaries was
   `0x3d554794c75f3f804fc2214a05ae27836a03f8bb582ea5f161d2469709994d9`.
   The checker stops if this root changes.
3. Reuse class proofs from the final boundary under that common root. Rehash
   each binary node and compressed edge, consume all 251 key bits, require
   membership for every key and reject missing, repeated or unused nodes.
   Compare each leaf with `Poseidon(CONTRACT_CLASS_LEAF_V0, compiled_hash)`.
   Require one matching candidate, with the [OS's Blake2s version][compiled].
   No Poseidon compiled hash matched. Poseidon still hashes the class trie.
4. For the four singletons, rehash the Sierra with its original ABI string,
   run cairo-lang 2.22.0, compare body words and ordered entry tables and
   require an unsegmented rebuild. Test both compiled hash versions on both
   representations. The [offline sample](../../conformance/starknet-host/os-class-proof.json)
   includes the final header, subtree roots, 62 proof nodes and all 16 candidates
   for these four classes. The complete command also verifies the pinned
   inventory digest and regenerates the four alternative hash pairs.

## The four representations

| Sierra class prefix | Sierra version | RPC compiler field | Nodes | Matching compiled hash |
| --- | --- | --- | ---: | --- |
| `0x1c72693d` | 1.4.0 | 2.6.0 | 2 | `0x6f5986d8bc597a7b1814c260e2f68fb9ee93eac8ea1073411637d85109803f4` |
| `0x2286f9ed` | 1.3.0 | 2.6.0 | 7 | `0x3226af06a4ebe6d74973145a769f1822a093dd0df4a298728fd76c6406ce6e9` |
| `0x3a350cc2` | 1.3.0 | 2.6.0 | 14 | `0x3b001bf2e47ea2d99ce255b04df3dcc555752b4cecd59a2ab20b5144e0e4487` |
| `0x4247b4b4` | 1.3.0 | 2.7.0 | 3 | `0x3912d02fea1d41f18e012876fe56fe1c7438dd143842d99a392ae671d7526f8` |

The [upstream compiler][compiler] enables segment construction from Sierra
1.5.0. These Sierra versions predate that threshold. For a missing vector
the compiler hashes one leaf covering all words. A vector containing that same
word count denotes an internal node with a single child under the [OS bytecode
hash rules][hash]. The class hashes discriminate between those representations.
The RPC compiler field is metadata. These comparisons cannot identify the
exact binary that produced the historical artifact.

## Scope

These results depend on the pinned Core output, the hash implementations and
the usual commitment binding assumptions. They identify committed class data
at block boundaries. The class proofs do not show which instruction ran, which
segments the OS loaded or skipped, the class of an address midway through a
transaction, or the contents of missing reverted subtrees. In particular, 24
of the 26 disputed nodes were delegate calls. Their storage addresses cannot
select the executed class. A matching class still needs the
[inner execution evidence](os-replay.md), including the actual builtin lists,
frame and exits. The result leaves owner review open.

## Reproduction

Use the [pinned OS Python environment](os-assumptions.md), the
[December cache](os-corpus.md#reproduce-the-inventory) and the
[identity report](os-class-identity.md#reproduction). The offline tests can
run without network access. The two checks using the real hashes require the
OS environment. Set `os_python` to its Python executable.

```sh
"$os_python" -I tools/test_os_class_state.py
"$os_python" -I tools/os_class_state.py --cache "$cache" \
  --sierra "$cache/sierra" --identity "$cache/class-identity.json" \
  --oracle "$oracle" --proofs "$cache/proofs" --starknet "$url" \
  --report "$cache/class-state.json"
```

The original endpoint was `https://mainnet.nodes.starknet.org/rpc/v0_10`.
Omit `--starknet` after caching the proofs and choose a fresh report destination
or omit `--report`. Add `--rebuild-all` to recompile and compare the other 150
classes as well. The SHA-256 of the selected class mapping serialized with
`os_corpus.canonical` was
`e2d688129c41b4e74d62c0c6c6ad377b1da216889223464133b95bfa3399e11a`.

[header]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/block_hash.cairo
[api]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/block_hash/block_hash_calculator.rs
[state]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/state/commitment.cairo
[compiled]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/compiled_class.cairo
[compiler]: https://docs.rs/crate/cairo-lang-starknet-classes/2.22.0/source/src/casm_contract_class.rs
[hash]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/blake_compiled_class_hash.cairo
