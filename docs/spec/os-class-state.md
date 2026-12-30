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
   in the header. The [block commitment check](os-block-commitments.md)
   recomputes them separately.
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
5. The full `--rebuild-all` run recompiled all 154 classes. After retaining
   the four raw discrepancies in the report, all bodies and ordered entry
   tables matched the state-selected representations.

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
The RPC compiler field is metadata.

## Rebuilding with the two historical compiler releases

We also ran the two compiler versions named in the four RPC responses
against every class in the sample with one of those version fields. The
corresponding Linux compiler gave the state-selected body words, segment
boundaries, ordered entries and compiled hash in all ten cases.
These account for 5,588 reported call nodes, 2,588 with version 2.6.0 and
3,000 with version 2.7.0. Each disputed class produced a single leaf under
its corresponding historical compiler. The other six retained their positive
segment lists.
A version match and identical class data still leave the exact producer
binary and execution memory unknown.

| `starknet-sierra-compile` version | Classes | Singletons resolved | Distribution | Distribution ZIP SHA-256 |
| --- | ---: | ---: | --- | --- |
| 2.6.0 | 7 | 3 | [cairo-lang 0.13.1](https://pypi.org/project/cairo-lang/0.13.1/#files) | `c7b5b732af1102af7da5a3e042632f92b49450ddfb08239945faf01c8c3a9da6` |
| 2.7.0 | 3 | 1 | [cairo-lang 0.13.2](https://pypi.org/project/cairo-lang/0.13.2/#files) | `46cc20f0053ef863263940fa9f86f52a29e9a7269dea45c3cbde4223e1c2e2e0` |

Use reviewed copies of `starknet-sierra-compile` from
`starkware/starknet/compiler/v1/sierra-compiler-major-1/bin` under each
distribution's top-level directory. Keep the files executable in a
separate directory, naming them `starknet-sierra-compile-2.6.0` and
`starknet-sierra-compile-2.7.0`. Add `--archived-compilers "$directory"`
to the reproduction command. The checker pins each executable's own SHA-256
in `ARCHIVED` before invoking it, checks its reported version and includes
per-key results under `historical`. It does not install either distribution.

## Contract addresses and legacy classes

The optional `--addresses` pass asks for the union of direct-call addresses
on both sides of each boundary. It checks compressed Pedersen paths in the
contracts tree, rehashing each leaf from the class hash, storage root, nonce
and version zero. The 1,600 multiproofs cover 18,915 distinct
height and address pairs. A missing address needs a diverging edge and empty
leaf data. A missing proof node fails the check.

We verified the boundary proofs for 34,777 reported direct calls, covering
1,096 distinct addresses across 12,116 block and address pairs. The proofs
for 133 new addresses establish absence before the block and matching
class hashes afterwards. Their 169 reported nodes include 133 constructors.
An address already present must have its reported class hash at **both**
boundaries.

| Class family | Both boundaries match | Absent before, matches after | Delegate nodes excluded from address comparison |
| --- | ---: | ---: | ---: |
| Sierra | 34,446 | 169 | 173 |
| Cairo 0 | 162 | 0 | 32 |

The [offline fixture](../../conformance/starknet-host/os-class-proof.json)
also contains the 22-node contract proof under the final header for address
`0x5a5c8a33c15953584898abb0a1b31c1c0fd46a395f0d3dcb32116558fc9992`.
It selects the first disputed class. The two direct calls at that address
were reported in block 20,216,548. The full pass checks those boundaries
separately.

All 11 legacy class hashes were recomputed from the response bodies with
the [Cairo 0 class format][legacy]. The [hinted hash][hinted] uses
Cairo's historical program serialization, including numeric ordering of
hint keys, pre-0.10 tuple formatting and the original ABI data. The verifier
hashes the entry tables, builtin list and words in their original order.
These classes have no Sierra or compiled class hash in the classes tree.
The checker never executes their hints.

## Modular declarations remain outside the finished-call claims

The selected CASM tables contain five external entries naming both
`add_mod` and `mul_mod`. Two entries account for all 23 reported direct
calls with those slots. None of the other three entries was reported.

| Class prefix | Word offset | RPC nodes | Ordered builtin list |
| --- | ---: | ---: | --- |
| `0x173b0607` | 7,127 | 1 | `range_check, range_check96, add_mod, mul_mod` |
| `0x6d56db97` | 449 | 22 | `range_check, bitwise, range_check96, add_mod, mul_mod` |
| `0x6d56db97` | 200, 689, 905 | 0 | `range_check, bitwise, range_check96, add_mod, mul_mod` |

The report's `modular` array identifies each full key, selector, offset,
builtin list and reported node by block and zero-based index in the
corpus traversal. A committed declaration does not show that a batch
was used. The [separate modular obligations](os-assumptions.md#why-addmod-and-mulmod-stay-excluded)
still cover the referenced memory, arithmetic relations and agreement
with the deployed constraints.

A [strict rebuild](os-class-rebuild.md#strict-compilation-and-finished-calls)
of both classes produced metered receipts and the same body words. Neither
passed the whole-class finished-call check. The first class has L1 handlers,
which that check excludes. The second was refused on control flow
(`HOST-CLASS: control flow`). To reproduce both refusals, run the strict
`--require-finished` command with two `--class-hash` options in place of
`--smallest`, using these identifiers from the report.

```text
0x173b0607daaec6f41b2daf8ad9894125af2c0df232944d1d81115373f128ad2
0x6d56db9771759b984ccac52e737641c9d670b10787d1835cbd6bc6f860ce72e
```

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
run without network access. The checks using the real hashes require the
OS environment. Set `os_python` to its Python executable.

```sh
"$os_python" -I tools/test_os_class_state.py
"$os_python" -I tools/os_class_state.py --cache "$cache" \
  --sierra "$cache/sierra" --identity "$cache/class-identity.json" \
  --oracle "$oracle" --proofs "$cache/proofs" --starknet "$url" \
  --addresses "$cache/address-proofs" --rebuild-all --report "$cache/class-state.json"
```

The original endpoint was `https://mainnet.nodes.starknet.org/rpc/v0_10`.
Omit `--starknet` after caching the proofs and choose a fresh report destination
or omit `--report`. Omitting `--addresses` skips the Cairo 0 and address checks.
Omitting `--rebuild-all` limits the cairo-lang 2.22.0 rebuilds to the four
disputed classes while still checking all Sierra class commitments.
The SHA-256 of the selected class mapping serialized with
`os_corpus.canonical` was
`e2d688129c41b4e74d62c0c6c6ad377b1da216889223464133b95bfa3399e11a`.

The verified height-to-address mapping of class identifiers, including null
for absent addresses, gave SHA-256
`553382e1462d1f2f0f9cf4928ff30302917b8ea2c3372a1293534433f87df697`.

[legacy]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_os/src/hints/hint_implementation/deprecated_compiled_class/class_hash.rs
[hinted]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_os/src/hints/class_hash/hinted_class_hash.rs
[header]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/block_hash.cairo
[api]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/block_hash/block_hash_calculator.rs
[state]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/state/commitment.cairo
[compiled]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/compiled_class.cairo
[compiler]: https://docs.rs/crate/cairo-lang-starknet-classes/2.22.0/source/src/casm_contract_class.rs
[hash]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/blake_compiled_class_hash.cairo
