# One SHARP registration and Starknet Core update

**O1, evidence for the outer proof.** We matched one Ethereum registration to the state update
that set Core's state at the [December 28 checkpoint](os-assumptions.md#what-the-deployment-evidence-establishes).
This resolves the identity of the outer loader, its configuration and its public builtin intervals for this
example. The unresolved question is how an inner OS execution obtained its own intervals. No owner decision
or independent review follows from this check.

| Ethereum mainnet | Observation |
| --- | --- |
| [26,729,873, registration][registration] | Successful `verifyProofAndRegister` call through the SHARP proxy. CPU ID 7, `recursive_large_output`, 2^22 steps. Five unpacked tasks. |
| [26,729,890, update][update] | A successful direct `updateStateKzgDA` call to Core with 22 output words. Its before and after Starknet block numbers are 20,216,428 and 20,217,928. |
| [26,730,172, checkpoint][checkpoint] | Core still reported 20,217,928 and the same OS, aggregator, config and registry. |

The [pinned inputs](../../conformance/starknet-host/os-binding.json) include both transaction and block
hashes, task metadata, auxiliary input, Core output, addresses and runtime digests. The
[checker](../../tools/check_os_binding.py) uses canonical block hashes for state queries and verifies
the transactions and receipts against the selected blocks. Both archive services in the
[OS snapshot](../../conformance/starknet-host/os-snapshot.json) returned matching observations.
These are observations of block-end state. The tool trusts the providers for inclusion, ordering and
state. It does not independently validate Ethereum consensus, replay the EVM transaction, check the blob
proofs or rerun the STARK verifier.

## Connecting the two transactions

1. The Core implementation's `Starknet.sol` lines 315–344 and 479–503 check the configuration,
   determine the program, and query the registry. Word 6 of the output (zero-based) is the
   pinned OS hash. Its presence selects the **prefixed aggregator** hash as the program identifier.
   We independently compute Keccak-256 of the 22 big-endian 32-byte words. It equals the emitted
   `LogStateTransitionFact` value `0xfd3f7cdcd4f31e58a2103b93d0524a5136661606cb32a192f3fcde70719dcbb5`.
   The output's new root, height and block hash match `LogStateUpdate`.
2. GPS `GpsOutputParser.sol` lines 183–223 bind program and output. All five trees here are single
   pages. Each public page start, length and hash agrees with its metadata and event. Task 5 has
   size 24 including the header, the same prefixed aggregator identifier and that exact 22-word
   output digest. The checker rejects any other tree shape.
3. Keccak-256 of the two words (prefixed program hash, output digest) gives the registry key
   `0x3116abdeba8020280e8fdf2e7e6d2057de12b60e4793a2439b2f52af45986635`.
   The selected GPS contract's `localIsValid` was false at the parent block and true at registration
   block end. The proxy's `isValid` returned true at the Core update and checkpoint. This distinguishes
   a local registration from reliance solely on an older registry via referral.

Core resolves the verifier from the storage slot given by Keccak-256 of
`STARKNET_1.0_INIT_VERIFIER_ADDRESS` (`NamedStorage8.sol` lines 148–152). SHARP's
`implementation()` is a call proxy. Its `callProxyImplementation()` selects the GPS
registry queried by `BaseCallProxy.sol` lines 93–114. The fallback for submissions can route by
operator. The GPS event emitter and local registry are checked separately. For this GPS version,
storage slots 3, 4 and 5 hold the loader contract, memory page contract and CPU array respectively.
We read the element at index 7, check its layout and read the config getter from GPS.

## What the proof exposes

`GpsStatementVerifier.sol` lines 84–151 and 172–328 and `MemoryPageFactRegistry.sol` lines 52–140
specify the page construction. We reconstructed all **1,218 address/value pairs** in order. These
include 1,182 program words at address 1, two frame cells, eleven inputs at 1,185 and eleven returned
pointers at 3,286,791, the config, task count and ten task header words. The main page hash
`0xcc1ed4de5262dc43a96f3895fc07167f68ddefb66bbbb9f3853d6f6811e2bdc0`,
length and cumulative product agree with the auxiliary input. The regular-page event includes the
same hash and product and the recomputed page fact.

| Public builtin | Base | Exclusive stop | Whole instances in this example |
| --- | ---: | ---: | ---: |
| Output | 3,286,802 | 3,286,966 | 164 |
| Pedersen | 3,286,966 | 3,292,156 | 1,730 |
| Range check | 3,385,270 | 3,531,800 | 146,530 |
| Bitwise | 3,909,558 | 5,000,218 | 218,132 |
| Poseidon | 6,530,998 | 6,715,888 | 30,815 |

The public memory offset is 21 and the selection mask is `0x97`. The other six inputs and returns are
zero, including EC-op, RangeCheck96, AddMod and MulMod. Absence from this **outer** layout tells us
nothing about those builtins in an inner run.

The CPU's `CpuVerifier.sol` lines 135–159 bound the log step count below 50 and check the layout
and PCs. Its `LayoutSpecific.sol` lines 45–118 require output stop below 2^64. For the other selected
builtins they check the start below 2^64, order and the maximum advance from the step budget.
The latter tests alone do not imply an absolute 64-bit stop or whole-instance alignment. The checker
additionally verifies both properties on these actual values. These observations give no universal
address-separation result, per-call frame bound or proof about unread cells, partial instances or
the identity of the functions in `AirFns`.

## Matching the deployed program

We compiled the [outer loader][loader] in proof mode from cairo-lang revision
`d435ed7003919b3842a48fc07bbb06a08ed9bbad` using compiler 0.14.3a3. Every word matched
`getCompiledProgram()`. Compiling the outer source in the OS dependency revision `8262bd97`
gave 1,166 words instead. Keep the sources of the two builds distinct.

The [config calculation][config] yielded
`0x0634a34e6f4cea613644bdda8cf9a4b0ed0a255d67c745ab43419f7df036c65c`,
the GPS getter value. We rebuilt both simple loader variants and the circuit applicative loader,
then computed the list hashes, circuit commitment and final four-element fold. The verifier hashes
and circuit registry are [published inputs][inputs]. Their provenance, individual circuit builds and
soundness remain separate questions.

The tool compares the [Lean instruction lists](../../spec/HairyCairoSpec/Trust/OsLoader.lean)
against program words 752–756 and 769–784 before relocation. The [simple loader][simple] checks the
additional length by 64 bit equations. The [outer loader][outer] calls it and then processes outputs,
which may consume further builtins. Thus the simple loader's returned pointer needs its own bound
inside the public interval. Direct substitution of the public stop is unjustified.

The [direct task proof](../../spec/HairyCairoSpec/Trust/OsTaskRange.lean) also uses words 58–84,
the [same validator](../../spec/HairyCairoSpec/Trust/OsValidate.lean) as the OS. The loader checks
**eleven** rows with range checks at index 2. The OS checks ten with range checks at index 1.
From the actual validator frames, relocation and handoffs, a bound on non-task consumption,
the executed bit check and the public range guarantee, Lean derives disjoint reservations,
the task count bound and the range guarantee for each direct task. Here that would allow
at most ⌊146,530 / 11⌋ = 13,320 direct tasks. Other builtin slices require the matching
slots, widths, bounded whole-instance gaps and the AIR and address premises.

In particular the five unpacked outputs do **not** imply five direct executions in this memory.
[Recursive unpacking][unpack] and the [circuit applicative path][applicative] can expose an
aggregator result without exposing the OS stack or task pointers. The public data cannot recover
which calls ran, the inner task endpoints or the O2–O6 witnesses. Bind each layer to its execution
and prove the pointer handoffs before using the [task lemmas](../../spec/HairyCairoSpec/Trust/OsTasks.lean).

## Reproduction

Use the Python environment from the [OS rebuild](os-assumptions.md#reproduce-the-comparison).
The options can be run separately. Combining the source and RPC options also compares all words directly.

```sh
git clone https://github.com/starkware-libs/cairo-lang.git "$work/cairo"
"$work/env/bin/python" -I tools/check_os_binding.py --cairo-lang "$work/cairo" \
  --rpc https://eth.drpc.org --rpc https://eth-mainnet.public.blastapi.io
python3 -I tools/test_os_binding.py
```

The separate Solidity comparison uses [Sourcify](https://sourcify.dev/) standard JSON records.
In the order below, the corresponding match IDs are 2136712, 55283230, 2350536, 17842180,
57513847, 57513447, 27210552 and 2837391. These are source records, not expert reviews.

| Contract source | Deployed address |
| --- | --- |
| core · Proxy | [`0xc662c410C0ECf747543f5bA90660f6ABeBD9C8c4`](https://sourcify.dev/server/v2/contract/1/0xc662c410C0ECf747543f5bA90660f6ABeBD9C8c4?fields=all) |
| impl · Starknet | [`0x73352c6228ec1dcf737973db9822bb8e8a465c99`](https://sourcify.dev/server/v2/contract/1/0x73352c6228ec1dcf737973db9822bb8e8a465c99?fields=all) |
| proxy · Proxy | [`0x47312450b3ac8b5b8e247a6bb6d523e7605bdb60`](https://sourcify.dev/server/v2/contract/1/0x47312450b3ac8b5b8e247a6bb6d523e7605bdb60?fields=all) |
| callproxy · CallProxy | [`0x3597c5cbcbcb30079a0bd2a68cde5f98272f9feb`](https://sourcify.dev/server/v2/contract/1/0x3597c5cbcbcb30079a0bd2a68cde5f98272f9feb?fields=all) |
| gps · GpsStatementVerifier | [`0x91c57b64738b80f4494d83b485ad3f9c0f95e2a3`](https://sourcify.dev/server/v2/contract/1/0x91c57b64738b80f4494d83b485ad3f9c0f95e2a3?fields=all) |
| boot · CairoBootloaderProgram | [`0x8ad2429dbd77ece844ed28222b26798a9449c2f3`](https://sourcify.dev/server/v2/contract/1/0x8ad2429dbd77ece844ed28222b26798a9449c2f3?fields=all) |
| cpu · CpuFrilessVerifier | [`0xbe0f8f150fd10798524b4de80ed75751658caef3`](https://sourcify.dev/server/v2/contract/1/0xbe0f8f150fd10798524b4de80ed75751658caef3?fields=all) |
| page · MemoryPageFactRegistry | [`0xe583bcde0160b637330b27a3ea1f3c02ba2ec460`](https://sourcify.dev/server/v2/contract/1/0xe583bcde0160b637330b27a3ea1f3c02ba2ec460?fields=all) |

We recompiled all eight with `solc` 0.6.12 or 0.8.24. The check pins the standard JSON inputs
and the exact runtime code digests at the registration block. It compares the reconstructed
executable after filling compiler-designated immutable `PUSH32` operands with the corresponding
chain values and replacing only the 32-byte IPFS digest in the recognized metadata trailer.
It checks repeated occurrences of each immutable agree. This does not reproduce creation,
derive the constructor arguments or identify a unique source tree.

For this optional step use local compiler binaries named `0.6.12` and `0.8.24` in `$work/solc`.
The Linux x86-64 [official builds](https://github.com/ethereum/solc-bin/tree/gh-pages/linux-amd64)
used here had SHA-256 digests `f6cb519b01dabc61cab4c184a3db11aa591d18151e362fcae850e42cffdfb09a`
and `fb03a29a517452b9f12bcf459ef37d0a543765bb3bbc911e70a87d6a37c30d5f` respectively.
The following commands fetch just the source records and use the local binaries.

```sh
for address in $(python3 -I -c 'import json; print(*json.load(open("conformance/starknet-host/os-binding.json"))["addresses"].values())')
do
  curl -fsSL "https://sourcify.dev/server/v2/contract/1/$address?fields=all" -o "$work/solc/$address.json"
done
"$work/env/bin/python" -I tools/check_os_binding.py --solc-dir "$work/solc"
```

Recheck the entire route when a proxy target, code digest, loader config, selected layout or
program changes. The historical comparison intentionally rejects different metadata or task trees.
An unavailable archive or source is inconclusive.

[registration]: https://etherscan.io/tx/0x5c257f606ce8a19196a0f7e4fffde959476df4c20de674dbd3acb8f44d255431
[update]: https://etherscan.io/tx/0x20da9a56bfd98bf936ff217076186dcb1542fbea80fa3bbb5d6e560bace261a9
[checkpoint]: https://etherscan.io/block/26730172
[loader]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/bootloader.cairo#L18-L35
[config]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/run_bootloader.cairo#L262-L298
[inputs]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/README.md
[simple]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/simple_bootloader/run_simple_bootloader.cairo#L121-L168
[outer]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/run_bootloader.cairo#L116-L186
[unpack]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/run_bootloader.cairo#L395-L492
[applicative]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/circuit_applicative_bootloader/circuit_applicative_bootloader.cairo#L110-L203
