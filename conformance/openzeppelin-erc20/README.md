# The pinned OpenZeppelin ERC20 class

`class.json` is `ERC20Upgradeable` of [OpenZeppelin Contracts for Cairo 4.0.1](https://github.com/OpenZeppelin/cairo-contracts/tree/bba6a71b15b2cd9b9a215b145aa49af8a6043a45),
built with Scarb and Cairo 2.22.0. It is under the [MIT licence of OpenZeppelin](LICENSE). `manifest.json` has the commit, the
exact build command, the class hash, the SHA-256 of the class, of its decoded Sierra, of its entry table and of its CASM,
the counts, and the function behind each selector.

```sh
python3 -I tools/oz_erc20.py --oracle rs/target/release/hc-oracle                  # this copy
python3 -I tools/oz_erc20.py --oracle rs/target/release/hc-oracle --class FILE     # your copy
python3 -I tools/oz_erc20.py --oracle rs/target/release/hc-oracle --checkout DIR   # build it from a clean checkout
```

`summaries.json` is what `make test-openzeppelin` found about `transfer`, `approve` and `transfer_from` of this class
([chapter 25](../../docs/spec/25-improvement.md#complete-summaries-of-a-real-token)). `recorded.json` has calls of this class that go wrong, from
the runner of cairo-lang 2.22.0. `tools/check_openzeppelin.py --runner HOST_RUN --write` makes it again.

`make test-openzeppelin` also runs [the metadata cases](../../tools/check_oz_bytes.py) on both code images.
The matrix covers the constructor, `name` and `symbol`, including page carries, malformed calldata and storage,
supply and balance overflow, and rollback after tentative writes. It makes a fresh proof memory for each call
and checks it against the runner's requests, replies, result and watched state. It recovers a Sierra
execution for each constructor and getter using the System replies and a checked gas and array length bound.
Getters also pass the table admitting any initial gas below 2^64. The source check reads the pinned files, matches
all 19 selectors, checks the lowered wrapper calls against that execution and refuses 12 edited copies of the source.
[Chapter 24](../../docs/spec/24-source-to-sierra.md#metadata-and-the-constructor) separates these concrete checks
from the general proofs about byte arrays and the source comparison.

A build needs the Scarb of `tools/fetch_scarb.py` and the packages of the project in the Scarb cache. Two things differ from a build with the
settings of the release. The release asks for Cairo 2.18.0, and `--ignore-cairo-version` allows 2.22.0. The release also names the
libfunc list `experimental`, which Scarb 2.22.0 does not know, so the build uses `audited`.

**Another file with the same class hash.** Two older records here, `contract-class/erc20.json` and `starknet-host/recorded.json`, name a file that
starts with `b9deed47`. It is the same build with `sierra-replace-ids = true`. That setting only adds names for debugging: the
program, the entry points, the ABI, the class hash and the CASM are the same. `--checkout DIR --controls` builds both files.
