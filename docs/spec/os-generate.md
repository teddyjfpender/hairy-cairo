# Generate and verify one December block at a time

The [driver](../../tools/os_generate.py) is opt-in. It needs the [checked inventory and
plan](os-corpus.md#reproduce-the-inventory), the [pinned SNOS build](os-corpus.md#generate-and-check-execution-artifacts)
and the runner, Cairo environment and Lean modules used by [OS replay](os-replay.md#reproduction)
and [record verification](os-records.md). Use trusted binaries and a private working directory
outside the checkout. Allow enough space for the PIEs, replay traces and temporary copies.

## Build with Cairo VM execution

The upstream generator enables the RPC client's `cairo_native` feature.
The [preparation tool](../../tools/os_snos.py) offers a smaller build for
hosts without LLVM 19 and MLIR. It reads the pinned Git object into a new
directory and changes just one dependency declaration. It removes
`features = ["cairo_native"]` from the `rpc-client` dependency of
`generate-pie`. No Rust, Cairo or lockfile bytes change. VM execution still
has to produce the pinned program and the checked boundary states.

Use a trusted Git clone, Cargo configuration and toolchain. Activate the
[Python environment](os-replay.md#reproduction) for `cairo-compile` 0.14.3a3.
Build only the generator package. Selecting the whole workspace can enable
native execution through other members.

```sh
git clone --depth 1 --branch v0.14.4-alpha.0 \
  https://github.com/keep-starknet-strange/snos.git "$work/upstream"
python3 -I tools/os_snos.py --source "$work/upstream" --out "$work/snos"
(
  set -eu
  cd "$work/snos"
  export RUSTUP_TOOLCHAIN=1.96.0
  cargo build --locked --release -p generate-pie
)
python3 -I tools/os_snos.py --source "$work/upstream" --check "$work/snos"
sha256sum "$work/snos/target/release/generate-pie"
```

The source check compares all 95 files, including executable bits, to the
prepared tree. It excludes the top-level `.git` and `target` directories.
Record the compiler, environment, build profile and executable digest
separately. A source check cannot attest to the binary. For a lower-cost
debug build, set `CARGO_PROFILE_DEV_DEBUG=0`, `CARGO_INCREMENTAL=0` and
`CARGO_BUILD_JOBS=1`, omit `--release` and use `target/debug/generate-pie`.

## Select inputs

Use one of these plans after checking the inventory. Every mode uses a separate
output file, reads the same 1,500 blocks and preserves the same verification rules.

| `--plan-mode` | Candidate blocks | RPC nodes | Selection |
| --- | ---: | ---: | --- |
| `pilot` | 1 | 4 | Block 20,216,429. Fewest nodes, then fewest distinct classes, then lowest height, among nonempty blocks without a reverted transaction. |
| `no-reverts` | 100 | 10,348 | Most reported nodes among blocks without reverted transactions, ties by lowest height. |
| `dense` (default) | 100 | 13,046 | Most reported nodes including blocks with reverted transactions. |
| `all` | 1,497 | 34,982 | All blocks with at least one reported node, in density order. |

```sh
for mode in pilot no-reverts dense all
do
  python3 -I tools/os_corpus.py --cache "$cache" --plan-mode "$mode" --plan "$cache/$mode.json"
done
```

Use the pilot to exercise generation and verification before a larger run.
The second plan avoids missing execution subtrees for 624 reverted transactions.
It has 475 transactions, 130 delegate nodes and 26 constructor nodes. It gives
no failed-transaction coverage. Keep the original plan and add targeted cases
for branch checks. Never count a block twice across plans. A plan cannot meet
either the volume or branch gate without successful VM runs.

## Run the pinned generator

The [upstream CLI](https://github.com/keep-starknet-strange/snos/blob/2bcebf8e7c04ba609ac70df1f42910673117b6dc/crates/core/generate-pie/src/main.rs)
reads `SNOS_RPC_URL`. Use credential-free endpoints or a local proxy. The driver rejects
user information, query strings and fragments, passes no RPC URL on the generator command
line, strips inherited SNOS overrides and discards generator output because it can log
the URL. Do not put secrets in paths. Use an archive node able to serve state proofs.

Set `generator_sha256` from a trusted build record for that revision. The digest checks
executable identity. It cannot establish the build's source on its own. From the repository
root, with the paths from the instructions above, run the first plan row.

```sh
export SNOS_RPC_URL="$url" HC_ETH_RPC_URL=https://eth.drpc.org
"$work/env/bin/python" -I tools/os_generate.py \
  --cache "$cache" --plan "$cache/inputs.json" --out "$work/verified" \
  --generator "$work/snos/target/release/generate-pie" \
  --generator-sha256 "${generator_sha256:?set a trusted generator digest}" \
  --runner "$runner" --start 1 --count 1
```

The driver recomputes the December inventory and ordered plan from the cache. It asks
SNOS for each mainnet singleton with the `all_cairo` layout and runs the full
`hc os verify` checks plus the corpus checks on that file. These include the program
hash, boundary roots, singleton height, call order, selected entries and code regions.
Use `--require-complete` to reject missing builtin outputs. Generated artifacts appear
as `verified/<block>/pie.zip` and `evidence.json` together only after successful
verification. The report records the requested source, generator digest and plan row.

Both options default to 1. Rows are numbered from 1 in plan order. The requested
range must fit entirely within the selected plan. Use `--start 1 --count 100` for the
whole 100-row plan. A failed check stops that invocation. If a missing revert subtree
blocks row 7, run `--start 8 --count 93` separately. Row 7 remains unresolved
and contributes nothing to the aggregate counts.

An existing result requires matching inputs and archive digest. The verifier reruns and
compares every field of its fresh report with the original, ignoring JSON formatting only.
The original is retained. Use a new directory if the runner, generator or completeness
requirement changes. Incomplete staging directories
left by interruption are ignored. Use the [separate corpus checks](os-corpus.md)
with `--pie "$work"/verified/*/pie.zip` to assess aggregate volume and branch coverage.

We checked the full cached plan and the [offline controls](../../tools/test_os_generate.py).
The external generation and December replay remain untested. A passing run would
describe local execution, leaving proof correspondence and owner approval open.
