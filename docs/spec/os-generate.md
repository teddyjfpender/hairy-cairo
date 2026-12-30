# Generate and verify December OS archives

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

### Sierra 1.10.0 and the pinned host compiler

A Rust 1.96.0 debug build with the VM feature and its original lockfile
processed the pilot up to class compilation. Block 20,216,429 includes
Sierra 1.10.0. The host links Cairo 2.19.6 and refused the class because
its compiler supports Sierra through 1.9.5. The error occurred in state
update processing even though Blockifier had reported processing the
transaction. We count no execution from that attempt.

Of 1,332 nonempty blocks without reverted transactions, 1,330 have at
least one reported class with a Sierra 1.10.0 header. Only 20,217,068
(eight nodes) and 20,217,359 (58 nodes) avoid that version among their
reported classes. This filter does not cover other classes the host
might load. The program check is identical for either build.

For an opt-in compatibility build, use the following preparation in a
new directory, then follow the build steps above with this directory.
The [adapter](../../tools/snos_sierra_110.rs.inc) runs the trusted
`hc-oracle class-casm` over pipes on Linux for precisely Sierra 1.10.0.
It passes the original class to Cairo 2.22.0. It checks process status,
decodes the result with the host CASM type, requires compiler version
2.22.0 and enforces the existing 180,000-word limit. It preserves the
in-process route for other versions. The Cairo OS, Cargo lockfile and
verification gates do not change.

```sh
python3 -I tools/os_snos.py --sierra-110 --source "$work/upstream" --out "$work/compat"
(cd "$work/compat" && cargo build --release --locked -p generate-pie)
python3 -I tools/os_snos.py --sierra-110 --source "$work/upstream" --check "$work/compat"
```

For manual execution set `HC_SNOS_ORACLE` to the trusted absolute
`hc-oracle` path. With the driver below add `--oracle "$oracle"` and
`--oracle-sha256 "$oracle_sha256"` and use the matching generator and
digest. The driver removes inherited compiler overrides, checks both
executables and binds the requested compiler digest in the report.
Digests alone cannot authenticate the compiler or the execution.

The compatibility build generated seven of the [ten pinned runs](os-replay.md#december-replay),
including the pilot at 20,216,429. The end-to-end driver also generated and
checked 20,216,797 with nine calls and one library syscall. Two runs
used the original compiler. The archive at 20,216,963 lacks a confirmed
generator build. Its report identifies the archive and replay runner only.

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
the URL. The child process inherits the standard HTTP, HTTPS, ALL and NO proxy
variables in upper and lower case. Use HTTP, HTTPS, SOCKS5 or SOCKS5H proxy addresses
without credentials, paths, queries or fragments. Do not put secrets in paths.
Use an archive node able to serve state proofs.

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

To regenerate a particular fixture, use `--plan "$cache/all.json" --block 20217068`
in place of the plan and range arguments above. Repeat `--block` for other
heights, in the desired order. The driver rejects duplicate or absent heights
before launching the generator. This selection still checks the full plan and
the same execution evidence. Do not mix named blocks with row ranges.

### Overlap generation across blocks

On a host with spare RAM and RPC capacity, add `--jobs 2` to generate two
independent archives concurrently. Each generator has a private staging
directory. Only the main thread replays and publishes results, in the order
you requested. The default is one job. A larger value also increases peak
memory and RPC load. A failed check stops publication and the driver waits for
in-flight writers before discarding unverified archives.

Use `--generator-timeout 1800` to give each native SNOS process up to 30
minutes. The default has no deadline. The driver discards partial archives
from timed-out processes. Replay and qualification have separate runtimes.

Use `--keep-going` to check subsequent rows after a failure. The command
still exits unsuccessfully and lists every failed height. Retry those heights
with repeated `--block` options. Only a successful fresh check can create
an evidence directory. Run the [qualification command](os-qualify.md) over
the resulting archives to measure coverage.

An existing result requires matching inputs and archive digest. The verifier reruns and
compares every field of its fresh report with the original, ignoring JSON formatting only.
The original is retained. Use a new directory if the runner, generator or completeness
requirement changes. Incomplete staging directories
left by interruption are ignored. Use the [separate corpus checks](os-corpus.md)
with `--pie "$work"/verified/*/pie.zip` to assess aggregate volume and branch coverage.

We checked the full cached plan and the [offline controls](../../tools/test_os_generate.py).
The [December replay](os-replay.md#december-replay) records the results of
running generation and verification separately. This describes local execution.
Proof correspondence and owner approval remain open.
