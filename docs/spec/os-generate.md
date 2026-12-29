# Generate and verify one December block at a time

The [driver](../../tools/os_generate.py) is opt-in. It needs the [checked inventory and
plan](os-corpus.md#reproduce-the-inventory), the [pinned SNOS build](os-corpus.md#generate-and-check-execution-artifacts)
and the runner, Cairo environment and Lean modules used by [OS replay](os-replay.md#reproduction)
and [record verification](os-records.md). Use trusted binaries and a private working directory
outside the checkout. Allow enough space for the PIEs, replay traces and temporary copies.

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
range must fit entirely within the 100 rows. Use `--start 1 --count 100` for the
whole plan. A failed check stops that invocation. If a missing revert subtree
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
