# Order book benchmarks

See [core BookManager search](CLOB_SEARCH.md) for the source and Sierra
optimization experiment, FIFO model and independent validation workloads.

[The pinned repository](https://github.com/teddyjfpender/prediction_market_clob/tree/d384afa49c7192906193b10b2f186441116b18b6)
builds 14 release artifacts including an external ERC20. All 14 are in the
[backend inventory](../backend/profiles/2.22.0/clob.json). Two have local
stateful execution workloads. This checkout has no Dojo dependency.

The original build uses Scarb 2.11.4 and the unmodified lockfile. For
2.22.0 the harness selects the `u256` storage implementation explicitly in
`src/libraries/lockers.cairo` and removes the obsolete `experimental`
allowlist selection so that the standard allowlist applies. A control
build with only the storage type clarified on 2.11.4 gave 28 identical
files, including both Sierra and CASM for every class. These changes take
place in copies outside the source checkout.

## Backend compilation

On the 2.22.0 inputs the independent Rust backend matched 190,025 bytecode
words and 6,604 hint locations across 137,951 Sierra statements. The median
time over 20 alternating paired rounds for all 14 programs was 669.739 ms
for upstream and 378.336 ms for hairy-cairo. The 43.51% reduction includes
Sierra-to-CASM compilation with entry budgets. Decoding, Scarb, execution
and proof checking are outside the timer. All 14 medians, 20 round totals
and 279 of 280 individual pairs were faster on this machine. See the
[unfiltered pairs](clob-timings.jsonl).

## Order execution

[BookManager](clob_cases.py) runs 67 calls with two order books, FIFO
orders, tick movement, partial fills, cancellations, claims, fees, NFT
ownership and unsettled deltas. The host seeds only an active lock.
Controller runs 29 calls around seven tick-to-price transitions including
two-limb prices. No callback, external token transfer, exchange settlement
or sequencer fee is simulated. Both states must satisfy explicit expected
outputs as well as matching each other.

With the [repriced Sierra passes](REPRICE.md), stock Cairo compiled the
changed classes and matched the original effects and outputs on 96
high-budget calls. [The full result](clob-repriced.json) shows 321,200 →
300,977 steps, 73,659,546 → 67,361,826 runner gas and 112,164 → 89,588
memory holes. BookManager grew from 65,871 to 66,131 CASM words. Controller
grew from 29,646 to 29,955. These costs exclude declaration and settlement.

| Entry | Calls | Reference gas | Repriced gas | Reduction |
| --- | ---: | ---: | ---: | ---: |
| `make` | 5 | 11,271,247 | 10,953,767 | 2.82% |
| `take` | 3 | 6,062,716 | 5,537,566 | 8.66% |
| `claim` | 4 | 9,230,832 | 8,682,752 | 5.94% |
| `cancel` | 3 | 7,635,006 | 7,501,816 | 1.74% |
| `to_price` | 7 | 2,817,689 | 2,017,379 | 28.40% |
| `from_price` | 21 | 26,954,967 | 23,181,057 | 14.00% |

## Reproduce

Use the [same runner setup](README.md#reproduce). Point `CLOB` at a checkout
containing the pinned commit. Use a fresh `work` directory with the two
Scarb toolchains at `$work/scarb/VERSION/bin/scarb`.

```sh
export CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1
prepare_clob() {
  python3 -I bench/contracts/prepare_clob.py --checkout "$CLOB" \
    --work "$work" --toolchains "$work/scarb" "$@"
}
prepare_clob --version 2.11.4
prepare_clob --version 2.11.4 --check-store
prepare_clob --version 2.22.0
python3 -I bench/backend/run.py --classes "$work/clob/2.22.0/target/release" \
  --pins bench/backend/profiles/2.22.0/clob.json --rounds 20 \
  --export-dir "$work/clob/decoded" --out "$work/clob/times.jsonl"
python3 -I bench/contracts/run.py --suite clob --ecosystem "$work" \
  --stock-only --out "$work/clob/stock.json"
```
