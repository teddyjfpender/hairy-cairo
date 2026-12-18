# Metered Starknet entry points

This suite executes class entry functions in Cairo 2.22.0's testing VM.
The inputs are Scarb artifacts from the [Ekubo](../backend/README.md)
and [ecosystem](../ecosystem/README.md) suites. The latter includes the
standalone Death Mountain NFT renderer. The main game requires Dojo and
is outside the suite.

## First measured layout

The [v2 layout run](layout.json) uses checked stack reservations and
direct branches. All 66 high-budget calls matched their expected return
data, visible gas, builtin counts and syscall traces. Across this mix
of calls, 45 used fewer VM steps and 21 tied. No call used more steps or
memory holes. The five complete classes shrank from 202,943 to 202,131 words.

| Workload | Calls | Fewer steps | Upstream steps | Packed steps |
| --- | ---: | ---: | ---: | ---: |
| Ekubo Core | 17 | 12 | 19,493 | 19,281 |
| OpenZeppelin ERC20 | 11 | 4 | 2,455 | 2,438 |
| Death Mountain renderer | 9 | 7 | 13,044 | 13,030 |
| Vesu SingletonV2 | 14 | 11 | 5,982 | 5,899 |
| Vesu Pool | 15 | 11 | 6,077 | 5,994 |
| Total | 66 | 45 | 47,051 | 46,642 |

The swap took 8,932 → 8,811 steps, spent 2,612,604 runner gas in both
versions and returned 989 for 1,000 in. ERC20 `transfer_from` took
573 → 566 and `token_uri` took 10,813 → 10,807. The aggregate step
reduction is 0.87% and depends on the choice of calls.

## Reproduce

Use the pinned versions and build instructions in those suites. Run the
ecosystem replay to create the decoded artifacts in `$work/artifacts`.
Point `$CLASSES` at Ekubo's Scarb `target/dev` directory. Generate the
Ekubo reference files once if they do not already exist.

```sh
export CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1
make -j1 HC_CHECK_JOBS=1 hs rs lean runners
python3 -I bench/backend/run.py --classes "$CLASSES" --rounds 1 \
  --export-dir build/decoded-ekubo --pins bench/backend/profiles/2.22.0/ekubo.json
export HC_SUPEROPT="$(cd hs && cabal list-bin --offline hc-superopt)"
python3 -I bench/contracts/run.py --ekubo "$CLASSES" \
  --decoded build/decoded-ekubo --ecosystem "$work" \
  --save build/contract-bundles --out build/execution.json
```

Choose fresh output paths. Use `--bundle-root build/contract-bundles`
in place of `--save` to independently verify and replay a previous build.
`--stock-only` checks just the reference fixtures. Add `--profile` for
per-PC reference counts or `--only ekubo` for a single class.

## What is measured

Each [sequence](workloads.py) starts with empty storage. Each side has
its own state. Successful calls commit writes for later calls. A panic
rolls back the transaction. Expectations include ABI-encoded return
values. Every observed syscall must have a trace handler. The driver
compares ordered effects including storage keys and values and event
payloads before retaining a digest. It also compares return or panic
data, gas counters, builtins and syscall counts. Step counts exclude
the runner's entry wrapper. Memory holes come from the complete VM run.
The default starting budget is 2^40. The gas number measures the change
in the runner's gas counter, including its entry charge.

Ekubo initializes a pool, adds liquidity, swaps and settles both token
deltas. The test sets up an active lock and two funded balances in
storage before adding liquidity. It checks the resulting price, fees,
liquidity and zero open deltas. This exercises the real swap calculation
with no tick crossing. It excludes the external callback and ERC20
transfers. The OpenZeppelin and renderer sequences exercise transfers,
approvals and state reads. The Vesu sequences cover signed rounding,
large amounts and delegation.

The reference is freshly compiled with the class entry constraints. All
entry offsets, signed field words and hints must match the pinned stock
class. The candidate comes from a separately checked metered bundle.
The VM reassembles its structured instructions with relocated entries.
An unchanged fallback is included in the comparison. These are off-chain
experiments. They establish neither Starknet acceptance nor fees or
proving times. The compiler keeps the original Sierra gas schedule.
