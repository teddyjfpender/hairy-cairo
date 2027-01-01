# Metered Starknet entry points

[Latest validation and transfer experiments](CAMPAIGN_VALIDATION.md) · [History by compiler revision](campaign-history.json)

[Campaign benchmarks](CAMPAIGN.md) cover stateful workloads, arithmetic, hashes and cache reuse.
[Proof experiments](CAMPAIGN_PROOFS.md) cover storage reuse on BookManager and Ekubo,
native Foundry replay and the combined Sierra result.

This suite executes class entry functions in Cairo 2.22.0's testing VM.
The inputs are Scarb artifacts from the [Ekubo](../backend/README.md)
and [ecosystem](../ecosystem/README.md) suites. The latter includes the
standalone Death Mountain NFT renderer. The main game requires Dojo and
is outside the suite.

For the [repriced Sierra comparison](REPRICE.md), [prediction-market order
book](CLOB.md) and [Falcon-512 accounts](FALCON.md), see the separate
measurements and assumptions for each.
[Chapter 25](../../docs/spec/25-improvement.md#entry-points) has the claim `optimized-to-original` for each entry point.
[original.py](original.py) makes [its record](original.json).

[Core order book search](CLOB_SEARCH.md) applies representation changes to
BookManager with stateful replay and a checked Sierra finishing pass.

[Hash optimization transfer](TRANSFER.md) compares ML-DSA, Falcon and SLH-DSA.

[Execution-guided Sierra search](SLH_DSA.md) uses paired Foundry calls on an
SLH-DSA account to choose between independently checked Sierra rewrites.

## Checked execution with the original charges

The [v4 layout and short product run](results.json) uses a separate
checked lowering for classes with eligible multiplications and a new
layout for direct branches. All 281 calls took fewer VM steps, including
the 14 expected panics. No call used more memory holes or range checks.
The return or panic data, gas and ordered host effects matched. This
result describes these specific fixtures, with one initial budget of
2^40 gas. A shared suite with more inexpensive getters or fewer swaps
would have a different aggregate.

| Workload | Calls | Upstream steps | Optimized steps | Reduction |
| --- | ---: | ---: | ---: | ---: |
| Ekubo Core | 180 | 253,509 | 224,921 | 11.28% |
| OpenZeppelin ERC20 | 11 | 2,455 | 2,401 | 2.20% |
| OpenZeppelin account | 5 | 857 | 839 | 2.10% |
| OpenZeppelin ERC721 | 12 | 7,578 | 7,245 | 4.39% |
| OpenZeppelin multisig mock | 14 | 3,710 | 3,623 | 2.35% |
| Death Mountain renderer | 9 | 13,044 | 12,634 | 3.14% |
| Golden Token | 11 | 3,048 | 2,855 | 6.33% |
| Number Guess | 10 | 6,443 | 6,331 | 1.74% |
| Vesu SingletonV2 | 14 | 5,982 | 4,948 | 17.29% |
| Vesu Pool | 15 | 6,077 | 5,040 | 17.06% |
| **Total** | **281** | **302,703** | **270,837** | **10.53%** |

| Resource | Upstream | Optimized | Reduction |
| --- | ---: | ---: | ---: |
| Range checks | 47,866 | 37,741 | 21.15% |
| Memory holes | 214,386 | 185,021 | 13.70% |
| CASM words across ten complete classes | 302,139 | 289,385 | 4.22% |

The ten successful Ekubo swaps took 118,064 → 101,331 steps and
21,973 → 16,456 range checks. Savings ranged from 12.97% to 15.07%
of steps per swap. The first swap spent 2,612,604 runner gas on both
paths and returned 989 for 1,000 in. ERC20 `transfer_from` took
573 → 560 steps and the renderer's `token_uri` took 10,813 → 10,438.
Ekubo accounts for 84% of baseline steps. The earlier
[v2 layout run](layout.json) used 299,781 steps on the same calls,
with 187 improvements, 94 ties and the original multiplication verifier.

For individual calls and full-width calldata see the [scenario guide](SCENARIOS.md).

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
export HC_OPT="$(cd hs && cabal list-bin --offline hc-opt:exe:hc-opt)"
python3 -I bench/contracts/run.py --ekubo "$CLASSES" \
  --decoded build/decoded-ekubo --ecosystem "$work" \
  --compact-products --save build/contract-bundles --out build/execution.json
```

Choose fresh output paths. Use `--bundle-root build/contract-bundles`
in place of `--save` to independently verify and replay a previous build.
`--stock-only` checks just the reference fixtures. Add `--profile` for
per-PC reference counts or `--only ekubo` for a single class.

Use `--compact-products` on both construction and replay for the
[alternative multiplication verifier](../../docs/adr/0043-metered-products.md).
Each changed lowering has its own complete receipt. The runner requires
the same counts for all builtins apart from the reported range-check pair.
The `builtins` object records the reference counts. Where `range_checks` is
absent the candidate used the same number. Omit `--compact-products` on
both commands for the ordinary metered layout.

## What is measured

Each [sequence](workloads.py) starts with empty storage. Each side has
its own state. Successful calls commit writes for later calls. A panic
rolls back the transaction. Expectations include ABI-encoded return
values. Every observed syscall must have a trace handler. The driver
compares ordered effects including storage keys and values and event
payloads before retaining a digest. It also compares return or panic
data, gas counters, builtin usage and syscall counts. Step counts exclude
the runner's entry wrapper. Memory holes come from the complete VM run.
The default starting budget is 2^40. The gas number measures the change
in the runner's gas counter, including its entry charge.

Ekubo initializes a pool, adds liquidity, swaps and settles both token
deltas. The test sets up an active lock and two funded balances in
storage before adding liquidity. It checks the resulting price, fees,
liquidity and zero open deltas. The [additional traces](ekubo_cases.py) include
both directions, exact inputs and outputs, single and successive tick
crossings and 14 expected panics. Each has its own virtual address. It excludes the external callback and ERC20
transfers. The OpenZeppelin and renderer sequences exercise transfers,
approvals and state reads. The Vesu sequences cover signed rounding,
large amounts and delegation. The [other sequences](more.py) exercise
signature checks, NFT minting, royalties and ownership, multisig
configuration at a wallet self-call boundary, and game settings and
objective registration. They exclude gameplay through an external token.

The reference is freshly compiled with the class entry constraints. All
entry offsets, signed field words and hints must match the pinned stock
class. The candidate comes from a separately checked metered bundle.
The VM reassembles its structured instructions with relocated entries.
An unchanged fallback is included in the comparison. These are off-chain
experiments. They establish neither Starknet acceptance nor fees or
proving times. The compiler keeps the original Sierra gas schedule.
