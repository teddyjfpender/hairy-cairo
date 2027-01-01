# Reducing BookManager execution gas

This study uses the [pinned Clober order book](https://github.com/teddyjfpender/prediction_market_clob/tree/d384afa49c7192906193b10b2f186441116b18b6)
and the [2.22.0 compatibility edits](CLOB.md). Only the BookManager class is
scored. Matching, resting order management, fees, claims and order ownership
are in scope. The prediction market, Controller, hooks into external code,
token movement and settlement are outside the runner workload.

## Results

**30.04% less runner gas** across 1,473 calls. 1,452
were cheaper, 21 tied and none cost more. VM steps fell
from 8,923,477 to 4,640,293 (48.00%).
The [source patch](clob-core.patch) and [recipe and measurements](clob-explore.json)
are for the prepared checkout. The source column stops after applying the patch.
The selected column includes the checked Sierra pass.

| Runner workload | Calls | Original gas | Source | Selected | Saved |
| --- | ---: | ---: | ---: | ---: | ---: |
| Search | 113 | 91,344,790 | 62,734,983 | 60,738,705 | 33.51% |
| Independent checks | 438 | 539,470,180 | 405,498,065 | 390,473,529 | 27.62% |
| Interleaved stress | 922 | 1,555,277,610 | 1,111,558,107 | 1,078,233,042 | 30.67% |
| Total | 1,473 | 2,186,092,580 | 1,579,791,155 | 1,529,445,276 | 30.04% |

The original 67-call BookManager fixture alone fell from 43,868,010 to
29,713,019 gas (32.27%). The longer stress workload
dominates the total. The table separates it from the workload used to choose edits.

### Successful trading calls in the runner

Excluding setup, reads and panics gives the following result for the core
order operations. This mix contains many more makes and claims than takes.

| Operation | Calls | Original gas | Selected gas | Saved |
| --- | ---: | ---: | ---: | ---: |
| make | 365 | 666,136,921 | 507,196,600 | 23.86% |
| take | 45 | 84,601,492 | 49,331,010 | 41.69% |
| cancel | 63 | 154,493,766 | 113,468,704 | 26.55% |
| claim | 341 | 918,226,463 | 640,212,293 | 30.28% |
| all | 814 | 1,823,458,642 | 1,310,208,607 | 28.15% |

**Keep the Sierra pass enabled for this recipe.** With only the source
patch, the zero-unit rejection in the rollback workload cost 2,336,676
gas, up from 2,244,242. The validation gate withheld that standalone
candidate. The checked Sierra class used 243,307 gas on the same call
and returned the same panic data. This was the only source-stage regression.

### Foundry trading calls

These are successful invocations inside the upstream tests, filtered to the
four core operations. The tests run the selected Sierra class in place of the
original. The reported class hash matches the verification receipt.

| Operation | Calls | Original gas | Selected gas | Saved |
| --- | ---: | ---: | ---: | ---: |
| make | 17 | 75,831,728 | 60,054,486 | 20.81% |
| take | 13 | 32,781,180 | 25,142,770 | 23.30% |
| cancel | 11 | 53,806,080 | 43,916,657 | 18.38% |
| claim | 10 | 26,556,480 | 20,469,160 | 22.92% |
| all | 51 | 188,975,468 | 149,583,073 | 20.84% |

Separately, 8 expected panics fell from 14,596,278 to 1,814,552 gas.
No trading call regressed. Both the original and patched packages passed the
76 core Foundry tests. Eight additional tests exercised the generated arithmetic
with 203 price cases, the full range of bit positions, rounding, unused high
bits and expected panics.

### Gas and class size

| Candidate | Stock words | Sierra felts | Gas on 113 search calls | Gas on all 1,473 calls |
| --- | ---: | ---: | ---: | ---: |
| Original | 65,871 | 26,288 | 91,344,790 | 2,186,092,580 |
| Compact | 68,678 | 27,490 | 61,434,641 | 1,563,299,117 |
| Expanded | 76,539 | 31,914 | 60,859,985 | 1,531,939,986 |
| Pruned | 76,276 | 32,064 | 60,738,705 | 1,529,445,276 |

Each row uses stock compilation. The compact run limited candidates to 69,000
words. A separate 244-build beam search reached 63,969,434 gas before Sierra
optimization. A 190-build run with a width of one, a 76,500-word source cap,
an updated profile and a replayed 12-edit recipe reached 62,856,263 gas
before the Sierra pass. The final Sierra pass used the default 81,920-word
cap. These runs vary several parameters, so their difference cannot be
attributed to beam width alone.

The omission study rebuilt the 44-edit expanded source without one edit
at a time, **before** the Sierra pass. Selected increases in runner gas were
as follows.

| Omitted change | Additional gas on 113 calls |
| --- | ---: |
| power-table in `tick_bitmap.cairo` | 12,998,100 |
| fixed-point in `tick.cairo` | 6,170,780 |
| packed-sum in `packed_felt252.cairo` | 3,057,394 |
| limb-slices in `order.cairo` | 1,269,784 |
| limb-slices in `book_key.cairo` | 1,109,808 |
| bit-index in `math.cairo` | 734,751 |
| packed-read in `packed_felt252.cairo` | 665,622 |

Six edits became unhelpful in combination. The pruned run tested their joint
removal and selected 38 edits. Omission effects can interact,
so adding the differences would misstate the gain.

For a contract near its size limit, the compact recipe is worth considering.
It saved 28.49% across all calls and left 13,242 words of headroom.
The pruned recipe saved another 1.55 percentage points and left 5,644 words.
The class size figures use stock compiler output. No CASM was edited.

The selected Sierra class has 1,817,718 bytes. Its hash is
`0x01683f10a27017d045fb677fbfca0b0331e05a2272287e86bb938c98a72f9325`.
The checked step covers 67 entry points under the value-level Sierra
semantics of `HairyCairoChecker.Improve.improves_sound`, until the source
class runs out of gas. This proof **starts at the class built from the
patched Cairo source**. The original-to-source comparison is empirical.
The class has not been declared or tested on a live network.

## What transferred from provably.fast

The five public `records` arrays contained 318 successive score changes when
sampled. The table uses the published L2 gas scores for those competitions.
For each row the last column is the baseline-to-fifth drop divided by the
baseline-to-final drop. See [the final job links](TRANSFER.md#frontier-first).
The histories can grow after this snapshot.

| History | Changes | Baseline | Fifth | Final | Share from first five |
| --- | ---: | ---: | ---: | ---: | ---: |
| [SLH-DSA](https://postquantum.provably.fast/api/participation/slhdsa/results) | 43 | 3,683,884,392 | 422,492,989 | 396,339,515 | 99.2% |
| [ML-DSA-44](https://postquantum.provably.fast/api/participation/mldsa/results) | 105 | 618,093,928 | 278,310,088 | 167,164,688 | 75.4% |
| [ML-DSA-87](https://postquantum.provably.fast/api/participation/mldsa87/results) | 83 | 401,296,683 | 86,783,625 | 85,644,889 | 99.6% |
| [Falcon-512](https://postquantum.provably.fast/api/participation/falcon/results) | 39 | 48,398,466 | 36,487,802 | 24,034,082 | 48.9% |
| [Falcon-1024](https://postquantum.provably.fast/api/participation/falcon1024/results) | 48 | 143,304,166 | 57,585,945 | 48,346,968 | 90.3% |

The review covered the two largest score drops per campaign and the final patches.
These are cumulative submissions. A score difference cannot identify the
contribution of each individual edit. The leaderboard also omits losing
trials. The search order below is a hypothesis tested on BookManager.

* **Build the representation the consumer needs.** In SLH-DSA,
  [odinfree's fixed-size packer](https://postquantum.provably.fast/code?job=sj_536a0390d72447d9ac8d740d97fdec6f)
  and [nadai2010's lane representation](https://postquantum.provably.fast/code?job=sj_edb42332c84a44c7a1674230926d8a6d)
  bypass repeated byte assembly. BookManager stores four 62-bit fields.
  The third spans bits 124 through 185. Its low four bits come from the
  end of the low limb, the other 58 from the start of the high limb.
  `packed-read`, `packed-write`, `packed-sum` and `limb-slices` work directly
  on those limbs while keeping the stored format.
* **Prove a bound before narrowing.** The
  [ML-DSA-44 decoder](https://postquantum.provably.fast/code?job=mj_8cd117db306f4322a15c518641cdb320)
  and [Falcon-512 rotations](https://postquantum.provably.fast/code?job=fj_073cd3cbf3184522bc5942397d411302)
  use bounded intermediates. For a price and multiplier each at most
  Q = 2^96, the product is at most 2^192, below the felt modulus. Each
  division by Q brings the result back within Q. The rule keeps the original
  truncation after **each** multiplier. Precombining multipliers would change
  rounding. The original arithmetic remains available outside the guard.
* **Amortize setup and reuse computed values.** Examples include
  [rukafe0x's two-state implementation](https://postquantum.provably.fast/code?job=mj_366ff85ed76c4bf4bdf28e72163af3f0),
  [block arithmetic in ML-DSA-87](https://postquantum.provably.fast/code?job=mk_e46fba7128a546aa9dff9d8aff67f473)
  and the [wider intermediate in Falcon-1024](https://postquantum.provably.fast/code?job=fk_bb53cd61eb93455285e860220b13560b).
  The book shares one table for ten calls computing a single set bit.
  Exponents over 255 still go through the original routine. The bit scan
  checks the source lookup at every isolated bit position before specializing
  it to the first nonzero limb. Rounding can reuse the remainder of one division.
* **Search code size and charging together.** The
  [ML-DSA-87 size change](https://postquantum.provably.fast/code?job=mk_3ae3d577dfb24b4d8ef5d991302607cf)
  and [Falcon-1024 transfer](https://postquantum.provably.fast/code?job=fk_1553544ab64d4e32976ba8ad1e24c9a3)
  illustrate how the same hot code may need different function boundaries.
  Hairy-Cairo tries inline and outline alternatives, expanded small loops,
  and branch charges. It measures whole calls and enforces a class budget.
  See [the search command](../../docs/guide/optimize.md#search-a-trusted-cairo-package-with-hc-explore).

## Measurement design

Each [scenario](clob_search.py) initializes its own state. The host seeds an
active lock. Order, bitmap and tree writes come from calls to the class.
Expected responses are in the input, including the three expected panics.
The FIFO model tracks filled and unfilled quantities independently in Python.
The tick model evaluates ordered integer products and the positive-tick
reciprocal. It shares constants with the contract.

Selection uses the existing 67-call book and a 46-call price-level workload.
Three check files are excluded from candidate selection. They cover
20 simultaneous price levels including the signed tick limits, a 69-order
queue crossing packed storage boundaries, and three rejections followed by
state checks. They use the same setup and contract, so the 551 calls are
neither independent samples nor a market traffic distribution.

The runner starts each call with 2^40 gas. It checks status, return or panic
data, ordered host effects and per-syscall charges, omitting absolute gas
balances from the comparison. Each candidate must avoid a gas increase on
every individual call against the original. This is local execution gas.
It excludes transaction calldata, real storage fees, validation,
network settlement and sequencer pricing. The Foundry results use a
different accounting boundary and are presented separately.

A fourth independent workload, enabled by `--stress`, adds 922 calls.
It posts 264 orders at tick −37, including quantities above 2^34.
Three empty/refill cycles exercise partial claims, reductions of later
orders while earlier orders are live, reverse-order claims, balance checks
and a queue index crossing 255. It uses the same starting lock. This does
not test the 32,768-order ring rollover.

## Reproduction

Install Hairy-Cairo with its matching `hc-check`, `hc-oracle` and `o2-run`.
Use Scarb 2.22.0. From the Hairy-Cairo root set `CHECKOUT` to a clone of
[the upstream repository](https://github.com/teddyjfpender/prediction_market_clob)
containing the pinned revision, and `TOOLCHAINS` to the directory containing
`2.22.0/bin/scarb`. Use a new work directory. Preparation resolves the pinned
dependencies. Search then builds offline.

```sh
tools="$PWD/bench/contracts"
work="$PWD/build/book-replay"
export PATH="$TOOLCHAINS/2.22.0/bin:$PATH"
export SCARB_CACHE="$work/cache/2.22.0"
python3 -I "$tools/prepare_clob.py" --checkout "$CHECKOUT" --version 2.22.0 \
  --toolchains "$TOOLCHAINS" --work "$work"
cd "$work"
python3 -I "$tools/clob_search.py" --stress scenarios
search_book() {
  hc explore clob/2.22.0 --class-name clober_cairo_BookManager \
    --source src/libraries --source src/utils --source src/book_manager.cairo \
    --scenario scenarios/book.json --scenario scenarios/trade.json "$@"
}
search_book --recipe "$tools/clob-explore.json" --trials 1 --finish-sierra all \
  --check scenarios/levels.json --check scenarios/fifo.json \
  --check scenarios/rollback.json --check scenarios/mixed.json -o replay
hc verify replay/sierra/bundle --against replay/source.contract_class.json \
  --contract --class replay/selected.contract_class.json
python3 "$tools/check_clob_math.py" replay/selected.patch
```

The [arithmetic checks](check_clob_math.py) need Python and `z3-solver`
(tested with 4.15.4). They read generated expressions from the patch, check all
isolated bit positions and mask values, and test symbolic limb identities
including overflow bounds. They assume the indicated control flow, guards
and primitive integer operations. They are not a source equivalence proof.

To start a new search from scratch, use `search_book --trials 24 --beam 1
-o first`. Then try `search_book --recipe first/selection.json --trials 190
--beam 1 --max-words 76500 -o expanded`. Optionally pass a fresh
`--gas-report` from Foundry for priority. The early part of a search is
order sensitive. To isolate contributions, use `--ablate` with a recipe and
budget two more trials than the number of edits. Test alternate workloads
before accepting any generated patch.

### Foundry cross-check

The separate test checkout used Starknet Foundry 0.63.0 with
`snforge_std` 0.63.0 in both the project and a local copy of its pinned
OpenZeppelin v2.0.0 dependency at `f1c15a30a44311166e0368081c5f79ab5a02c1d3`.
The dependency source stayed unchanged. The test manifest used absolute
paths to the local OpenZeppelin packages, permitted the prebuilt
`snforge_std` plugin, and enabled statement locations and function debug
information under `profile.dev.cairo`. Release search used the pinned
lockfile from the prepared package. The control substitution of the original
release class must have zero gas differences for the selected calls.

```sh
compare_book() {
  hc gas diff "$FOUNDRY_PACKAGE" --run --test 'book_manager::test_' \
    --entry BookManager.make --entry BookManager.take \
    --entry BookManager.cancel --entry BookManager.claim \
    --replace "BookManager=$1" --report "$2"
}
compare_book "$work/clob/2.22.0/target/release/clober_cairo_BookManager.contract_class.json" original.json
compare_book "$work/replay/selected.contract_class.json" selected.json
```

Run the core unit and integration tests on both the unmodified and patched
test checkouts with the following filter.

```sh
snforge test 'clober_cairo::tests::' --skip prediction_market_tests \
  --skip '::controller::' --skip test_reentrancy --skip test_wiring --fuzzer-seed 424242
```


To exercise the [eight arithmetic tests](clob_boundaries.cairo), use a fresh
copy of the patched test checkout. The tests need access to private helpers,
so append them inside the bitmap source file once. Keep them out of the release
build used to reproduce the recorded digests.

```sh
cat "$tools/clob_boundaries.cairo" >> src/libraries/tick_bitmap.cairo
snforge test hc_boundaries
```
