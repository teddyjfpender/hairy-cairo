# Execution-guided campaigns

[Latest validation and transfer experiments](CAMPAIGN_VALIDATION.md) · [History by compiler revision](campaign-history.json)

[Command guide](../../docs/guide/campaign.md) · [Measured frontiers](campaign-results.json) · [Tests](test_campaign.py)

These are local measurements under Scarb and Cairo 2.22.0. Gas is the sum of
metered calls in the testing VM. Stock words measure compiled code size.
Neither includes account overhead, data availability or deployment fees.
Candidates were tuned on one set of ordered scenarios and filtered on a
separate set. Validation thus participates in selection. There is no
untouched third set. Every observed call must cost at most the original.
The figures below use the fastest eligible class except for the explicitly
marked storage experiment.

| Workload | Training gas before → after | Held-out gas before → after | Stock words before → after |
| --- | ---: | ---: | ---: |
| BookManager, three trials | 91,344,790 → 64,093,464 | 2,094,747,790 → 1,605,761,981 | 65,871 → 64,517 |
| BookManager, eight trials | 91,344,790 → 63,952,336 | 2,094,747,790 → 1,603,049,331 | 65,871 → 67,172 |
| Ekubo Core, six trials | 6,647,697 → 6,621,914 | 22,040,038 → 22,016,428 | 45,740 → 46,226 |
| Single-position loan | 150,190 → 143,740 | 301,100 → 288,200 | 1,423 → 1,787 |
| Address serialization | 573,640 → 156,480 | 860,460 → 234,720 | 6,604 → 5,682 |
| SHAKE256, 32-byte digest | 10,051,286 → 3,452,260 | 8,290,829 → 2,663,370 | 6,604 → 5,904 |
| Four 62-bit fields | 121,762 → 56,544 | 282,062 → 141,360 | 606 → 707 |
| Five 43-bit fields, helper | 147,494 → 64,550 | 344,286 → 161,375 | 606 → 772 |
| Eight 31-bit fields, remainder and for loop | 261,550 → 88,568 | 583,130 → 221,420 | 631 → 967 |
| Q96 quote | 49,560 → 34,540 | 74,340 → 50,230 | 589 → 902 |
| Long felt sum | 358,580 → 64,280 | 399,680 → 105,380 | 246 → 571 |
| Reserve getter, experimental | 55,220 → 37,090 | 127,440 → 109,310 | 772 → 679 |

The three-trial BookManager class saved 23.61% overall. It used 2,655
fewer words than the eight-trial class and cost 2,853,778 more gas across
1,473 calls. The two budgets were run separately. Both use stock release
builds from a shared cache. Replay timings in the accompanying JSON use
existing Sierra bundles with a fresh checker run.

The portfolio includes synthetic kernels and state machines. The loan fixture
has no collateral oracle or token transfers. The Ekubo fixture models the
inside of a lock callback. The two byte-oriented cases use the same pinned
source package and different entry points. No signature verification or
end-to-end exchange throughput is measured here.

## What transferred

* The recognizer proposed both accumulators on all three packed layouts and
  matched the four-field BookManager implementation. Each synthetic layout
  has two training and five held-out calls, including spare bits and partial
  or empty ranges. The standalone Q96 example and the loan use different
  argument names. The recognition tests reject a different rounding formula.
  This is coverage of a small designed corpus.
* A cold one-trial search on a renamed SHAKE contract reduced code size while
  gas stayed at 9,992,096. With hints from a seven-trial run on the original
  wrapper, one trial reached 3,569,330. Both did two builds including the
  baseline and passed four held-out calls. Validation fell from 11,487,382
  to 3,987,010 for the informed result. The informed class used 6,678 words
  versus 5,682 for cold. The target changed message lengths and contents.
  The kernel was shared, so this tests within-family transfer only.
* The cold seven-trial run took 7.13 s with eight builds. A new output with
  all builds and executions cached took 0.06 s and zero builds. The run
  extended from two trials resumed both and built five more. All three
  chose the same class. The shared cache after the omission experiment held
  408,582 compressed build bytes and 18,577 execution bytes. Elapsed times
  are single observations on a shared machine. Compilation and verification
  times vary. The test suite also interrupts a live process after the first
  checkpoint, browses partial results and checks resumed choices.
* Omitting SHAKE lane packing cost 6,417,486 gas in the selected recipe.
  Omitting digest unpacking cost 181,540. Three other omissions changed
  size without affecting gas. Each number is relative to the complete
  recipe. The contributions cannot generally be added.

## What was withheld

Two Ekubo candidates each cost 70 extra gas on a validation call to
`update_position`. A separate Q96 run on an above-bound input selected the
original. The fast Q96 path uses a guarded field product and preserves
integer floor division. Its fallback has an extra gas withdrawal. Check
low-gas behavior separately. A long-sum edit also regressed on an empty
span in a separate run. A favorable result depends on the supplied inputs.

The reserve pilot removed one of two reads and preserved the observed reset,
failed write and subsequent state read. Its default choice is still the
original. Across BookManager training and validation, 36,595 reads included
78 adjacent successful duplicates. None were in make or claim. The latter
had 15,343 reads and 1,665 repeats before conservative barriers. The
scalar-getter rule matched no BookManager site. The initial portfolio had no BookManager storage saving.
The [follow-up](CAMPAIGN_PROOFS.md) tests a wider read-only window. Investigate address computation reuse first,
as it can preserve the syscall sequence. Write combining would change
failure behavior, charges and rollback obligations and needs separate work.

## Workload discovery

The two-member vault workspace and the felt sum each yielded two complete
scenarios. Substitution of the original class in Foundry gave zero gas
difference on all six calls in each project. With the original single-contract backend, the BookManager
admin filter retained two of six scenarios. Four failed original-class
replay. All three claim tests involved nested, delegated or foreign calls
and were excluded. Substitution still gave zero difference on 22 admin
and 56 claim calls. A successful control alone cannot validate capture.
BookManager optimization used the manually authored, independent
[order book scenarios](CLOB_SEARCH.md) to cover FIFO, partial fills,
cancels, claims, rejected orders and rollback.

## Reproduce

Build with `make runners rs` and put the built tools on PATH. Use the versions
in the [campaign guide](../../docs/guide/campaign.md). The hash sources are
the two files pinned by [hash_workload.py](hash_workload.py) under
`research/slhdsa/baseline/crates/slh_dsa_128s/src` in provably.fast.
Use [Ekubo at 195e0c0](https://github.com/EkuboProtocol/starknet-contracts/tree/195e0c0df5f9f751f51395d1854b5259a7b0a0b0)
and resolve dependencies before running. Omit either optional path to skip
that part of the portfolio. The transfer experiment requires the hash inputs.

```sh
work=$(mktemp -d)
python3 bench/contracts/campaign_bench.py "$work/runs" \
  --hash-source "$HASH_SOURCE" --ekubo "$EKUBO"
python3 bench/contracts/campaign_transfer.py "$work/runs" "$work/transfer"
python3 -m unittest discover -s bench/contracts -p 'test_*.py'
```

For BookManager, follow [checkout preparation](CLOB_SEARCH.md) through
`clob_search.py --stress scenarios`. From the prepared directory run the
following with a fresh output for each budget.

```sh
for n in 3 8
do
  hc campaign run clob/2.22.0 --class-name clober_cairo_BookManager \
    --source src/libraries --source src/utils --source src/book_manager.cairo \
    --scenario scenarios/book.json --scenario scenarios/trade.json \
    --check scenarios/rollback.json --check scenarios/levels.json \
    --check scenarios/fifo.json --check scenarios/mixed.json \
    --weight make=2 --weight claim=1 --weight cancel=1 --weight take=1 \
    --trials "$n" --cache shared --live --require-sierra -o "book-$n"
done
hc campaign show book-8 --compare book-3
```

Use `hc campaign audit clob/2.22.0 book-8/frontier/DIGEST` for the exported
choice. The source edits include a packed sum, power table, fixed-point chain
and limb slices. The sum and chain have solver evidence. The power table
and limb slices remain unresolved. The separate Sierra check covers 67
entries from the rebuilt patched class. The eight-trial search saved 23.75%
across all 1,473 calls. The [earlier 30.04% result](CLOB_SEARCH.md) remains
better. Changing trial budgets or entry weights can change the selected class.

## Roadmap coverage

The table below includes [follow-up experiments](CAMPAIGN_PROOFS.md).
The measurements above preserve the earlier campaign for comparison.

| Issue | Implementation and remaining boundary |
| --- | --- |
| #171 | [Recognition](../../rs/hc-cli/src/campaign/resolution.py) compares resolved reachable graphs for supported free functions, including qualified trait forms. Other kernels can remain unrecognized. |
| #172 | [Read reuse](../../rs/hc-cli/src/campaign/reuse.py) eliminated reads on BookManager and Ekubo. Only observed traces were certified. Experimental results remain outside strict choices. |
| #173 | [Lean](../../rs/hc-cli/src/campaign/proofs.py) checks extracted kernel equivalence with separately replayed Sierra receipts. Source extraction and Scarb lowering remain trusted. |
| #174 | [Native replay](../../rs/hc-cli/src/campaign/foundry.py) executes nested calls and cheatcodes inside Foundry. Displayed frames only. |
| #175 | [History](../../rs/hc-cli/src/campaign/history.py) imports opt-in ranking hints with multiplicity. Paired trials cover both SHAKE variants and transfer from Ekubo to BookManager. |
| #176 | [Frontier](../../rs/hc-cli/src/campaign/history.py) includes execution and size objectives. Deployment fees remain unmeasured. |
| #177 | [Search](../../rs/hc-cli/src/campaign/search.py) checkpoints source trials and rechecks completed proof bundles. A killed compiler invocation starts over. The time budget gates new trials. Cache cleanup bounds stored payloads separately. |
| #178 | [Inspection](../../rs/hc-cli/src/campaign/driver.py) supports progress, trial browsing and comparison. Run omissions with `run --recipe ... --ablate`. |
