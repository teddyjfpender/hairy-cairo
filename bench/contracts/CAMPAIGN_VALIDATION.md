# Validation of the execution-guided optimizer

[Revision snapshots](campaign-history.json) · [Earlier benchmarks](CAMPAIGN_PROOFS.md) · [Guide](../../docs/guide/campaign.md) · [CLOB time series](https://github.com/teddyjfpender/cairo-clob/blob/ee061eb81d28c7dc4f1fa4af43f292c499f8f8c1/bench/history.json)

## What the order book taught the AMM

Eight BookManager trials on utility code and the tick bitmap produced six
rejections and two losses. No edit was selected. We exported just the
ranking hints and imported them into an empty Ekubo cache. Each arm tried
six branch groups from Ekubo's math package, with seven release builds
including the baseline. The two arms used the same 17 tuning calls and
41 validation calls. Both enforced the gas ceiling on every call.

| Ekubo Core | Training gas | Validation gas | Total | Compiled words |
| --- | ---: | ---: | ---: | ---: |
| Original | 6,647,697 | 22,040,038 | 28,687,735 | 45,740 |
| Cold | 6,621,914 | 22,016,428 | 28,638,342 | 46,226 |
| Informed | 6,156,094 | 21,405,958 | 27,562,052 | 46,511 |

The informed arm saved **3.76%** overall and **2.77%** on validation relative
to cold. It used 285 more words. A prior based only on the rule would leave
the order unchanged within this family. The new profile considers the number
of edits and four indicators for bit operations, division or remainder,
storage-like calls and loops. The third informed trial reached
`u512_mul_u128` in the square-root price math. Cold spent its budget on
bitmap helpers. Both arms rebuilt and measured every candidate. See the
snapshots for timings, per-entry costs, rejected and withheld counts.

This was an exploratory comparison. We inspected earlier runs before
choosing the direction and rule family. A preliminary run mixed earlier
Ekubo observations into its imported hints and was discarded. The recorded
teacher used a fresh CLOB-only cache. Only ranking information crossed into
the new Ekubo cache. The [earlier 0.025% gain](CAMPAIGN_PROOFS.md) measured
the opposite direction with different eligible rules. The new profile also
returned that same modest result when tried in the original direction.
These experiments establish a useful case for learning from rejections.
They do not estimate the typical gain across projects.

## New contract classes

The previous campaign portfolio did not use these five classes. We used
[the LSSVM curve sources](https://github.com/Provable-Games/lssvm2-cairo/tree/ca6c8190bc7ef7d24aa58c5788b3634ef34bcb79)
and [Stark Loot](https://github.com/Provable-Games/stark-loot/tree/141fa91feeeb8005b33c1cc2c1dc35c1c8b10ea6).
Each search ran five source trials followed by a checked Sierra pass.
Every reported winner came from the Sierra pass on the original class.
No source edit improved these five winners. A deployment or production
traffic distribution was not assumed.

| Class | Calls | Tuning gas before → after | Validation gas before → after | Stock words before → after | Total saved |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linear | 12 | 555,400 → 490,860 | 1,110,980 → 773,220 | 3,350 → 3,527 | 24.14% |
| Exponential | 12 | 455,560 → 432,180 | 628,320 → 579,300 | 5,249 → 4,944 | 6.68% |
| XYK | 12 | 424,900 → 424,900 | 849,780 → 849,780 | 2,834 → 2,834 | 0% |
| Loot generator | 15 | 7,981,206 → 7,846,906 | 12,009,054 → 11,807,604 | 23,020 → 23,820 | 1.68% |
| Loot cache | 25 | 4,128,264 → 4,053,344 | 6,204,986 → 6,092,606 | 32,559 → 33,393 | 1.81% |

Curve calls cover buys and sells, zero items and multiple price levels.
Loot calls cover different item IDs, misses, writes and repeat hits.
The generator specifies inputs. The original class supplies the behavioral
reference. These checks test preservation, not economic correctness.
The VM uses high gas budgets and excludes deployment and transaction fees.
The five classes come from two independent repositories. Additional build
attempts on Golden Token and the EVM address registry failed on incompatible
OpenZeppelin dependencies and a pinned Cairo version, respectively. They
are excluded from the table.

## Proof boundaries

* **Storage.** [BookManager](campaign-proofs/book.lean) and
  [Ekubo](campaign-proofs/map.lean) include a Lean induction over all finite
  programs in the storage model. Each read can independently opt into
  reuse. Keys include the contract and address domain. Any opaque effect
  clears the cache. The model handles data-dependent branches, arbitrary
  state transitions, deterministic failed reads, committed events and
  rollback. Actual call traces are checked separately. The CLOB removed
  752 reads in 30 changed trace shapes and Ekubo removed four in three.
  Refinement from arbitrary Cairo to this model and low-gas behavior remain
  assumptions. Storage candidates remain experimental.
* **Arithmetic.** Eleven generated cases cover packed fields, Q96 products,
  an example loan and division by a multiple of 2^128. The last family
  includes direct division, a qualified trait call and explicit return.
  The quotient of a u256 by 2^128 only needs its high limb. When the
  denominator is a larger multiple, divide the high limb by that multiple.
  Across eight calls each, division by 2^128 fell from 75,680 to 25,680 gas and division by 2^160 or 2^192 fell from 75,680 to 37,520. Early tests at shifts 32, 96 and 127 increased gas from 9,460 to 12,663
  per invocation and were rejected. The shipped rule only accepts a zero
  low denominator limb and nonzero high limb.
* **Binding.** Campaigns regenerate the canonical original and candidate
  kernel bodies, rebuild the full release classes from those bodies without
  a build cache and require byte equality with the artifacts being checked.
  Lean checks the extracted arithmetic over its entire domain. The separate
  Sierra verifier starts at the rebuilt candidate. These checks trust the
  mapping from Cairo to the mathematical models, primitive semantics and
  Scarb. They do not verify the compiler itself. Keep sufficient gas for
  both programs, including any fallback withdrawal.

## Reproduce

Follow the [tool and package setup](CAMPAIGN.md) and use a current
Keccak-capable o2-run for Stark Loot. Resolve dependencies in each pinned
package first. Use fresh directories outside the projects. From the
repository root run

```sh
python3 bench/contracts/campaign_proofs.py "$OUT/kernels" --kernels-only
python3 bench/contracts/campaign_holdout.py "$OUT/classes" --curves "$LSSVM" --loot "$LOOT"
python3 bench/contracts/campaign_holdout.py "$OUT/transfer" --book "$BOOK" --scenarios "$SCENARIOS" --ekubo "$EKUBO"
python3 bench/contracts/campaign_history.py HEAD --kernels "$OUT/kernels" --holdout "$OUT/classes" --transfer "$OUT/transfer" --output "$OUT/history.json"
lean bench/contracts/campaign-proofs/book.lean
lean bench/contracts/campaign-proofs/map.lean
```

Use a trusted, clean checkout at the measured revision with the matching
binary. Each snapshot uses the full Git revision as its top-level key.
The collector checks class bindings, compiler binary consistency, comparable
trial inputs and the Sierra audit results. It refuses conflicting replacement
of a revision. Elapsed time includes concurrent local work. Compare gas and
size on identical workload digests and consider timing separately.

## Compare successive CLOB winners

The [selected-class replay](campaign-incumbent.json) compares the classes
archived by the standalone order book at `a4600c4` and `d1e33f9`. Both commits
have the same six scenarios. This comparison uses the experimental read
window. It validates 752 fewer reads on the observed calls. It does not
establish equivalence for arbitrary inputs.

| Entry | Calls | Cheaper | Equal | Dearer | Gas change |
| --- | ---: | ---: | ---: | ---: | ---: |
| make | 367 | 365 | 2 | 0 | −2,203,840 |
| claim | 341 | 341 | 0 | 0 | −15,145,487 |
| cancel | 64 | 0 | 1 | 63 | +3,780 |
| All entries | 1,473 | 706 | 704 | 63 | −17,345,547 |

Each successful cancellation costs 60 more gas. The candidate fails the
per-call gas check against the previous winner even though it passed against
the original baseline. Stock bytecode also grows from 76,276 to 76,556 words.

With both commits available in a local clone and the campaign tools on PATH,
reproduce the snapshot from the Hairy-Cairo root with the following command.

```sh
python3 bench/contracts/campaign_incumbent.py ../cairo-clob > /tmp/incumbent.json
diff -u bench/contracts/campaign-incumbent.json /tmp/incumbent.json
```

The script verifies the archived class digests and scenario bytes. It expects
the gas check to fail and the behavior check to pass. The snapshot keeps
per-entry counts and distinct gas increases. Use `hc campaign compare` with
`--report` for individual call locations.

## What changes at tight gas budgets

[Boundary history](campaign-boundaries.json) records a separate comparison
for each class pair at Hairy-Cairo revision `271223fa`. Some comparisons
reuse the same scenarios and contracts. Totals count executions across
pairs. They are not counts of unique transactions or independent samples.

* `book` compares the original CLOB with the isolated bitmap and projection
  rewrite. `clob` compares the two selected standalone classes above.
* `map`, `ekubo` and `informed` exercise Ekubo Core with different edits.
  The remaining pairs cover reserve storage, lending, packing, dispatch,
  fixed-point arithmetic, division, loops, hashing, the three LSSVM curves
  and two Stark Loot classes. XYK is an unchanged-class control.
* `book`, `clob`, `map` and `reserve` allow removal of duplicate successful
  reads within a read window. Every panic requires exact ordered effects.
  The [CLOB](campaign-proofs/book.lean) and [Ekubo](campaign-proofs/map.lean)
  Lean files apply only to the indicated storage-only pairs and their
  original workloads. The probes are independent execution evidence.

Across 24 comparisons and 3,285 ordinary calls, every pair matched the
configured behavior policy. The standalone CLOB comparison had the 63 gas
regressions documented above. The optional gate passed on XYK and the
three high-limb division cases. It withheld the other 20 pairs.

| Isolated outcome | Count |
| --- | ---: |
| Matching behavior and no gas increase | 1,819 |
| Newly successful | 148 |
| Lost success | 0 |
| Changed panic data or ordered effects | 61 |
| Same panic and effects, higher charge | 25 |
| Total | 2,053 |

The CLOB storage-only rewrite had 14 changed panics and three dearer panics
among 549 probes. The two standalone winners differed on seven of 565
probes, all at FIFO call 81 (zero-based). At 1,984,243 gas both reverted.
The previous winner returned `Out of gas` after 10,000 gas without syscalls.
The newer winner returned `Syscall out of gas` after 217,838 gas, two
execution-info queries and six storage reads. Both rolled back. A caller
that handles panic data can distinguish them. Reproduce the difference
with the first 82 FIFO calls and a fixed gas limit on the final claim.

```sh
python3 bench/contracts/campaign_incumbent.py ../cairo-clob --fifo-revert
```

All 11 current kernel audits reproduced their saved receipts. The checks
cover extracted arithmetic under the recorded assumptions and the subsequent
Sierra step. A sufficient-gas assumption still matters. Newly successful calls
can commit where the original reverted, even for a sound arithmetic rewrite.
These samples do not prove preservation across every gas budget.

For each pair use the original ordered training and validation scenarios
in one comparison. For example, after running the kernel benchmark above,
the following commands compare the five-lane kernel. Use a fresh report
directory. A completed report can record a failed comparison.

```sh
mkdir "$OUT/reports"
run="$OUT/kernels/lanes43"
inputs="$OUT/kernels/fixtures"
before=$(jq -r .baseline.sha "$run/result.json")
after=$(jq -r .choices.fastest "$run/result.json")
hc campaign compare "$run/objects/$before" \
  "$run/frontier/$after/class.contract_class.json" \
  --scenario "$inputs/lanes43-train.json" --scenario "$inputs/lanes43-check.json" \
  --gas-boundaries --report "$OUT/reports/lanes43.json" || test "$?" = 1
test -s "$OUT/reports/lanes43.json"
python3 bench/contracts/campaign_boundaries.py "$(git rev-parse HEAD)" \
  "$OUT/boundaries.json" "$OUT"/reports/*.json
```

Use the measured implementation commit when collecting historical results.
The collector keeps one location per kind of difference and rejects
duplicate revisions. Keep the original reports to inspect every location.
For storage-only campaigns select `.experimental_choices.fastest` and add
`--storage-model`. See the [guide](../../docs/guide/campaign.md#probe-tight-gas-budgets)
for probe selection, exclusion rules and limits.
