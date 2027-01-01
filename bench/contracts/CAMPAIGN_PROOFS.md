# Execution-guided optimization on Cairo 2.22.0

[Latest validation and transfer experiments](CAMPAIGN_VALIDATION.md) · [History by compiler revision](campaign-history.json)

[Machine results](campaign-proof-results.json) · [Earlier portfolio](CAMPAIGN.md) · [CLI guide](../../docs/guide/campaign.md)

## The order book

Adding two generated storage edits to the [previous winner](CLOB_SEARCH.md)
and running the Sierra pass again saved **30.83%** over the original.
The improvement over the previous winner was 17,345,547 gas (1.13%).
The new class uses 76,556 stock compiled words, up from 65,871 on the
original. That leaves 5,364 words under the configured limit.

| BookManager in the runner | Calls | Original gas | Combined gas | Cheaper | Tied |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tuning | 113 | 91,344,790 | 59,777,775 | 104 | 9 |
| Validation | 1,360 | 2,094,747,790 | 1,452,321,954 | 1,348 | 12 |
| Total | 1,473 | 2,186,092,580 | 1,512,099,729 | 1,452 | 21 |

The projection edit passes an already fetched order unit to a specialized
claim helper. The bitmap edit reuses an earlier lookup in the make path.
The combined class removed 752 of 36,595 reads. All measured calls passed
the behavioral checks and the per-call gas ceiling. The runner includes
setup and reverts. Validation participates in selection. These workloads
are reused across iterations and cannot estimate performance on unseen traffic.

The original release package uses an older snforge_std. For a separate
cross-check we substituted both exact release classes into the
[standalone CLOB test harness](https://github.com/teddyjfpender/cairo-clob/tree/a4600c47bece7d35e291d1041d45b802ace5ae44).
Across all three claim tests, Foundry L2 gas for 72 root calls fell from
70,499,554 to 61,784,883 (12.36%). Each child frame was checked separately.
These totals include other contracts. Keep them separate from runner gas.
No network deployment or end-to-end transaction fees were measured.

The Sierra checker covered 67 entries starting from the patched release
class. Only Sierra is optimized after compilation. The source edits remain
experimental. The Lean storage theorem checks that removing identical
successful reads within a read-only window preserves the ordered state
transitions and rollback for the 30 observed trace shapes. It assumes
the host trace is faithful and reads are deterministic at sufficient gas.
It cannot rule out a different gas threshold or effect on a new path.
Keep strict syscall equality by default. Address calculation reuse could
preserve that stricter condition. Combining writes would require separate
failure, charge and rollback checks.

## Separate proof runs

The first eight rows each had an independently rechecked Lean theorem for
the extracted arithmetic kernel, Z3 checks and a Sierra receipt. The last
two isolate the new storage edits without the Sierra optimization pass.
Totals include tuning and validation. All counts, timings, splits,
tool digests and proof scopes are in the machine results.

| Case | Calls | Gas before → after | Stock words before → after |
| --- | ---: | ---: | ---: |
| 62-bit fields | 7 | 403,824 → 197,904 | 606 → 707 |
| 43-bit fields and helper | 7 | 491,780 → 225,925 | 606 → 772 |
| 31-bit fields | 7 | 844,680 → 309,988 | 631 → 967 |
| Explicit bitwise and division traits | 7 | 393,344 → 197,904 | 602 → 707 |
| Q96 product in a local variable | 5 | 123,900 → 83,670 | 589 → 841 |
| Q96 explicit traits | 5 | 123,900 → 83,670 | 589 → 841 |
| Q96 operators | 5 | 123,900 → 83,670 | 589 → 841 |
| Loan fixture | 9 | 451,290 → 416,160 | 1,423 → 1,654 |
| Ekubo map reuse, four reads removed | 58 | 28,687,735 → 28,411,475 | 45,740 → 46,276 |
| BookManager storage alone | 1,473 | 2,186,092,580 → 2,153,935,871 | 65,871 → 66,227 |

The eight cases include purpose-built variations of two kernel families.
The compiler resolves the enclosing project and compares the reachable
function graph to a closed primitive reference before and after rewriting.
Lean checks all inputs of the extracted model, including arithmetic panic.
Cairo extraction, primitive semantics, compiler lowering and sufficient gas
remain assumptions. No theorem covers arbitrary source, plugin expansion,
the full order book or arbitrary trait implementations.

## Discovery and learning

Native replay on the standalone checkout retained all six admin and three
claim tests. The claim traces contained 126 frames including 54 nested calls.
The original tests exercised cheatcodes directly. An initial branch grouping
candidate failed on call 15 of the success test when make increased from
8,250,961 to 8,258,161 gas. The gate rejected it. This comparison uses
Foundry's displayed values and test assertions. It cannot certify hidden
storage changes.

Six Ekubo math trials supplied ranking hints for a separate five-trial
BookManager search. Both arms used the same optimizer, unconstrained
entry weights, fresh campaign caches and six builds including the baseline.

| Arm | First training gain | Elapsed | Rejected / withheld | Final gas | Words |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cold | 26.47 s | 94.50 s | 0 / 4 | 2,186,092,580 | 65,871 |
| Informed | 29.64 s | 69.48 s | 3 / 1 | 2,185,549,960 | 65,954 |

The cold run retained the original after validation. The informed run
saved 542,620 gas (0.025%) at a cost of 83 words. An earlier pair selected
the same classes. This is weak evidence for transfer. The arms ran in
sequence on a shared machine with other jobs and a shared dependency
cache. Timing differences cannot establish a general speedup.

## Reproduce

Use the [portfolio setup](CAMPAIGN.md) with matching hc and hc-oracle,
stock o2-run, hc-check, Z3, Lean 4.37.1 and Foundry 0.63.0. Set HC_LEAN
to the Lean executable if needed. Use the prepared BookManager package,
six stress scenarios, standalone test workspace and Ekubo at
195e0c0df5f9f751f51395d1854b5259a7b0a0b0. Use fresh output directories
outside these packages. From the repository root run

```sh
python3 bench/contracts/campaign_proofs.py proofs --ekubo "$EKUBO" --book "$BOOK" --scenarios "$SCENARIOS"
python3 bench/contracts/campaign_stack.py combined --book "$BOOK" --scenarios "$SCENARIOS" --claims "$STANDALONE"
python3 bench/contracts/campaign_cross.py transfer --book "$BOOK" --scenarios "$SCENARIOS" --ekubo "$EKUBO"
```

For a self-contained first run, use `campaign_proofs.py proofs --kernels-only`.
The combined run saves the generated patch, class, receipt, state theorem
and measurements. The optional claims step needs the standalone checkout.
The historical transfer run shared rule, shape, Scarb version and outcome. New exports also include coarse operation features.
