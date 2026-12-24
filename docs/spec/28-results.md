# 28. Results of the Sierra optimizer work

Measured on 23 and 24 December 2026 at commit `800d61fc`, on a loaded shared machine, for Cairo
2.22.0. Gas is from simulated calls with a budget of 2^40, not from the live network.

**On 377 recorded calls gas falls by 35.11%, and no call gets dearer. Do not expect that for contracts
in general: on 24 other classes, which no setting was chosen on, most calls that succeed save nothing.**

## What "with proof" means here

`hc optimize --contract` keeps a rewrite only if `hc-check` accepts the new program against the
original, for every input and path. [The theorem](25-improvement.md) says: same requests, replies, ending and data, and never more
gas. It has three limits:

- It is about the meaning of Sierra on values. No theorem links it to the CASM. Each of the 12 classes
  also has a complete receipt for its lowering, which is a separate result.
- It stops where the old program runs out of gas. After that the new one can cost more.
- It assumes that a called contract that gets more gas answers the same and returns the rest.

"Without proof" below means `--allow-dearer`, which skips this comparison. The rules `products`,
`divisions`, `reuse` and `refund`, which save the most, cannot run that way.

## Gas on the recorded calls

"Default" is the default rule set with the check. "Older rules" are `narrow`, `hash`, `share`, `inline`
and `branches`, the largest set that runs both with and without the check on these contracts.

| Class | Calls | Original | Default, checked | Saved | CASM words | Older rules, checked | Older rules, unchecked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Ekubo Core | 180 | 91,243,238 | 52,453,701 | 42.51% | -1.2% | 76,795,858 | 76,815,008 |
| Clober BookManager | 67 | 43,868,010 | 36,381,430 | 17.07% | -1.7% | 42,145,910 | 42,144,510 |
| Clober Controller | 29 | 29,791,536 | 13,847,596 | 53.52% | -4.8% | 25,222,916 | 25,217,316 |
| Death Mountain renderer | 9 | 2,349,643 | 2,333,083 | 0.70% | -0.4% | 2,264,773 | 2,264,773 |
| Number Guess | 10 | 2,015,488 | 2,015,488 | 0.00% | +1.0% | 2,015,488 | 2,015,488 |
| OpenZeppelin ERC721 | 12 | 2,001,704 | 1,974,064 | 1.38% | -0.5% | 1,974,194 | 1,974,194 |
| OpenZeppelin multisig | 14 | 1,750,370 | 1,744,710 | 0.32% | -0.9% | 1,750,370 | 1,750,370 |
| OpenZeppelin ERC20 | 11 | 1,195,932 | 1,168,262 | 2.31% | -1.0% | 1,168,472 | 1,168,472 |
| Golden Token | 11 | 1,137,103 | 1,086,753 | 4.43% | +1.4% | 1,106,403 | 1,105,903 |
| Vesu V2 | 15 | 1,083,080 | 1,083,080 | 0.00% | +2.7% | 1,083,080 | 1,057,760 |
| Vesu | 14 | 998,410 | 973,850 | 2.46% | +4.4% | 973,090 | 973,090 |
| OpenZeppelin account | 5 | 237,510 | 237,510 | 0.00% | -0.7% | 237,510 | 237,510 |
| **Total** | **377** | **177,672,024** | **115,299,527** | **35.11%** | **+0.6%** | **156,738,064** | **156,724,394** |

- 99.8% of the default saving is in the first three classes, which do much wide arithmetic.
- 170 calls get cheaper and 207 tie. Nine take more VM steps for less gas.
- 14 of the 377 calls panic. The 363 that succeed go from 169,135,397 to 113,151,117 gas (33.1%).
- The renderer and Vesu are cheaper with the older rules, because inlining is not in the default set.
- The older-rule columns are exploratory runs without a lowering receipt.

## Calls that get dearer

| Rules | With the check | Without the check | Words with | Words without |
| --- | ---: | ---: | ---: | ---: |
| Default | 0 | cannot run | 399,865 | |
| Older rules | 0 | 5, by 400 gas | 404,262 | 409,355 |
| `branches` alone | 0 | 38, by up to 1,600 gas | 403,328 | 407,389 |

The check costs 0.01 percentage points of saving on the older rules: 13,670 gas, or 11.78% against
11.79%. The original classes have 397,656 words.

## Classes that no setting was chosen on

They have no recorded calls, so these use synthetic arguments, and many fail early. Nothing gets dearer.

| Classes | Calls that succeed | Gas | Calls that fail | Gas | CASM words |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 other Ekubo | 237 | 9,115,187 to 8,362,097 | 342 | 57,875,044 to 32,456,762 | +0.9% |
| 21 others | 753 | 74,695,021 to 74,631,251 | 254 | 122,642,075 to 89,379,411 | +1.0% |

- The whole Ekubo saving on calls that succeed is **one call**. The other 236 tie. In the second group
  22 of 753 save something, 0.1% in total.
- Seven of the 21 use an older Sierra version. The checker accepted them, but they could not be run.
- 437 more calls were dropped, for example because they need another contract.

## Low budgets

155 probes repeat recorded calls with too little gas or just enough.

| Outcome | Probes |
| --- | ---: |
| Both programs succeed, none dearer | 4 |
| Only the new one succeeds | 64 |
| Only the old one succeeds | 0 |
| Both fail | 87 |
| of these, the new one uses more gas | 20 |
| of those 20, the effects before the failure differ too | 18 |

The worst case is `claim` on the order book: 703,707 gas in place of 10,000. This is the exception in
the theorem. [The benchmark page](../../bench/contracts/REPRICE.md) has the details.

## Checking time

`hc verify` replays a bundle in 1.4 to 18.8 seconds for each of the 12 classes (median of three), and in
0.6 to 10.4 seconds for 30 of the 31 other classes. The last one has a function of 31,521 statements and
takes 165 seconds. A full run of all 12 classes, with search, replay, receipts and calls,
took 41 minutes next to the test gate.

## Code lines

Without blanks and comments. The rows for single packages leave out their tests. "Before" is `4ac1b6ff`. The branch also
merged other work since then, so the last three rows are not the cost of this work alone.

| Component | Before | After |
| --- | ---: | ---: |
| The four files with operation tables | 9,908 | 1,702 |
| Haskell Sierra package and backend | 6,993 | 4,681 |
| Rust backend | 12,149 | 8,972 |
| Shared operation descriptions | 0 | 1,735 |
| Comparison with the pinned compiler (`hc-conform`) | 2,624 | 3,973 |
| Contract rules and engine (part of `hc-cli`) | 3,075 | 6,124 |
| Off-chain rules (`hc-opt`) | 6,074 | 6,194 |
| Front end | 19,562 | 19,891 |
| Improvement theorem and its checker (Lean) | 0 | 6,611 |
| All of `spec/` and `checker/` | 126,862 | 156,451 |
| `tools/` | 58,068 | 62,981 |
| Repository | 261,776 | 298,591 |

The shared descriptions made the backends smaller. The one engine did not: it has four new rules and
a search, and the off-chain rules kept their size.

## What is delivered

| Item | Delivered | Not delivered |
| --- | --- | --- |
| (a) One description per operation | All 288 operations, read by both backends, compared with the pinned compiler. 277 give a Lean goal, 251 of them proved (48 only for result sizes) | 26 goals are open and 11 operations have none. Both backends still have their own code for stores, calls, dictionaries and similar |
| (b) One optimizer | `hc optimize`, one search and one certificate. Six programs are gone, and `hc-opt` only proposes | Contract and off-chain rules are two tables, on Sierra and on CASM. Some off-chain checkers have no semantic theorem. The Falcon benchmark was not repeated, since its sources are missing here |
| (c) Remove Cairo 2.19.6 | Done. Every tool refuses other releases | |
| (d) Gas savings on Sierra | Refunds, field products, constant divisions, reuse of hashes and storage addresses | Fewer stack moves: only `share`, which saves 0.01%. Nothing changes the layout of locals. Reuse stays within one function without loops |
| (e) Front end | `cse`, `dedup` and `params`, off by default, and value ranges and loop limits in a side file | No pass uses the ranges, and nothing here is proved. There is no search over many front-end versions: the engine only searches rule sites and prices them with the pinned compiler. The recorded contracts do not go through this front end |
| (f) Branch inlining | A site that can cost more on some path is refused: 38 dearer calls become 0 | It is not in the default set, since it saves only 0.04% alone. `--allow-dearer` still gives the 38 |

On 151 calls of the corpus and the loop workloads, all three front-end passes together save 0.14% gas
(4 calls cheaper, none dearer) and 0.55% code.

## Tests at this commit

- `make check` passed as a whole (exit code 0, three hours): lint, builds with warnings as errors, axiom
  audit, all tests, conformance, coverage and target classes. `hlint` and `ormolu` are not installed
  here, so their two checks were skipped.
- Mutations refused in that run include 908 of the sources, 883 of the mathematics, 5,691 of the shared
  descriptions, 1,585 registry certificates, 1,635 lowering forgeries and 142 rewrite witnesses. The
  improvement checker refused 148 changed programs and 6 dearer sites, and 768 runs agreed with Cairo.
- The loop suite, which is not part of `make check`, tried 3,927 mutants. Two were accepted, and neither
  changed a result.
- All 377 calls and 155 probes give reports identical to the saved ones.
- The release gate still fails, as [before](release-status.md): 1,102 open lines in the default view.

## Known faults

- For at least one valid program, `hc-hs compile-cairo` writes Sierra that the pinned compiler refuses with
  "Inconsistent references annotations". It fails closed, and the fault is older than this work.
- All 11 programs of the hairy-cairo parity arm of `hc-bench` fail to compile with
  "unexpected cycle in gas dependencies". The older
  figures of that arm in `bench/results/parity-cairo0.json` cannot be reproduced now.
