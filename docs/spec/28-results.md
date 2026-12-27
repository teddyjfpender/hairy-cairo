# 28. Results of the Sierra optimizer work

Measured on 23 and 24 December 2026 on a loaded shared machine, for Cairo 2.22.0. The columns for the default
rules, the front-end versions and the held-out classes are from the code of commit `27ec6141`. The older-rule columns
are from `800d61fc`. Gas is from simulated calls with a budget of 2^40, not from the live network.

**On 377 recorded calls gas falls by 36.30%, and no call gets dearer. Do not expect that for contracts
in general: on 24 other classes, which no setting was chosen on, the median call that succeeds saves
nothing, all of them together save 1.9%, and about half of that is one call. The code of a class also grows, there by
3.4% in total and by up to 11.7%.**

## What "with proof" means here

`hc optimize --contract` keeps a rewrite only if `hc-check` accepts the new program against the
original, for every input and path. [The theorem](25-improvement.md) says: same requests, replies, ending and data, and never more
gas. It has three limits:

- It is about the meaning of Sierra on values. No theorem links it to the CASM. Each of the 12 classes
  also has a complete receipt for its lowering, which is a separate result.
- It stops where the old program runs out of gas. After that the new one can cost more.
- It assumes that a called contract that gets more gas answers the same and returns the rest.

"Without proof" below means `--allow-dearer`, which skips this comparison. The rules `products`,
`divisions`, `reuse`, `joins` and `refund`, which save the most, cannot run that way.

## Gas on the recorded calls

"Default" is the default rule set with the check. "Older rules" are `narrow`, `hash`, `share`, `inline`
and `branches`, the largest set that runs both with and without the check on these contracts.

| Class | Calls | Original | Default, checked | Saved | CASM words | Older rules, checked | Older rules, unchecked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Ekubo Core | 180 | 91,243,238 | 50,991,697 | 44.11% | +4.4% | 76,795,858 | 76,815,008 |
| Clober BookManager | 67 | 43,868,010 | 36,185,740 | 17.51% | -0.5% | 42,145,910 | 42,144,510 |
| Clober Controller | 29 | 29,791,536 | 13,555,746 | 54.50% | -0.9% | 25,222,916 | 25,217,316 |
| Death Mountain renderer | 9 | 2,349,643 | 2,242,573 | 4.56% | +1.1% | 2,264,773 | 2,264,773 |
| Number Guess | 10 | 2,015,488 | 2,010,238 | 0.26% | +2.1% | 2,015,488 | 2,015,488 |
| OpenZeppelin ERC721 | 12 | 2,001,704 | 1,937,804 | 3.19% | -0.1% | 1,974,194 | 1,974,194 |
| OpenZeppelin multisig | 14 | 1,750,370 | 1,729,130 | 1.21% | +0.8% | 1,750,370 | 1,750,370 |
| OpenZeppelin ERC20 | 11 | 1,195,932 | 1,166,042 | 2.50% | +0.2% | 1,168,472 | 1,168,472 |
| Golden Token | 11 | 1,137,103 | 1,085,733 | 4.52% | +2.5% | 1,106,403 | 1,105,903 |
| Vesu V2 | 15 | 1,083,080 | 1,072,620 | 0.97% | +5.8% | 1,083,080 | 1,057,760 |
| Vesu | 14 | 998,410 | 965,030 | 3.34% | +7.3% | 973,090 | 973,090 |
| OpenZeppelin account | 5 | 237,510 | 237,210 | 0.13% | +1.2% | 237,510 | 237,510 |
| **Total** | **377** | **177,672,024** | **113,179,563** | **36.30%** | **+3.0%** | **156,738,064** | **156,724,394** |

- 99.5% of the default saving is in the first three classes, which do much wide arithmetic.
- 297 calls get cheaper and 80 tie. Eight take more VM steps for less gas.
- 14 of the 377 calls panic. The 363 that succeed go from 169,135,397 to 111,053,153 gas (34.3%).
- `joins`, the newest rule, accounts for 2,119,964 gas or 1.2 percentage points. Before it, 170 calls got cheaper,
  three classes saved nothing and the code grew by 0.6%. Now each class saves something, at most 4.6% outside the
  first three, and Vesu grows by 7.3%. Its limits were chosen on these classes.
- The older-rule columns are exploratory runs without a lowering receipt.

## Calls that get dearer

| Rules | With the check | Without the check | Words with | Words without |
| --- | ---: | ---: | ---: | ---: |
| Default | 0 | cannot run | 409,717 | |
| Older rules | 0 | 5, by 400 gas | 404,262 | 409,355 |
| `branches` alone | 0 | 38, by up to 1,600 gas | 403,328 | 407,389 |

The check costs 0.01 percentage points of saving on the older rules: 13,670 gas, or 11.78% against
11.79%. The original classes have 397,656 words.

## Calls on constants

`hc-opt known-calls` runs before `hc optimize` and computes calls whose arguments are all constants. It changes three of the 12
recorded classes. Vesu then saves 7.85% instead of 3.34%, Vesu V2 7.23% instead of 0.97%, and all 377 calls together 36.76%, with the newer rules
`known` and `again` included. No call gets dearer. The other classes do not change, so a token call saves as little as before.
[The benchmark page](../../bench/contracts/REPRICE.md#calls-on-constants) also shows what ordinary calls pay for.

## Classes that no setting was chosen on

They have no recorded calls, so these use synthetic arguments, and many fail early. Nothing gets dearer.

| Classes | Calls that succeed | Gas | Calls that fail | Gas | CASM words |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 other Ekubo | 237 | 9,115,187 to 8,205,642 | 342 | 57,875,044 to 32,856,634 | +3.9% |
| 21 others | 753 | 74,695,021 to 74,023,811 | 254 | 122,642,075 to 88,953,971 | +2.1% |
| All 31 | 990 | 83,810,208 to 82,229,453 | 596 | 180,517,119 to 121,810,605 | +2.8% |

- **The typical saving is close to nothing.** 425 of the 990 calls that succeed get cheaper and 565 tie, so the
  median is 0. Nine of ten save at most 1.2%.
- **One call has about half of the saving**: `maybe_mint_and_place_limit_order` of Ekubo Positions, from 903,072 to
  131,012 gas. The other 989 save 1.0% together.
- Failing calls save much more, 33%, but most of them stop early on arguments that we made up.
- The code grows in 21 of the 31 classes, stays the same in three and shrinks in seven. The worst one is Ekubo Oracle with
  11.7%, whose 20 successful calls save only 1,500 gas in total. **Measure your own calls before you accept longer code.**
- Without `joins`, an earlier run had 23 cheaper calls among these 990, and the code grew by 0.9% and 1.0%.
- Seven of the 21 use an older Sierra version. The checker accepted them, but they could not be run.
- 437 more calls of the 24 classes that ran were dropped, for example because they need another contract.

## Low budgets

350 probes repeat recorded calls with too little gas or just enough. There are more than before `joins`, since each
entry point whose cost changed gets five.

| Outcome | Probes |
| --- | ---: |
| Both programs succeed, none dearer | 11 |
| Only the new one succeeds | 108 |
| Only the old one succeeds | 0 |
| Both fail | 231 |
| of these, the new one uses more gas | 28 |
| of those 28, the effects before the failure differ too | 24 |

The worst case is `claim` on the order book: 702,217 gas in place of 10,000. This is the exception in
the theorem, and the verdict of `hc-check` and the report of `hc optimize` state it.
[The benchmark page](../../bench/contracts/REPRICE.md) has the details.

## Programs from Cairo source

`hc optimize SOURCE --contract` also searches [versions of the front end](../adr/0059-front-versions.md).
[`check_versions.py --all`](../../tools/check_versions.py) ran it on 107 programs of the corpus and the loop workloads
and on one written for this test. Gas is from the VM.

| | Calls | Gas before | Gas after | Cheaper | Dearer | CASM words |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Versions alone | 139 | 28,977,789 | 28,735,139 | 8 | 0 | +0.2% |
| Versions and default rules | 139 | 28,977,789 | 28,462,299 | 24 | 0 | +5.8% |

- **The versions save little on small programs.** A cheaper one was found for 13 programs and kept for 12, but
  only three have a cheaper call. 171,850 of the 242,650 gas are in the program written for the test.
- 19 programs are refused: 15 because each entry point needs a builtin before it withdraws gas, and four because
  they can read their remaining gas.

## Checking time

`hc verify` replays a bundle in 1.4 to 16.9 seconds for each of the 12 classes (median of three). The improvement
checker itself takes 0.4 to 5.2 seconds of that. One replay takes 0.2 to 9.5 seconds for 30 of the 31 other classes.
The last one has a function of 31,521 statements and takes 156 seconds. A full run of all 12 classes, with search, replay,
receipts and calls, took 23 minutes. The search for Ekubo Core takes up to seven minutes, most of it for `refund`.

## Code lines

Without blanks and comments, counted at `800d61fc`. The rows for single packages leave out their tests. "Before" is `4ac1b6ff`. The branch also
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
| (d) Gas savings on Sierra | Refunds, field products, constant divisions, reuse of hashes and storage addresses, and fewer stack moves where paths join | Pushes before calls and in straight code stay. Nothing chooses which values become locals. Reuse stays within one function without loops |
| (e) Front end | `cse`, `dedup` and `params`, and a search over up to 96 versions of a source program (inlining limits and pass orders), priced by the pinned compiler. A kept version is compared with the default output by the checker with the theorem of chapter 25. Recursion limits weigh the prices | The passes stay off in `hc-hs` itself, and there is no proof of the passes as such. No tool reads the value ranges. The recorded contracts arrive as Sierra, so versions do not apply to them. A program without a comparable entry point is refused |
| (f) Branch inlining | A site that can cost more on some path is refused: 38 dearer calls become 0 | It is not in the default set, since it saves only 0.04% alone. `--allow-dearer` still gives the 38 |

On 151 calls of the corpus and the loop workloads, all three front-end passes together, in one fixed order, save 0.14% gas
(4 calls cheaper, none dearer) and 0.55% code.

## Tests at `800d61fc`

These are for the code before `joins` and the front-end versions.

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

- A comparison covers an entry point only if it withdraws gas before it needs a builtin. The contract classes
  here all do, but 15 of the 108 programs above have no such entry point.
