# Metered Sierra with recomputed costs

This experiment optimizes Sierra before compiling it with the stock
Cairo 2.22.0 class compiler. It uses
`hc optimize --contract`. A new
class can have a different class hash, gas balance and panic threshold.
The [original-charge experiment](README.md) changes CASM under an
unchanged gas table and answers a different question.

## Results

The recorded workloads contain 377 simulated calls on 12 classes. They
are weighted by the actual steps and charges of those calls. Both sides
ran from identical initial state at a budget of 2^40 per call. The same
status, return or panic data, syscall counts, ordered host effects and
individual syscall charges were required for every pair.

| Workload | Calls | Stock steps | Rewritten steps | Stock gas | Rewritten gas | Gas saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Ekubo Core](ekubo-repriced.json) | 180 | 253,509 | 215,133 | 91,243,238 | 76,834,658 | 15.79% |
| [Other contracts](ecosystem-repriced.json) | 101 | 49,194 | 47,794 | 12,769,240 | 12,547,560 | 1.74% |
| [Prediction market](clob-repriced.json) | 96 | 321,200 | 300,977 | 73,659,546 | 67,361,826 | 8.55% |
| Total | 377 | 623,903 | 563,904 | 177,672,024 | 156,744,044 | 11.78% |

Gas fell on 123 calls and tied on 254. Steps fell on 99 and tied on
278. Across the 377 pairs, range checks fell from 113,044 to 97,984
and memory holes from 326,550 to 245,073. There is a size cost. The
12 whole classes grew from 397,656 to 406,534 words of CASM and from
165,665 to 170,310 felts of serialized Sierra.

The ten successful Core swaps took 118,064 → 91,448 steps (22.54% less),
33,297,282 → 26,250,342 runner gas (21.16% less), 21,973 → 14,962 range
checks and 94,722 → 72,066 memory holes. Core used 48 product
specializations and two storage address reuses. Its class grew by 159
words. In a pilot, also inlining helpers raised the charge on five panic
calls by 400 each. The reported Core run leaves both inlining passes off.
The settings are selected from these workloads. This is not a held-out
benchmark or an all-path improvement guarantee.

The same four optional passes were enabled for all other classes.
Gas fell by 3.61% on the Death Mountain renderer, 2.74% on Golden Token,
2.54% on Vesu SingletonV2, 2.34% on Vesu Pool, 2.30% on OpenZeppelin
ERC20 and 1.37% on ERC721. Number Guess, the regular OpenZeppelin
account and its multisig mock tied. [Order-book results](CLOB.md)
include the state and settlement assumptions.

## Refusing sites that can cost more

`hc optimize --contract` keeps a call site only if [the improvement checker](../../docs/spec/25-improvement.md)
accepts the program against the original, on every path. The table repeats the 377 calls with one
pass at a time. These are exploratory runs (`--explore`), so they carry no lowering receipt.

| Rewrite | Gas without the check | Dearer calls | Gas with the check | Dearer calls | CASM words with the check |
| --- | ---: | ---: | ---: | ---: | ---: |
| None | 177,672,024 | | 177,672,024 | | 397,656 |
| `narrow` | 156,951,074 | 0 | 156,975,634 | 0 | 398,941 |
| `branches` | 177,644,584 | 38 | 177,601,394 | 0 | 403,328 |
| Both, with `inline` | not measured | | 156,885,164 | 0 | 407,089 |
| `narrow`, `refund` | not available | | 126,382,977 | 0 | 428,943 |
| All four | not available | | 126,811,647 | 0 | 436,964 |

The check refuses one product site, in the Vesu V2 pool, which can cost up to 4,290 more gas on
another path. All 24,560 gas that this class had saved depends on that site. The verdict is about
the meaning of Sierra on values and does not cover the compilation to CASM.

### Unused gas of cheaper branches

`refund` ([ADR 0052](../../docs/adr/0052-refund-branches.md)) saves 30,592,657 gas on top
of the narrow products, 17.2% of the original gas. All of it is in three classes.

| Class | Original | With narrow products | And refunds | CASM words |
| --- | ---: | ---: | ---: | ---: |
| Ekubo Core | 91,243,238 | 76,834,658 | 55,709,271 | 45,740 to 49,252 |
| Clober Controller | 29,791,536 | 25,222,916 | 17,432,646 | 29,646 to 31,128 |
| Clober BookManager | 43,868,010 | 42,204,080 | 40,527,080 | 65,871 to 73,437 |

A model of the recorded branches predicted 25.3 million for helpers without the counter. The rest
comes from branches of functions that already hold it. For Ekubo's `tick_to_sqrt_ratio` alone, the
model predicted 9,540,911 and the measured saving is 9,760,861.

- No call costs more than in the original program. Nine cost more than with narrow products alone, by
  at most 2,000 gas, because the refunds spend part of that saving on their stores.
- The other nine classes gain nothing on these calls and still grow by 6.0% to 10.4%. A user should
  measure a class before accepting the longer code. The total grows by 7.9%.
- Inlining before the refunds uses up some of the slack, so all four together save less.
- Search and measurement took 17 minutes for all twelve classes on a loaded machine. One replay took
  up to 14 seconds.

In 678 isolated probes at budgets from half the new charge upwards, 172 succeed in both programs, 31
only in the new one and none only in the old one. No probe that succeeds in both costs more. Two
joint panics have different error data.

The settings were chosen on these classes. The checker also accepted 3,489 refund sites in 29 of 30
other classes and refused 223, with 5.3% more code. The harness can run 21 of these, since the
others use an older Sierra version. There are no recorded calls for them, so each public function got
synthetic arguments. A further 212 trials were dropped, because they call another contract or
cannot start with their budget. Results and effects agree in all 6,850 calls, and none costs more. Only 247 calls
succeed. Their gas falls from 15,170,469 to 14,426,399, all in Ekubo Positions. The failing calls
save far more, but they mostly stop while decoding arguments and say little about real use. Of 1,128
probes at tight budgets, none succeeds only in the old program.

### All passes together

Four more passes work with the check: `products` computes wide products in the field where
ranges allow it, `divisions` ([ADR 0053](../../docs/adr/0053-constant-divisions.md)),
`reuse` ([ADR 0054](../../docs/adr/0054-reuse-hashes.md)) and `joins`
([ADR 0058](../../docs/adr/0058-joins.md)). `refund` now leaves
out sites that do not pay for their code. Each row is a run of the 377 calls with
the check on. No call costs more in any of them.

The last row and the table by class come from full runs of `hc optimize --contract` with its default rules, saved in
[contracts-never-dearer.json](contracts-never-dearer.json) and
[clob-never-dearer.json](clob-never-dearer.json). All 12 classes have a complete receipt for the
lowering of the new Sierra to CASM. The other rows are exploratory (`--explore`) and have none.
The improvement theorem compares the old and the new Sierra on values, and the receipt compares the new
Sierra with its CASM. One theorem now joins them: `hc certify NEW --original OLD` gives the claim
`optimized-to-original` ([chapter 25](../../docs/spec/25-improvement.md#256-from-the-casm-of-the-new-program-to-the-old-one)).
What is proved and what is measured are still two things:

- **Proved**, under the premises that the report lists: every accepted run of the CASM of the new class makes the
  same requests and gives the same results as a run of the Sierra of the original. It never has less gas left, up to where the
  original runs out of gas.
- **Measured**: how much a call saves. No theorem gives an amount. All tables on this page are measurements with
  the prices of the pinned testing VM. They are not fees of a network.

| Rewrite | Gas | Saved | CASM words |
| --- | ---: | ---: | ---: |
| `narrow` | 156,975,634 | 11.65% | 398,941 |
| `products` | 154,386,694 | 13.11% | 398,132 |
| Both products | 149,995,334 | 15.58% | 399,241 |
| `divisions` | 167,903,264 | 5.50% | 390,261 |
| `reuse` | 174,888,200 | 1.57% | 395,831 |
| `hash` | 177,544,574 | 0.07% | 397,034 |
| `share` | 177,660,524 | 0.01% | 397,639 |
| `refund` | 171,841,328 | 3.28% | 406,421 |
| `narrow`, `refund` | 127,473,527 | 28.25% | 409,127 |
| All but `hash` and `joins` | 115,299,527 | 35.11% | 399,865 |
| All but `hash` | 113,179,563 | 36.30% | 409,717 |

`share` finds little to do. `joins` removes pushes and jumps where paths meet.
`reuse` covers what `hash` finds and more.

| Class | Original | All passes | Saved | CASM words |
| --- | ---: | ---: | ---: | ---: |
| Ekubo Core | 91,243,238 | 50,991,697 | 44.11% | 45,740 to 47,737 |
| Clober BookManager | 43,868,010 | 36,185,740 | 17.51% | 65,871 to 65,512 |
| Clober Controller | 29,791,536 | 13,555,746 | 54.50% | 29,646 to 29,371 |
| Death Mountain renderer | 2,349,643 | 2,242,573 | 4.56% | 15,167 to 15,333 |
| Number Guess | 2,015,488 | 2,010,238 | 0.26% | 35,777 to 36,517 |
| OpenZeppelin ERC721 | 2,001,704 | 1,937,804 | 3.19% | 13,866 to 13,859 |
| OpenZeppelin multisig | 1,750,370 | 1,729,130 | 1.21% | 10,787 to 10,870 |
| OpenZeppelin ERC20 | 1,195,932 | 1,166,042 | 2.50% | 8,604 to 8,617 |
| Golden Token | 1,137,103 | 1,085,733 | 4.52% | 32,648 to 33,476 |
| Vesu V2 | 1,083,080 | 1,072,620 | 0.97% | 62,881 to 66,507 |
| Vesu | 998,410 | 965,030 | 3.34% | 70,551 to 75,729 |
| OpenZeppelin account | 237,510 | 237,210 | 0.13% | 6,118 to 6,189 |

- Gas falls on 297 calls and ties on 80. Eight calls take more steps for less gas.
- The earlier refund pass added 6% to 10% of code to classes that gained nothing. The largest growth
  is now 7.3%, in Vesu, of which `joins` adds 2.9 points. The thresholds were set after looking at these classes: a stricter rule for
  branches that panic gave up 5.4 million gas on the failing Ekubo calls.
- All 12 replays with `hc verify` pass, in 1.4 to 16.9 seconds. The improvement checker itself takes
  0.4 to 5.2 seconds. The machine was loaded.
- The claim stops where the old program runs out of gas. After that the new one may run on and cost
  more. In 350 isolated low-budget probes, 108 succeed only in the new program and none only in the old
  one. No probe that succeeds in both costs more, but some that fail in both do: nine of 75 on the two
  order-book classes, for example 702,217 gas in place of 10,000, and seven of those also differ in
  their effects on the host.
- The [documentation](https://docs.starknet.io/learn/cheatsheets/chain-info) of Starknet 0.14.4 allows
  81,920 felts of bytecode and 4,089,446 bytes for the Sierra class (read on 23 December 2026). The
  largest class here has 75,729 words, which leaves 7.6% of the limit.

### The recorded swaps, with the claim for the same class

`make swaps EKUBO_CLASSES=DIR EKUBO_DATA=DIR` repeats this section. It optimizes the public Ekubo Core class, asks `hc certify NEW
--original OLD` for the claim `optimized-to-original`, and runs all 180 recorded calls on both classes. Every
result, request and effect has to be equal. The claim was reached, no call costs more, and the ten successful swaps
save 42% to 59% of their gas:

| Swap | Gas before | Gas after | Saved | Steps before | Steps after |
| --- | ---: | ---: | ---: | ---: | ---: |
| ekubo-in0 | 2,612,604 | 1,179,261 | 54.9% | 8,932 | 6,358 |
| ekubo-in1 | 1,760,784 | 1,021,294 | 42.0% | 7,745 | 5,260 |
| ekubo-out0 | 2,175,035 | 1,073,185 | 50.7% | 8,389 | 5,741 |
| ekubo-out1 | 3,026,755 | 1,236,872 | 59.1% | 9,154 | 6,420 |
| ekubo-cross-in0 | 4,057,032 | 1,725,206 | 57.5% | 13,530 | 9,183 |
| ekubo-cross-out0 | 3,199,379 | 1,565,539 | 51.1% | 12,613 | 8,281 |
| ekubo-cross-in1 | 3,212,039 | 1,519,759 | 52.7% | 12,141 | 7,885 |
| ekubo-cross-out1 | 4,069,692 | 1,657,216 | 59.3% | 12,858 | 8,581 |
| ekubo-multi-in0 | 5,022,379 | 2,218,423 | 55.8% | 17,203 | 12,199 |
| ekubo-multi-in1 | 4,161,583 | 1,972,223 | 52.6% | 15,499 | 10,512 |
| **all** | 33,297,282 | 15,168,978 | 54.4% | 118,064 | 80,420 |

| Rewrite | Accepted by | Functions changed | Of these run by the swaps | Gas of the swaps after it |
| --- | --- | ---: | ---: | ---: |
| none | | | | 33,297,282 |
| `products` | `hc-check sierra-improves` | 3 | 2 | 26,454,962 |
| `narrow` | `hc-check sierra-narrow` | 3 | 3 | 24,356,862 |
| `divisions` | `hc-check sierra-improves` | 2 | 2 | 24,062,802 |
| `share` | `hc-check sierra-share` | 1 | 1 | 24,051,302 |
| `reuse` | `hc-check sierra-improves` | 13 | 3 | 23,987,772 |
| `again` | `hc-check sierra-improves` | 9 | 5 | 23,808,062 |
| `joins` | `hc-check sierra-improves` | 38 | 20 | 23,412,322 |
| `refund` | `hc-check sierra-improves` | 35 | 19 | 15,168,978 |
| `traces` | `hc-check sierra-traces` | 0 | 0 | 15,168,978 |

- The premises of the claim are `same_network`, `typed_caller`, `field_addresses`, `operation_types`, `open_types` ([what they say](../../docs/assumptions.md#original)).
- The class files have the SHA-256 `abcbb97179466f594f2d7675148331fb32fd79266e3fd5107b39f9e801471a27` (original) and
  `9ee0cab34d8196da0705c532f726577dac280c1d4963abda7fe0ae68b673100e` (optimized). [swaps.json](swaps.json) has all rows.
- The checkers in the second table accept a step inside `hc optimize`. The claim does not depend on them: it
  comes from one comparison of the last class with the original.
- `refund` gives most of the saving. A swap pays in advance for the dearest way through each function, and this rule gives
  back what the taken way did not use.
- All 180 calls take 91,243,238 → 50,832,767 gas. The table above has 50,991,697, from an older run. Since then the rule
  `again` was added, and `reuse` finds 16 places instead of 15.

### What ordinary calls pay for

[`spending.py`](spending.py) splits the measured gas of each successful call by the operation that took it. The groups add
up to the gas of the call. "Gas after" is for the current rules with [calls on constants](#calls-on-constants) computed first.

| Successful calls | Number | Gas before | Gas after | Of it requests | Of it hashes | Of it arithmetic, conversions | Of it arrays, arguments | Of it moves, calls | Of it gas tests, unused |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ERC20 `transfer` | 1 | 196,330 | 184,650 | 81% | 6% | 3% | 1% | 9% | 1% |
| ERC20 `transfer_from` | 1 | 306,170 | 294,250 | 76% | 10% | 3% | 1% | 9% | 0% |
| ERC20 `approve` | 1 | 76,430 | 76,430 | 72% | 13% | 2% | 2% | 9% | 1% |
| Account | 5 | 237,510 | 237,210 | 51% | 5% | 13% | 3% | 25% | 4% |
| Multisig | 14 | 1,750,370 | 1,726,230 | 70% | 15% | 4% | 1% | 8% | 2% |
| ERC721 | 12 | 2,001,704 | 1,937,804 | 52% | 12% | 17% | 2% | 14% | 3% |
| Golden Token | 11 | 1,137,103 | 1,085,733 | 70% | 8% | 7% | 1% | 11% | 1% |
| Number Guess | 10 | 2,015,488 | 1,996,918 | 66% | 5% | 6% | 2% | 17% | 4% |
| Vesu | 14 | 998,410 | 920,070 | 26% | 6% | 45% | 3% | 16% | 4% |
| Vesu V2 | 15 | 1,083,080 | 1,004,740 | 33% | 4% | 41% | 2% | 16% | 3% |
| Renderer | 9 | 2,349,643 | 2,238,133 | 31% | 8% | 27% | 1% | 31% | 3% |

- **Requests** are system calls: storage, events and the account interface. Their order, number and data must stay the
  same, so no rewrite that the checker accepts can lower this part. For an ERC20 `transfer` it is 81%.
- **Hashes** are for storage addresses. `reuse` already computes equal ones once.
- **The rest** is the most that a rewrite of Sierra could avoid: 13% of a `transfer`, 14% of a `transfer_from` and 15% of an `approve`.
  Most of it moves values to where the next request or call needs them. The checks of arguments and of the balance must stay too.
- Vesu and the renderer still have much arithmetic. In Vesu the largest item left is a division of a `u512` by a constant,
  about 20,000 gas in each `calculate_debt`. The checker has no theorem for that long division yet.

So a cheaper token needs fewer requests: another storage layout or fewer events in the *source*. That changes
the contract, and no optimizer can do it under the same promise.

### Calls on constants

`hc-opt known-calls` computes calls whose arguments are all constants, such as `SCALE * SCALE`, before `hc optimize`
runs ([chapter 27](../../docs/spec/27-optimizer.md#calls-on-constants)). It found one in Vesu, three in Vesu V2, one in the
Clober Controller, and none in the other nine classes. `reprice.py --known-calls` measured the 377 calls again:

| Class | Original | `hc optimize` alone | With known calls | Saved |
| --- | ---: | ---: | ---: | ---: |
| Vesu | 998,410 | 965,030 | 920,070 | 7.85% |
| Vesu V2 | 1,083,080 | 1,072,620 | 1,004,740 | 7.23% |
| Clober Controller | 29,791,536 | 13,358,646 | 13,106,016 | 56.01% |
| All 12 | 177,672,024 | | 112,365,349 | 36.76% |

- One `calculate_debt` of Vesu falls from 76,130 to 63,580 gas. Without the new step it was 74,820.
- No call costs more than with the original class. All results, requests and effects are equal. Each new class has a complete lowering
  receipt.
- `hc certify NEW --original OLD` gives `optimized-to-original` for the three classes that the step changed. The premises are the five of
  [the swaps](#the-recorded-swaps-with-the-claim-for-the-same-class). [known-calls.json](known-calls.json) has them with the SHA-256 of both classes.
  [These commands](#reproduce) repeat it.
- The same file has every call. These runs also use the newer rules `known` and `again`, which the
  table by class above does not have.
- **The step does not change what an ordinary call saves.** Over the 101 calls of the nine classes that are neither Ekubo nor Clober
  the median is 0.2%.

Of 743 public classes, 26 have such a call. Two of them are the measured Vesu classes. One does not compile with this
compiler, with or without the change. On the other 23:

- **The checker was changed because of these classes.** At first it accepted the new program of 12 and refused 11 (commit
  `9d665c5c`). We looked at two of the refused ones, let a line of the comparison take known structs apart, and raised its
  limit from 512 to 4,096 steps (commit `eedce069`). Now it accepts all 23.
- So "all 23" is no held-out result. It does not say how many other classes the checker would accept. We have no classes
  with such calls that we did not look at. The new step has a proof like the others (`Line.crosses`), so the promise is the same.
- We ran 21 of the 23 with this step alone and synthetic calls, as in the next section: 7 of 1,205 successful and 65 of 1,009
  failing calls become cheaper, and none dearer. The successful ones save 0.06% together. The other two were compared but not
  run, since one comparison took up to 13 minutes on a busy machine.
- [known-calls-synthetic.json](known-calls-synthetic.json) has these calls, and both answers of the checker for each class.

### Contracts that no setting was chosen on

[`heldout.py`](heldout.py) takes every 37th of 743 compiled classes and the ten other Ekubo classes.
There are no recorded calls for them, so each public function gets five sets of synthetic arguments.
A call that needs another contract is dropped. Many calls fail early, so these totals say little about
real use. What they test is that no call becomes dearer and that results and effects stay the same.

| Classes | Rewrite | Successful calls | Gas | Failing calls | Gas | CASM words |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Ekubo, 10 | all | 237 | 9,115,187 to 8,205,642 | 342 | 57,875,044 to 32,856,634 | +3.9% |
| | all but `joins` | | to 8,362,097 | | to 32,456,762 | +0.9% |
| | both products | | to 8,673,747 | | to 48,163,364 | +0.8% |
| | `divisions` | | same | | same | -0.9% |
| | `reuse` | | same | | to 57,628,944 | -0.2% |
| | `share` | | same | | same | 0.0% |
| | `refund` | | same | | to 33,185,866 | +0.6% |
| Others, 21 | all | 753 | 74,695,021 to 74,023,811 | 254 | 122,642,075 to 88,953,971 | +2.1% |
| | all but `joins` | | to 74,631,251 | | to 89,379,411 | +1.0% |
| | both products | | same | | same | 0.0% |
| | `divisions` | | same | | same | -0.1% |
| | `reuse` | | to 74,631,251 | | to 122,507,865 | -0.1% |
| | `share` | | same | | same | -0.1% |
| | `refund` | | same | | to 89,513,621 | +1.3% |

- No call costs more in any row, and all results and effects agree. The rows "all" are from the code of commit
  `27ec6141`. The others are older runs, from before `joins`.
- Successful calls save 10.0% in the Ekubo classes and 0.9% in the others. **Most of the Ekubo saving is one
  call**, `maybe_mint_and_place_limit_order` in Positions, from 903,072 to 131,012 gas. Of the other 236, 68 save
  something and 168 tie. In the other group 356 of 753 calls save a little and 397 tie. Over both groups the
  median call saves nothing. The large savings above come from contracts with much wide arithmetic, not from
  contracts in general.
- `joins` makes many calls a little cheaper and the code longer. Its largest growth here is Ekubo Oracle, by 11.7% in
  all, where 20 successful calls save 1,500 gas together. On the failing Ekubo calls the run with `joins` uses
  slightly more gas than the older one, but never more than the original.
- We ran both groups again with the present rules and `--known-calls` (it finds no call in these classes). No call costs more, and all results and
  effects agree. In the ten Ekubo classes 245 successful calls take 10,023,527 → 9,079,232 gas and 334 failing ones 57,172,384 → 32,155,734. In 20 of
  the others 954 successful calls take 90,447,768 → 89,586,638 and 335 failing ones 147,789,943 → 105,932,909. The median successful call
  still saves nothing. There are more calls because the runner and the class builder accept more now. We stopped one class
  after 35 minutes of search and left it out. The older runs did not run it either
  ([Ekubo](heldout-ekubo-again.json), [others](heldout-others-again.json)).
- The rows "all" are saved in [heldout-ekubo.json](heldout-ekubo.json) and
  [heldout-others.json](heldout-others.json). They are exploratory and have no lowering receipt.
- Seven of the 21 other classes use an older Sierra version. The checker accepted their programs, but
  `class-repack` refuses to build them with this compiler, so they did not run.
- One class has a function of 31,521 statements. A replay takes 1.5 to 5 minutes, even
  for an unchanged program, and the search took about 20 minutes in the older run. All others replay in under 10
  seconds.

## Low budgets

[Isolated probes](budgets.py) select the first successful example of
each entry whose high-budget cost changed. Starting from a copy of that
entry's pre-call state, they try each measured charge, one below each
charge, and their integer midpoint. The entire ordinary sequence must
still reproduce the report. The five amounts are samples. Required
withdrawals and subsequent refunds can make even the measured charge
insufficient for a successful call.

| Suite | Probes | Both panic | Both succeed | Only rewritten succeeds | Only stock succeeds |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Core](ekubo-budgets.json) | 20 | 15 | 0 | 5 | 0 |
| [Other contracts](ecosystem-budgets.json) | 65 | 43 | 0 | 22 | 0 |
| [Order book](clob-budgets.json) | 45 | 35 | 1 | 9 | 0 |

Six joint panics returned different error data. All successes matched
the high-budget return values and normalized effects. This demonstrates
a change in observable behavior under gas pressure. Users requiring the
original charges should keep the gas-preserving path.

The same probes on the checked classes show where [the improvement
claim](../../docs/spec/25-improvement.md) ends. No probe that finished with the old program failed or
cost more with the new one. Some that failed in both used more gas in the new one, since it ran on
after the point where the old one had stopped. The largest case is `claim` on the order book with
a budget of 2,295,523, where the old program stopped after 10,000 gas and the new one after 702,217.

| Suite | Probes | Both panic | Both succeed | Only rewritten succeeds | Both panic, rewritten used more | With other effects |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Contracts](contracts-never-dearer-budgets.json) | 240 | 156 | 8 | 76 | 19 | 17 |
| [Order book](clob-never-dearer-budgets.json) | 110 | 75 | 3 | 32 | 9 | 7 |

## Evidence and scope

[The optimizer](../../docs/adr/0045-repriced-sierra.md) uses type,
value and control-flow facts. Most passes have a Lean structural replay.
Field products, constant divisions, reused hashes, split joins and refunds have none:
only the comparison of the final program with the original checks them. [The harness](reprice.py) also runs `hc verify`,
checks the class ABI and entry table, round-trips the final Sierra
through the stock serializer and compiler, then checks an independent
complete metered lowering against its bytecode and hints. The receipt
binds the new Sierra and its gas table. It inherits the assumptions of
the compiler checker, including external builtins and the host.
This does not prove that an arbitrary high-level contract preserves
behavior under repricing. Explicit gas observations in the program
are refused. External observations, state, call chains, network resource
limits, fees and the cost of proving are outside this experiment.

Entries contain a pair of measurements in baseline, candidate order.
Only the amounts charged at host boundaries are compared, since the
gas balances can differ. The SHA-256 digest commits to that normalized
trace, including requests and responses. `--explore` skips full replay
and complete lowering checks. Its reports use a different format and
are excluded.

## Reproduce

Start with the [contract setup](README.md#reproduce) and
[order-book preparation](CLOB.md#reproduce), including the decoded
class inputs. The saved directories and reports must be fresh.

```sh
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
reprice() {
  python3 -I bench/contracts/reprice.py --ekubo "$CLASSES" \
    --decoded build/decoded-ekubo --ecosystem "$work" \
    --allow-dearer --rules "$rules" "$@"
}
rules=narrow,hash
reprice --only ekubo --save build/core --out build/ekubo-repriced.json
rules=narrow,hash,inline,branches
reprice --suite clob \
  --save build/book --out build/clob-repriced.json
reprice --only death-mountain-renderer \
  --only golden-token --only number-guess --only openzeppelin \
  --only openzeppelin-account --only openzeppelin-erc721 \
  --only openzeppelin-multisig --only vesu --only vesu-v2 \
  --save build/others --out build/ecosystem-repriced.json
probe() {
  python3 -I bench/contracts/budgets.py --ekubo "$CLASSES" \
    --decoded build/decoded-ekubo --ecosystem "$work" \
    --saved "build/$1" --report "build/$2.json" \
    --out "build/$2-budgets.json" --suite "$3"
}
probe core ekubo-repriced contracts
probe book clob-repriced clob
probe others ecosystem-repriced contracts

checked() {
  python3 -I bench/contracts/reprice.py --ekubo "$CLASSES" \
    --decoded build/decoded-ekubo --ecosystem "$work" "$@"
}
checked --save build/checked --out build/contracts-never-dearer.json
checked --suite clob --save build/checked-book --out build/clob-never-dearer.json
probe checked contracts-never-dearer contracts
probe checked-book clob-never-dearer clob

# Calls on constants, with the claim optimized-to-original for each new class
export HC_OPT="$(cd hs && cabal list-bin --offline hc-opt:exe:hc-opt)"
checked --known-calls --certify --only vesu --only vesu-v2 --out build/known-calls.json
checked --known-calls --certify --suite clob --only prediction-market-controller --out build/known-calls-clob.json
python3 -I bench/contracts/test_results.py
```
