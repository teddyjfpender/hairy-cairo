# Metered Sierra with recomputed costs

This experiment optimizes Sierra before compiling it with the stock
Cairo 2.22.0 class compiler. It requires explicit `--reprice-gas`. A new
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

`--never-dearer` keeps a call site only if [the improvement checker](../../docs/spec/25-improvement.md)
accepts the program against the original, on every path. The table repeats the 377 calls with one
pass at a time. These are exploratory runs (`--explore`), so they carry no lowering receipt.

| Rewrite | Gas without the check | Dearer calls | Gas with the check | Dearer calls | CASM words with the check |
| --- | ---: | ---: | ---: | ---: | ---: |
| None | 177,672,024 | | 177,672,024 | | 397,656 |
| `--specialize-products` | 156,951,074 | 0 | 156,975,634 | 0 | 398,941 |
| `--inline-branches` | 177,644,584 | 38 | 177,601,394 | 0 | 403,328 |
| Both, with `--inline` | not measured | | 156,885,164 | 0 | 407,089 |
| `--specialize-products --refund-branches` | not available | | 126,382,977 | 0 | 428,943 |
| All four | not available | | 126,811,647 | 0 | 436,964 |

The check refuses one product site, in the Vesu V2 pool, which can cost up to 4,290 more gas on
another path. All 24,560 gas that this class had saved depends on that site. The verdict is about
the meaning of Sierra on values and does not cover the compilation to CASM.

### Unused gas of cheaper branches

`--refund-branches` ([ADR 0052](../../docs/adr/0052-refund-branches.md)) saves 30,592,657 gas on top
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

## Evidence and scope

[The optimizer](../../docs/adr/0045-repriced-sierra.md) uses type,
value and control-flow facts. Every pass has an independent Lean
structural replay. [The harness](reprice.py) also runs `--verify`,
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
    --reuse-addresses --specialize-products "$@"
}
reprice --only ekubo --save build/core --out build/ekubo-repriced.json
reprice --inline --inline-branches --suite clob \
  --save build/book --out build/clob-repriced.json
reprice --inline --inline-branches --only death-mountain-renderer \
  --only golden-token --only number-guess --only openzeppelin \
  --only openzeppelin-account --only openzeppelin-erc721 \
  --only openzeppelin-multisig --only vesu --only vesu-v2 \
  --save build/others --out build/ecosystem-repriced.json
probe() {
  python3 -I bench/contracts/budgets.py --ekubo "$CLASSES" \
    --decoded build/decoded-ekubo --ecosystem "$work" \
    --saved "build/$1" --report "build/$2-repriced.json" \
    --out "build/$2-budgets.json" --suite "$3"
}
probe core ekubo contracts
probe book clob clob
probe others ecosystem contracts
python3 -I bench/contracts/test_results.py
```
