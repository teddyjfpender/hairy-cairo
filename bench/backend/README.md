# Metered backend comparison

The same compiler paths handle ordinary Sierra and Starknet. Starknet adds a
map of fixed entry budgets. No code dispatches on a contract name, selector,
benchmark name or input hash. Pins are used by this harness only.

## Cairo 2.19.6 baseline

These [raw paired timings](results/2.19.6) were collected on 18 December 2026
on an Apple M5 Max in a release build with the backend at d7a4aa6. Other
builds were active. The benchmark reports median total time across 20 rounds
and counts every individual pair, including outliers. Positive percentages
mean less compiler time.

| Input | Cases | Statements | Words | Hint locations | Stock ms | Rust ms | Less time | Lower median | Pairs won |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Corpus](results/2.19.6/corpus.jsonl) | 100 | 26,612 | 38,011 | 1,225 | 49.816 | 34.553 | 30.64% | 100/100 | 1,962/2,000 |
| [Workloads](results/2.19.6/workloads.jsonl) | 10 | 2,879 | 4,471 | 172 | 5.590 | 3.934 | 29.62% | 10/10 | 198/200 |
| [Upstream Starknet fixtures](results/2.19.6/starknet.jsonl) | 17 | 40,071 | 62,556 | 1,944 | 80.302 | 53.892 | 32.89% | 17/17 | 337/340 |
| [Ekubo](results/2.19.6/ekubo.jsonl) | 11 | 147,783 | 191,058 | 6,053 | 332.345 | 245.537 | 26.12% | 11/11 | 203/220 |

An earlier independent 17-contract pass measured 85.685 vs 58.278 ms and
332/340 wins. Both passes matched all outputs. Timing varies with host load.

Each input gets two warm-up pairs. Subsequent pairs alternate who goes first.
Both Rust backends start with an independently decoded representation of
the same Sierra, construct a fresh registry and metadata, check gas, lower
and assemble. The timer includes destruction of the result. Source compilation,
JSON parsing, class packaging, Haskell, Lean checking and I/O are outside the
timer. Each row stores pairs as [upstream ns, hairy-cairo ns]. Compare like
versions on the same machine. Per-input medians and aggregate round medians
answer different questions.

Before timing, the harness compares signed words, rendered hint payloads,
order and PCs. For Starknet it also checks the upstream class against the
supplied class for every field word, structured hint and entry point.
The field digest uses the concatenation of 32-byte big-endian representatives.
The [17 fixtures](starknet.json) include every paired class emitted by
compiler 2.19.6 in the locked Starknet crate. The other 13 Sierra files lack
a compiled counterpart (11) or have legacy compiler outputs (2).

## Why the first review found no improvement

The supplied review at 3b226000 recorded 372.16 vs 853.21 ms and 0/220 wins.
Replaying that revision with the supplied entry constraint patch locally
yielded 284.44 vs 627.55 ms, again 0/220. The principal hot paths were metadata
and lowering. Repeated graph walks, cloning and ordered maps added work for
every statement. Changes to indexed storage, gas propagation and lowering
benefit ordinary input as well as contracts.

The other issue was correctness. A normal metered function and an external
Starknet entry can have different gas constraints. On these 11 classes,
unconstrained lowering matched zero packaged bytecodes. Setting the 234
function entry statements to 10,000 Const each restored all 191,058 words
and 6,085 hints at 6,053 locations. The supplied archive SHA-256 was
2076426c1111cd20c35a4d59e910e0cae63e2094b3897d57b69635e7e7a4c6be.

With identical executable output there is no measured reduction in swap
cost. The checked off-chain optimizer only applies to unmetered programs.
No live transaction or Stwo proving-time comparison was made.

## Verification boundaries

Both independent backends matched the oracle for the 28 constrained inputs.
[All 11 Ekubo lowerings](results/2.19.6/ekubo-entry-proofs.json) passed the
complete checker, including 3,759 gas amounts. Of 17 unrelated upstream
fixtures, [11 passed](results/2.19.6/starknet-entry-proofs.json). The other
[six have 47 unproved statements](results/2.19.6/starknet-gaps.json) across
enum matches, bounded operations, casts and inverse guarantees. Strict mode
refuses partial evidence.

The theorem starts at the supplied Sierra. The selected entries, trusted
local prices, range checks, memory, syscall results and builtin contracts
remain assumptions. Neither source typing nor class packaging is certified.
The 11 native project inventories matched. Full native Ekubo source compilation
at 0f7c3ae stops at the derived event conversion in src/components/owned.cairo
line 60.

## Reproduce

At the baseline revision use make setup followed by make rs hs lean. Supply
your own Scarb artifacts for any set of contracts. The optional Ekubo pins
refer to [this source revision](https://github.com/EkuboProtocol/starknet-contracts/tree/195e0c0df5f9f751f51395d1854b5259a7b0a0b0)
built with Scarb 2.19.0 using scarb build. Contract files are external.

~~~sh
python3 -I bench/backend/run.py
python3 -I bench/backend/run.py --workloads bench/programs
python3 -I bench/backend/run.py --upstream-fixtures --verbose
python3 -I bench/backend/run.py --classes "$CLASSES" --export-dir build/external \
  --out build/external.jsonl --pins bench/backend/ekubo.json
python3 -I bench/backend/run.py --read bench/backend/results/2.19.6/starknet.jsonl \
  --pins bench/backend/starknet.json --verbose
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
export HC_CHECK="$PWD/checker/.lake/build/bin/hc-check"
python3 -I tools/check_entry_proofs.py --contracts build/external --jobs 3 \
  --hs "$HC_HS" --checker "$HC_CHECK" --oracle rs/target/release/hc-oracle \
  --rust rs/target/release/hc --report build/entry-proofs.json
~~~

For an individual program, use a map such as {"0":10000,"41":10000} with
decimal statement numbers for keys. Function IDs and ABI selectors are
different indices. Use only entry budgets from the intended deployment model.

~~~sh
rs/target/release/hc-oracle gas-costs "$SIERRA" --entry-costs "$MAP" -o build/prices
rs/target/release/hc compile "$SIERRA" --entry-costs "$MAP" --require-complete \
  --costs build/prices --receipt build/receipt --gas-meta build/amounts \
  --cert-v1 build/certificate -o build/checked.casm.json
~~~

## Reference execution

The local stock Foundry 0.62.1 suite at the pinned revision passed 608 tests
with 1 ignored and 0 failures at seed 21906 with 16 fuzz iterations. In two
separate runs of the 16 swap fixtures, the [17 traced Core.swap calls](results/2.19.6/stock-swaps.json)
ranged from 952,640 to 5,929,259 L2 gas with a median of 3,527,875. Step,
memory and builtin counts include the whole test, including setup and other
calls. The two traces establish a local reference for future changes.

~~~sh
snforge test --fuzzer-runs 16 --fuzzer-seed 21906 --max-threads 2 --color never
for mode in sierra-gas cairo-steps; do
  snforge test core_test::locks::test_swap_ --max-threads 2 --color never \
    --detailed-resources --gas-report --trace-verbosity detailed \
    --tracked-resource "$mode" > "$mode.log"
done
python3 -I "$REPO/bench/backend/resources.py" --gas sierra-gas.log \
  --steps cairo-steps.log --contract Core --selector swap --out reference.json
~~~
