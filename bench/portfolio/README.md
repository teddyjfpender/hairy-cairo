# Checked off-chain algorithm selection

Select one unmetered build for a specified distribution of runtime inputs. The compiler
tries prefixes of its existing O1, O2, powering and unrolling pipeline, including a
baseline with no rewrites. The final variant also considers a guarded integer
fold of the original entry. A successful fold retains the original panic path
and runs independently of the other rewrites. The search replays every build with complete lowering
required, deduplicates identical IR, and compares its result with upstream execution
at each input. A failure stops the search. The winner minimizes total steps, with
smaller bytecode breaking ties. Each directory named by a stage contains a replayable
bundle. The optimizer has no role in verification.

The search exploits the existing binary powering rule for affine recurrences. It
does not infer new algorithms, prove the source frontend, or guarantee that the
winner will be best on a different distribution. See ADR 0022 for proof boundaries.

## Reproduce

From the repository root after setup, with a fresh output directory per run, use

```sh
make hs rs lean runners
export HC_HS=$(cd hs && cabal list-bin --offline hc-hs)
export HC_OPT=$(cd hs && cabal list-bin --offline hc-opt:exe:hc-opt)
export HC_O2=$(cd hs && cabal list-bin --offline hc-o2)
export HC_POWER=$(cd hs && cabal list-bin --offline hc-power)
export HC_FOLD=$(cd hs && cabal list-bin --offline hc-fold)
export HC_UNROLL=$(cd hs && cabal list-bin --offline hc-unroll)
export HC_CHECK="$PWD/checker/.lake/build/bin/hc-check"
for case in fib felt_loop; do
  python3 -I bench/portfolio/search.py bench/o1/workloads/$case.cairo \
    --out build/search-$case --inputs 0 1 7 64 1000 32767 65536 --export
done
python3 -I bench/portfolio/search.py bench/o1/workloads/fib.cairo \
  --out build/search-short --inputs 0 1 7 --export
python3 -I bench/portfolio/test_search.py
```

Use `--reference FILE` to reuse trusted unmetered upstream Sierra. With
`--sierra` supply this explicitly. The reference and source hashes are recorded.
The decimal input domain here is u32. Exports support a unique main at PC zero
returning a felt, with either a felt argument or a u32 and a threaded range-check
pointer. Each export wraps the same compiled code in a fixed-input call and a
public result assertion. The runner checks each wrapper in cairo-vm 3.2.0 proof
mode with the all_cairo_stwo layout, without trace padding. Wrapper overhead is
reported separately. These are benchmark statements with public inputs and outputs.

## VM evidence

Recorded on 8fdbec7 plus this change, using debug builds, Cairo 2.19.6 and the
same seven runtime inputs per candidate. The short row uses only 0, 1 and 7.
Each column sums VM steps. The fifth pipeline prefix produced duplicate IR.

| Workload | Upstream and base | O1 | O2 | Power | Selected |
|---|---:|---:|---:|---:|---|
| fib | 795161 | 695814 | 298300 | 3103 | power |
| felt_loop | 795077 | 596341 | 397591 | 2265 | power |
| fib short | 133 | 137 | 99 | 313 | O2 |

At 65536 iterations, fib fell from 524311 to 954 steps and felt_loop from
524299 to 702. At 1000 iterations these gains are 13.9× and 19.0×.
The larger algorithms increase code size from 49 to 145 and 24 to 102 words.
See results/ for per-input data. These ratios measure VM work only.

## Stwo-Zig objective

Use a trusted checkout of starknet-innovation/stwo-zig at
`98a1d626598796a51f50ee7f51bde892068d25e7`. Supply its built Cairo product,
configured VM adapter and independent official verifier. The driver is pinned
by SHA-256. The binaries and their configuration are trusted benchmark inputs.

```sh
python3 -I bench/portfolio/search.py bench/o1/workloads/fib.cairo \
  --out build/prove-fib --inputs 1000 32767 65536 \
  --stwo-zig "$STWO_ZIG" --product "$PRODUCT" --verifier "$VERIFIER" --trials 3
```

This mode ranks by the sum of per-input median prove_ns. The pinned driver
checks program and proof hashes, canonical security settings, Zig verification
and the official verdict. The selector rejects mixed backends and missing or
invalid evidence. Keep the full trial directories to inspect proof bytes, peak
RSS, timing, and backend stages. The checked-in fixtures only exercise receipt
parsing and VM execution. No proving speedup has been measured. For performance
claims, repeat with balanced trial order, a fixed cache policy and held-out inputs.

## Metered compatibility

```sh
python3 -I tools/check_native.py rs/target/release/hc-oracle rs/target/release/hc \
  "$HC_HS" "$HC_CHECK" build/runners/release/o2-run --metered-corpus --strict \
  --gas-boundaries --report build/gas-comparison.json
python3 -I bench/portfolio/gas.py build/gas-comparison.json > build/gas-summary.json
```

At the 757bb7b integration checkpoint, the ordinary budget matched on
status and values for 100/100 cases. Of 55 with measured gas, 35 used
more, five used less and 15 matched. Probing one below, at and one above
each observed consumption amount gave 285 distinct case/budget pairs.
In 21 programs at least one pair changed status or return data. The 15
matching gas amounts also matched on all probes. These samples cover
only some out-of-gas thresholds. See [the results](results/gas.json).
Add `--require-gas-parity` to fail on differences. The gate currently rejects
this corpus. Gas metadata agreement on identical Sierra is a separate check.

Opt.Bounds proves local arithmetic rules and a withdrawal trace concatenation
law, linked to Sierra withdrawGas. A metered rewrite still needs an invariant
for each loop, matching failure behaviour, and a proof for the range-check
pointer. This search deliberately requires unmetered execution.
