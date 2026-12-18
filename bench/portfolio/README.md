# Checked off-chain algorithm selection

Select one unmetered build for a specified distribution of runtime inputs. The compiler
tries O1, O2, powering, unrolling and final compaction, including a
baseline with no rewrites. The final variants also consider a guarded
integer fold or a shorter verifier for a narrow product on the original entry. A successful fold retains the original panic path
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
export HC_PRODUCT=$(cd hs && cabal list-bin --offline hc-product)
export HC_SUPEROPT=$(cd hs && cabal list-bin --offline hc-superopt)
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
public result assertion. It also writes the return value to a public output
segment and returns all builtin pointers. Without the output segment the VM
can run the wrapper but the official Cairo proof statement is incomplete. The runner checks each wrapper in cairo-vm 3.2.0 proof
mode with the all_cairo_stwo layout, without trace padding. Wrapper overhead is
reported separately. These are benchmark statements with public inputs and outputs.

## VM evidence

Recorded with release compilers from b36af3f, the public output wrapper, Cairo 2.19.6 and the
same seven runtime inputs per candidate. The short row uses only 0, 1 and 7.
Each column sums VM steps. Unrolling and the final fold variant produced duplicate IR here.

| Workload | Upstream and base | O1 | O2 | Power | Selected |
|---|---:|---:|---:|---:|---|
| fib | 795161 | 695814 | 298300 | 3103 | power |
| felt_loop | 795077 | 596341 | 397591 | 2265 | power |
| fib short | 133 | 137 | 99 | 313 | O2 |

At 65536 iterations, fib fell from 524311 to 954 steps and felt_loop from
524299 to 702. At 1000 iterations these gains are 13.9× and 19.0×.
The larger algorithms increase code size from 49 to 145 and 24 to 102 words.
See results/ for per-input data. These ratios measure VM work only.

The [typed range specialization](results/fib_range.json) lowered the
powered Fibonacci total to 3,047 on the same seven inputs. It used 124
words and 946 steps at 65,536. At each input the power stage eliminated
one range check and eight steps. The previous results above are retained
for comparison.

## Stwo-Zig objective

Use a trusted checkout of starknet-innovation/stwo-zig at
`98a1d626598796a51f50ee7f51bde892068d25e7`. Build the CPU product
and its adjacent VM adapter, plus the independent official verifier.
The recorded build used Zig 0.15.2, a stable Rust toolchain for the
adapter and nightly-2026-01-15 for the verifier. The older configured
nightly failed on the locked `ruint` crate's const slice reversal.

```sh
export STWO_ZIG="$(cd ../stwo-zig && pwd)"
export BUILD="$PWD/build/stwo"
(cd "$STWO_ZIG" && CARGO_TARGET_DIR="$BUILD/adapter" zig build stwo-cairo-cpu \
  -p "$BUILD/zig" -Doptimize=ReleaseFast)
CARGO_TARGET_DIR="$BUILD/official" cargo +nightly-2026-01-15 build --release --locked \
  --manifest-path "$STWO_ZIG/tools/stwo-cairo-official-verifier-rs/Cargo.toml"
export PRODUCT="$BUILD/zig/bin/stwo-cairo-cpu"
export VERIFIER="$BUILD/official/release/stwo-cairo-official-verifier"
export STWO_ZIG_WORKERS=6 STWO_CAIRO_PREPROCESSED_CACHE_DIR="$BUILD/public-cache"
python3 -I bench/portfolio/search.py bench/o1/workloads/fib.cairo \
  --out build/prove-fib --inputs 1000 65536 --holdout 7 32767 \
  --stwo-zig "$STWO_ZIG" --product "$PRODUCT" --verifier "$VERIFIER" --trials 4
```

The pinned revision ships a stale topology digest in its default profile.
[Profile preparation](public_input.py) checks the reviewed hashes of the
original manifest, the actual topology file and the pin in the Zig source.
Reversing only the generator path and its digest must reproduce the old
topology hash exactly. The driver copies the checked assets under the
run directory and supplies the corrected profile explicitly. It leaves
the checkout, security parameters and installed product unchanged.

Each trial runs the pinned benchmark driver in a fresh process. It requires
Zig verification, canonical security parameters, matching hashes and
acceptance of the same proof bytes by the official verifier. The selector
also compares every public program word, entry state and public result to
the exported executable and reference answer. This checks the executable
in the proof. The source front end, wrapper generator, benchmark tools
and binaries are trusted inputs.

Candidate order rotates by input and trial. All candidates see the same
inputs and the same retained cache. The objective sums median `prove_ns`
over selection inputs only. Holdout inputs never affect that ranking.
Elapsed process time, proof bytes, official verification time and peak
memory are separate measurements. Preserve the trial directories to
replay proofs or inspect detailed stage timings.

### Measured CPU proof times

Each entry is the sum of the median proving times in seconds for two
inputs. Selection used 1,000 and 65,536. The held-out inputs were 7 and
32,767. Each program/input pair ran four times, once in each position
in the trial order. The compiler and checker were built from `b36af3f`,
using the public-output wrapper and proof driver from `5e1c468`.

| Program | Inputs | Base | O1 | O2 | Power |
|---|---|---:|---:|---:|---:|
| [Fibonacci](results/proof_fib.json) | Selection | 3.378 | 2.857 | 2.370 | **2.198** |
| Fibonacci | Held out | 3.027 | 2.896 | 2.015 | **1.877** |
| [Felt recurrence](results/proof_felt_loop.json) | Selection | 2.904 | 2.746 | 2.669 | **1.882** |
| Felt recurrence | Held out | 2.538 | 2.574 | **2.487** | 2.749 |

Powering won both selections. On the held-out pair it took about 38%
less proof time than the baseline for Fibonacci and about 8% more for
the felt recurrence. Large VM step savings do not translate directly
into the same change in proving time. This is a small sample on one
Apple Silicon host with concurrent development builds, a retained cache
and six prover workers. The comparison has no noise or significance bound.

All 128 proofs passed Zig verification and separate verification with
the official Rust verifier. The proof data also reproduced the public
program and output. The checked-in summaries carry timings, byte counts,
binary identities and proof hashes. Proof bytes remain in the local
trial directories. Recheck a run against its own receipts with

```sh
python3 -I bench/portfolio/replay.py build/prove-fib --verifier "$VERIFIER"
```

### Retest after range specialization

The [second Fibonacci run](results/proof_fib_range.json) used the same
four-input protocol with the compiler tools from `119022f` and checker and
powering changes through `8d6a74d`. All 64 additional proofs and public
statements passed independent replay. Compare stages within this run.
The machine was under heavier concurrent build load.

| Inputs | Base | O1 | O2 | Power |
|---|---:|---:|---:|---:|
| Selection | 4.849 | 4.085 | 4.640 | **3.875** |
| Held out | 4.926 | **3.440** | 4.584 | 4.335 |

On the held-out pair, powering saved about 12% against base, but O1
was faster. A proof-time selector needs representative input sizes and
repeated measurements even when VM steps strongly favour one candidate.

## Metered compatibility

```sh
python3 -I tools/check_native.py rs/target/release/hc-oracle rs/target/release/hc \
  "$HC_HS" "$HC_CHECK" build/runners/release/o2-run --metered-corpus --strict \
  --gas-boundaries --work build/gas-cases --report build/gas-comparison.json
python3 -I bench/portfolio/gas.py build/gas-comparison.json > build/gas-summary.json
python3 -I tools/check_budgets.py build/runners/release/o2-run build/gas-comparison.json \
  build/gas-cases --out build/transitions.json
```

The `05279d7` checkpoint returned matching status and values on all 100 ordinary
runs at a budget of 2⁴⁰. Of the 55 visible gas counters, native used more gas
on eight, less on 11 and the same amount on 36. Two tests explore tighter budgets.

* [Final spend](results/gas.json) compares one below, at and one above each
  observed consumption. Across 222 case and budget pairs, seven programs differed
  in status or return values. These probes can all panic even when both
  implementations agree on spend. For example, both versions of `loop_sum`
  spent 462,260 gas and needed 465,270 to reach the observed success.
* [Execution transitions](results/transitions.json) start with that ordinary
  result, then bracket and bisect until two adjacent VM runs witness a switch
  back to it. The tool probes both programs at one below, at and one above
  each observed transition. Across 222 case and budget pairs, 19 programs
  had different outcomes. The transitions coincided on 36 and all outcomes
  and counters coincided on those same 36. A program can observe gas or branch on it,
  so this method establishes local transitions. Other transitions may exist.

`make conform` compares each program against both reviewed reports. It
rejects missing measured cases, lost matches, new programs with divergent
outcomes and increases above both historical and upstream costs.
`--require-gas-parity` on `check_native.py` is stricter about final spend
and its neighbours and currently rejects this corpus. Gas metadata agreement
on identical Sierra is a separate check.
