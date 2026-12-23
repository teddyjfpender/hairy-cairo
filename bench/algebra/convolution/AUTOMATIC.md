# Automatic cyclic multiplication in the checked optimizer

An ordinary unmetered Cairo entry can now use a number-theoretic transform (NTT).
The optimizer recognizes expressions in the lowered code. No special Cairo
function, attribute, command-line switch or precomputed certificate is needed.
The ordinary execution-model choice still applies.

```sh
hc optimize program.cairo --no-gas --target-cairo 2.22.0 -o bundle
hc verify bundle --against program.cairo --no-gas --target-cairo 2.22.0
```

## Contract replay

We rebuilt the release classes, checked the pinned Sierra and entry hashes and
ran both compilers on the same input. The comparison starts from the combined
versions of #40 and #41 at `91cdf92c4d997358269d245ef08b11f0ef71d1d4`.
The upstream column measures the Cairo 2.22.0 compiler. All reductions from
that column were present before this change.

| Workload | Calls | Upstream steps | Before | After | Gas on both | Words on both |
|---|---:|---:|---:|---:|---:|---:|
| Ekubo Core | 180 | 253,509 | 246,411 | 246,411 | 91,243,238 | 43,732 |
| CLOB BookManager and Controller | 96 | 321,200 | 314,368 | 314,368 | 73,659,546 | 92,395 |
| Nine ecosystem classes | 101 | 49,194 | 48,051 | 48,051 | 12,769,240 | 247,435 |
| Total | 377 | 623,903 | 608,830 | 608,830 | 177,672,024 | 383,562 |

There were 363 successes and 14 expected Ekubo failures. The final CASM bytes
and full differential VM reports matched across versions. No metered call was
sent to the unmetered proposer. The [per-class report](contracts.jsonl) includes
compilation, independent replay and paired VM process time. Each VM process
executes both upstream and candidate scenarios on separate states. Single-run
elapsed times include scheduling and startup noise. With identical bytecode,
there is no evidence of a contract execution improvement.

The internal screen scanned 33,554 runs of fresh AP pushes in all 12 base
programs, including inlined and unrolled arithmetic. None contained even one
eligible four-term row. The report records the longest partial sum, function
and PC when present, and lists possible row lengths and control-flow sites.
The Sierra loop inventory records function ID, statement index and destination
for backedges and recursive calls. It found 153 recursive call sites and no
direct branch backedges. This includes candidate fixed-bound loops.
The analysis conservatively stops at control transfers, including fixed trips.
It does not infer trip counts or assert the absence of a convolution across
iterations, pointers, different field encodings or helper functions. Match and
selection rates for the supported form are both 0/12 programs and 0/377 calls.

## Off-chain analytics

[The application](trace.py) computes all circular lag scores between VM steps
and gas in a sliding window of 32 consecutive upstream Ekubo observations.
It returns both window sums as well, so the caller can center the scores.
The entries are in fixture order and include the failed calls. This is a
new analysis of a real trace, separate from executing the Ekubo contract.
The scores are exact over the observed input range. Every result is compared
with a quadratic Python oracle.

[Four paired observations per version](trace.json), alternating A/B/B/A twice,
gave the following medians on a shared AMD EPYC 9V74 host.

| Scope | Before | After | Change |
|---|---:|---:|---:|
| Steps per window | 2,079 | 820 | −60.6% |
| Program words | 2,079 | 999 | −51.9% |
| Compile, verify and execute 149 windows once | 10.325 s | 10.542 s | +2.1% |
| VM execution of 149 windows with a compiled program | 72.56 ms | 33.15 ms | −54.3% |
| VM execution of 64 sweeps, 9,536 windows | 4.644 s | 2.121 s | 2.19× faster |

The **cold run showed no reliable speedup**. Ranges were 8.98–11.30 s
and 8.09–12.84 s. The timer starts with the ordinary compiler invocation
and includes independent bundle verification, artifact loading, process
startup, VM construction, execution and output checking. Fixture and oracle
preparation are outside the timer. The separate compile and verification
samples are in the JSON. This build used unoptimized Haskell compiler tools,
a release Rust CLI and an optimized VM. Shared-host timing variation makes
small changes inconclusive.

The repeated execution measurement uses the same verified bytecode in
cairo-vm-haskell. Each sample starts with an untimed warmup and measures
64 sweeps. Every window gets a fresh VM, code and argument loading, a real
return and comparison of all 34 results. The per-sweep figure divides the
batch median by 64. These repetitions measure reuse of compiled code on the
same data. There are 149 distinct windows. The Rust VM checks in
`automatic.jsonl` use separate invocations and therefore have different
startup costs.

## Default-path tests

On each of Cairo 2.19.6 and 2.22.0 the ordinary optimizer made the following
decisions. All sizes include the entire function, its other work and the ret.

| Program | Steps before → after | Words before → after | Choice |
|---|---:|---:|---|
| 4, cyclic | 35 → 35 | 35 → 35 | Keep |
| 8, cyclic | 135 → 135 | 135 → 135 | Keep |
| 16, interleaved arguments | 527 → 340 | 527 → 407 | NTT |
| 16, trace correlation | 527 → 340 | 527 → 407 | NTT |
| 32, trace correlation | 2,079 → 820 | 2,079 → 999 | NTT |
| 16, truncated linear, negacyclic or duplicate pair | Unchanged | Unchanged | Keep |

The [raw report](automatic.jsonl) includes all candidate costs, elapsed times,
CASM digests and VM observations. Each of 68 inputs ran on the original and
new programs. Both reported a single harness memory hole and no builtin use.
The test also runs the native Haskell frontend, lowering and checked proposer
separately for the interleaved example. On each target 14 altered claims or
programs are rejected, including a changed source multiplication and swapped
results with refreshed digests. A simulated failure of the second checker
invocation must produce an independently verifiable unchanged bundle.

The [additional boundary test](large.py) exercises the native Cairo frontend,
Rust Sierra lowering, checked Haskell pass and Rust VM separately. It returns
a value formed before the multiplication, the coefficients and a further sum
that uses both the first and last coefficients and the live value. The 64-point
case took 8,135 → 1,804 steps and 8,135 → 2,255 words. The 128-point case
took 32,647 → 4,172 steps and 32,647 → 5,263 words. These are synthetic
pass-level checks. They do not establish the largest end-to-end bundle size.
The 128-point Sierra JSON alone was about 50 MiB. The separate Haskell
Sierra-to-CASM lowering exhausted memory in this environment. A retry with a
bounded heap failed to finish in 250 seconds. The [boundary results](boundary.jsonl)
use the Rust lowering for both sizes. Neither large case is counted as a full
dual-backend bundle result.

## How selection and verification work

* The producer tracks concrete FP argument slots and def-use links in a sole,
  straight-line, unmetered felt252 entry. Each row must pair distinct slots at
  one cyclic displacement. All displacements must be present. The supported
  layouts include separated and interleaved groups, gaps and reflected second
  inputs for correlation. The first complete group in deterministic order is
  considered. Ambiguous aliases, unsupported memory accesses, hints, other
  moduli and incomplete groups cannot justify this rewrite.
* Each candidate rebuilds the live surrounding graph, relocates references and
  copies the return values. A fresh-cell push consumes one AP cell. No plan
  introduces internal holes, jumps or builtins. Compare direct, three Karatsuba
  cutoffs and radix-two NTT with the incumbent. Require fewer total steps and
  no word growth, then minimize steps and words. Search admits powers of two
  from 4 to 128, at most 1,024 inputs and 32,769 instructions. The producer
  and independent cyclic replay have separate 30-second deadlines.
* Lean reconstructs the input polynomials from the original instructions.
  `coefficient_eval` connects their sparse form to the cyclic definition.
  The NTT checker replays every push, checks the forward and inverse rows
  and reuses `compact_sound`. Its suffix starts from only those coefficients
  and the arguments. Every live result must agree in ABI order. The driver
  binds the profile, field, gas mode, source Sierra and both IR byte strings
  and regenerates the final artifact during verification. A rejected proposal
  keeps the incumbent. A supplied invalid bundle fails verification.
* The proofs retain the existing trust assumptions about the CASM lift,
  fresh stack, ABI, serialization and checker implementation. Search costs
  are diagnostic. No Stwo proof time, on-chain transaction latency or SIMD
  comparison is inferred from VM steps.

## Reproduction

Build both revisions in separate worktrees. Put the new tools and release
`o2-run` on PATH and use absolute paths for the three baseline tools. The
conformance suite runs the new compiler and independent oracle without a
baseline checkout. For paired measurements use the following commands.

```sh
export BEFORE_HC=/path/to/baseline/hc
export BEFORE_POWER=/path/to/baseline/hc-power
export BEFORE_CHECK=/path/to/baseline/hc-check
python3 -I tools/check_cyclic.py >automatic.jsonl
python3 -I bench/algebra/convolution/large.py >boundary.jsonl
python3 -I bench/algebra/convolution/contracts.py --before "$BEFORE_HC" \
  --old-check "$BEFORE_CHECK" /path/to/each/target/release >contracts.jsonl
ghc -O2 -package cairo-vm -package primitive bench/algebra/convolution/TraceReplay.hs -o trace-replay
python3 -I bench/algebra/convolution/trace.py ./trace-replay >trace.json
```

Use the [contract fixtures](../../contracts/README.md), [CLOB preparation](../../contracts/CLOB.md)
and Scarb 2.22.0 release classes. Provide all class directories in one invocation.
The class runner checks the extracted Sierra and entry budgets against the
checked-in repricing files. The multisig mock used the OpenZeppelin macro
expansion snapshot and matched both hashes. The trace runner uses GHC 9.6.6,
[cairo-vm-haskell](https://github.com/teddyjfpender/cairo-vm-haskell/tree/3441141d3b8c5c2f92fc6bad94bf5abcdefd7e75)
with its C field backend and primitive. The trace runner needs no Scarb checkout.
