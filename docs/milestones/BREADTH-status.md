# Cairo compatibility and proof coverage

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

**18 December 2026** · Cairo 2.19.6

The strongest result is in off-chain execution. Across 131 unmetered programs
the checked pipeline used 0.6398 times the upstream VM steps by geometric
mean. It used fewer steps on all 11 distinct Cairo 0 comparisons. All 11 also met the joint limit on steps, memory holes and every
builtin count in the standalone VM. Only one did so with the stock runner. Metered compatibility is the largest practical gap. At the observed execution transitions, 19 of 55 programs with visible gas counters differed in status or return data.

This report distinguishes three starting points. The source tests compile
Cairo with our Haskell front end. The proof counts apply to pinned upstream
Sierra. The board starts both optimizers from the same upstream Sierra.
Those results cannot be combined into a claim of end-to-end source proofs
or on-chain readiness.

The full repository gate passed at `1cea14f`. See the
[metered backend report](../../bench/backend/README.md) for external checks
on 17 upstream Starknet fixtures and 11 Ekubo classes. Focused runs cover the
[benchmark board](../../bench/board/BOARD.md) with the changes in `65b949f`,
native gas transitions at `05279d7` and [strict publication](../reference/commands.md#choose-the-verification-policy)
on the expanded registry including [test host calls](../adr/0035-cheatcode.md).

## Source compatibility

The [Haskell front end](../../hs/hc-front/src/HairyCairo/Front.hs) parses
and resolves source, checks types and ownership, specialises functions and
emits Sierra. Native tests disable `HC_ORACLE` for the compilation under test.
The oracle separately validates the emitted Sierra. Both local backends
must then reproduce the reference CASM for that Sierra, agree on the
certificate bytes and pass the checker. The pinned VM compares status and
return or panic data to the upstream source compilation.

| Test | Observed result |
| --- | --- |
| Native metered corpus | 100/100 outputs matched, including two panics |
| Native unmetered corpus | 99/99 executable outputs matched, including eleven panics |
| Unsupported unmetered source | Both rejected `boxed_enum_gas` because the reserve API is disabled |
| Runtime-input workloads | Seven programs, 51 input vectors per mode, all matched |
| Equal gas and adjacent budget probes when a counter is visible | 36/55 metered corpus programs |
| Matching runtime resource counts at `05279d7` | 57/99 unmetered and 63/100 metered |
| Sierra equal after declaration renumbering in both modes at `05279d7` | 40 corpus programs |
| Byte-identical native Sierra in both modes | 0 corpus programs |
| Project and trait cases | 203 execution, 242 diagnostic and one mode-dependent case agreed at `7723c55` |
| Generated programs, seed 21906 | 2,108 VM comparisons including 360 panics, plus 70 rejection checks |
| Pinned Scarb workspace | 19 upstream modules and a consumer, 42 VM comparisons, four complete lowerings, 24 expected refusals |
| Pinned corelib parser | 165/165 files accepted |
| Upstream parser fixtures | 237/237 decisions matched, including 136 rejections |
| Parser cross-checks | 2,209 compiler fixtures, 4,409 mutations and 800 operator pairs matched |

The ordinary comparison uses a starting budget of 2⁴⁰. Of 55 cases with
visible meters, 36 matched on spend and each adjacent probe. Seven
cases differed in status or return data near [observed spend](../../bench/portfolio/results/gas.json).
The stronger [execution transition test](../../bench/portfolio/results/transitions.json)
found differences on 19. Withdrawals can require gas that a program later
returns. For example, `byte_array` succeeded at 212,670 upstream.
Native execution panicked at that budget and succeeded at 225,640.
The previously divergent `array_ops` now succeeded at 141,640 on both paths.
These are [witnessed transitions](../../bench/portfolio/README.md#metered-compatibility)
for the tested inputs. The corpus tests use the actual inputs in
the test suite. They do not establish type checking of all of corelib,
support for arbitrary Scarb plugins or compatibility with every Cairo
project. `--frontend upstream` selects the explicit pinned front end for
users who need its Sierra or its gas behaviour. The Rust driver's
`--frontend compare` policy withholds output on any difference other than
concrete declaration numbering. The policy was checked across 213
executable cases from both gas modes and the seven runtime workloads.

## Backends and verification

[Compilation coverage](../../tools/check_sierra.py) counts distinct generic
IDs actually invoked, including calls on branches that a test input might
never execute. The 100 pinned Cairo programs invoke 282. Seven direct Sierra
cases exercise the remaining five. Rust and Haskell match the pinned CASM,
including hints and bytecode, on the complete set. Reproducing a lowering
does not prove all its specializations.

| Metric on the pinned upstream Sierra | Result |
| --- | --- |
| Generic libfunc IDs with an exercised lowering | 287/287 |
| Generic IDs with a proved specialization in the catalogue | 287/287 |
| Complete whole-program certificates | 100/100 |
| Statements left unproved in the registry certificates | 0/26,612 |
| Gas amounts matching both producers, the oracle and the Lean wallet solver | 688/688 |

The latest registry counts apply to the pinned inputs. A statement
is a single position in Sierra, counted once regardless of how many times
it executes. A single missing proof makes a whole program partial. Strict
mode published all 100 complete lowerings at `f679374`. Of these,
37 rely on at least one explicitly named `external_*` contract. For example,
[`erc20_transfer`](../../conformance/corpus/erc20_transfer/program.cairo)
now includes the dictionary squash at statement 209 of 423. Its
[history proof](../adr/0032-dictionary-squash.md) reconstructs ordered
keys and chronological updates. The arena linkage, address bounds,
range checks and wallet conditions remain explicit. The three
`sn_cheatcode` calls have checked selectors and input and output pointers.
Their effects require an `external_cheatcode` handler contract.

The [pinned statement list](../../conformance/registry-floor.json) has no
remaining gaps. Four returned u32 word guarantees in a BLAKE helper
carry the [boxed guarantee contract](../adr/0034-returned-word-guarantees.md).
Every internal caller must consume them. A direct external caller must
satisfy the additional bounds. The checker reports this distinction.

Native Sierra can contain different calls. At `ee3c785` the native
lowerings were complete for 100 metered and 99 unmetered programs plus
14 loop workload cases. Of these 213 cases, 98 matched upstream Sierra
after declaration renumbering. Both front ends refused the one remaining
unmetered case, which requires the metered reserve API.
These figures describe the lowering of each emitted Sierra program. Partial
certificates rely on the unproved statements. The [kernel](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean)
states the hypotheses and the ill-typed invocation alternative for a complete
certificate. See [verification scopes](../../libfuncs/README.md) and the
[trust base](../spec/02-trust-base.md). In particular, 27 syscall IDs have
checked request and response layouts with the response itself supplied by an
external System contract. Seven IDs use external AIR contracts. Dictionary records rely on explicit history and arena contracts. The gas
solver uses verifier-supplied local costs. No external review or protocol
approval is implied.

## Off-chain performance

The [benchmark driver](../../bench/board/run.py) starts from the same upstream
Sierra for both optimization paths. The strict path requires an independent
checker verdict for each changed stage. The CASM lift and calling convention
remain trusted. On 131 unmetered programs, the strict path reduced VM steps
on 60 and matched on 71. [Final compaction](../adr/0030-checked-superopt.md)
reduces code size on 25 programs. The [sort rule](../adr/0031-sorting.md)
reduced a 64-element array from 94,895 to 10,972 steps and from 4,161 to
511 range checks. Both front ends produced complete base lowerings. The
replacement added 157 words and cost seven more steps on the empty-input
panic. The geometric mean ratio to upstream was 0.6398. In metered mode it matched
upstream overall. The 11 distinct Cairo 0 workloads gave a step ratio
of 0.0752. The [guarded two-limb sum](../adr/0028-wide-fold.md) reduced
the 32-term u256 example from 5,367 to 37 steps and from 1,089 to seven
range checks. Its bytecode grew from 441 to 550 words. The [guarded transfer rule](../adr/0033-private-transfers.md)
reduced a funded batch from 8,271 to 44 steps against 8,063 for Cairo 0.
It preserved the 1,069,200 refund, used five range checks and increased
code size from 913 to 1,039 words. The original code handles insufficient
funds and panics. The fallback cost up to 33 extra steps in the samples.
A separate replay at `382a5c6` required a complete base lowering
from both front ends. Both passed and both refused `--reject-external`.
Recursive Fibonacci wins by just one step and is sensitive to ABI conventions.

| Comparison with Cairo 0 | At or below across 11 distinct workloads |
| --- | --- |
| Checked VM steps | 11 |
| Steps, memory holes and all builtins together, stock runner | 1 |
| Same criteria, standalone unmetered VM | 11 |

The paired runs of the same code observed one fewer memory hole on
every unmetered program when the runtime cost table was omitted. No
counts are subtracted. The [range proof](../adr/0027-unsigned-range.md) removed the last range check
from powered Fibonacci. This comparison excludes code size. The checked
bytecode occupied 3.3967 times as many words as Cairo 0 by geometric mean.
The 11 programs include highly specialized cases. They provide no estimate
of an arbitrary project's speedup.

The [algorithm selection experiments](../../bench/portfolio/README.md)
choose a single program for an input distribution after replay. Binary
powering won the longer Fibonacci comparison. For inputs 0, 1 and 7 the
simpler O2 version took 99 total steps against 313 for powering. Larger
algorithms can increase code size and lose on short inputs. In a separate [128-proof CPU experiment](../../bench/portfolio/README.md#measured-cpu-proof-times),
powering won both selections. On two held-out inputs the sum of median
proving times improved 38% for Fibonacci and regressed 8% for the felt
recurrence. Independent Rust verification and public program/output checks
passed for all proofs. A [64-proof retest](../../bench/portfolio/README.md#retest-after-range-specialization)
of Fibonacci with the range change saved 12% against the baseline on
the held-out inputs, where O1 was faster still. These samples give no
general proof-time guarantee.

## Reproduce

Run `make setup` and `make check` from the repository root. The native
breakdown is written to `build/conform/native.json`. Reproduce the coverage
and performance measurements separately with the following commands.
The [board instructions](../../bench/board/README.md) describe the optional
fork and Cairo 0 environments needed for those comparisons.

```sh
bin=rs/target/release
hs="$(cd hs && cabal list-bin --offline hc-hs)"
check=checker/.lake/build/bin/hc-check
python3 -I tools/check_sierra.py "$bin/hc-oracle" "$bin/hc" "$hs" "$check"
python3 -I tools/check_gas.py "$bin/hc-oracle" "$bin/hc" "$hs" "$check" --check-driver
python3 -I tools/check_proof_scopes.py "$bin/hc-oracle" "$check" "$bin/hc" "$hs"
python3 -I tools/check_native.py "$bin/hc-oracle" "$bin/hc" "$hs" "$check" \
    build/runners/release/o2-run --strict --report build/conform/native.json
python3 -I tools/check_native.py "$bin/hc-oracle" "$bin/hc" "$hs" "$check" \
    build/runners/release/o2-run --strict --gas-boundaries --metered-corpus --work build/gas-cases --report build/gas.json
python3 -I bench/portfolio/gas.py build/gas.json
python3 -I tools/check_budgets.py build/runners/release/o2-run build/gas.json build/gas-cases --out build/transitions.json
git grep -h '^status =' 1479800 -- 'libfuncs/*/libfunc.toml' | sort | uniq -c
python3 -I bench/board/run.py
```
