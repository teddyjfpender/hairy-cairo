# Cairo compatibility and proof coverage

**18 December 2026** · Cairo 2.19.6

The strongest result is in off-chain execution. Across 131 unmetered programs
the checked pipeline used 0.7039 times the upstream VM steps by geometric
mean. It used fewer steps on all 11 distinct Cairo 0 comparisons. In the standalone VM, eight also met all runtime resource limits
together. Metered compatibility is the largest practical gap. At the observed execution transitions, 36 of 55 programs with visible gas counters differed in status or return data.

This report distinguishes three starting points. The source tests compile
Cairo with our Haskell front end. The proof counts apply to pinned upstream
Sierra. The board starts both optimizers from the same upstream Sierra.
Those results cannot be combined into a claim of end-to-end source proofs
or on-chain readiness.

The full repository gate passed at `729394f`. Focused runs cover the
[benchmark board](../../bench/board/BOARD.md) using `5b732b9`,
native gas transitions at `66e39f4`, [strict publication](../../README.md#choose-the-verification-policy)
at `9377841` and the pinned Scarb examples at `1cd436f`.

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
| Equal gas and adjacent budget probes when a counter is visible | 18/55 metered corpus programs |
| Matching runtime resource counts at `66e39f4` | 35/99 unmetered and 39/100 metered |
| Sierra equal after declaration renumbering in both modes at `66e39f4` | 21 corpus programs |
| Byte-identical native Sierra in both modes | 0 corpus programs |
| Project and trait cases | 128 execution, 135 diagnostic and one mode-dependent case agreed at the full gate |
| Generated programs, seed 21906 | 1,532 VM comparisons including 314 panics, plus 50 rejection checks |
| Pinned Scarb workspace | 19 upstream modules and a consumer, 42 VM comparisons, four complete lowerings, seven expected refusals |
| Pinned corelib parser | 165/165 files accepted |
| Upstream parser fixtures | 237/237 decisions matched, including 136 rejections |
| Parser cross-checks | 2,209 compiler fixtures, 4,409 mutations and 800 operator pairs matched |

The ordinary comparison uses a starting budget of 2⁴⁰. Of 55 cases with
visible meters, 18 matched on spend and every sampled budget. Fifteen
cases differed in status or return data near [observed spend](../../bench/portfolio/results/gas.json).
The stronger [execution transition test](../../bench/portfolio/results/transitions.json)
found differences on 36. Withdrawals can require gas that a program later
returns. For example, `account_multisig` succeeded at 227,681 upstream.
Native execution panicked at that budget and succeeded at 242,111.
These are [witnessed transitions](../../bench/portfolio/README.md#metered-compatibility)
for the tested inputs. The corpus tests use the actual inputs in
the test suite. They do not establish type checking of all of corelib,
support for arbitrary Scarb plugins or compatibility with every Cairo
project. `--frontend upstream` selects the explicit pinned front end for
users who need its Sierra or its gas behaviour.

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
| Generic IDs with a proved specialization in the catalogue | 251/287 |
| Complete whole-program certificates | 82/100 |
| Statements left unproved in the registry certificates | 116/26,612 |
| Gas amounts matching both producers, the oracle and the Lean wallet solver | 688/688 |

The registry counts at `9377841` apply to the pinned inputs. Strict mode published all 82 complete lowerings and withheld the 18 partial ones. Native Sierra can contain
a different set of calls and have a different certificate scope. Partial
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
on 44 and increased them on one, `generics_traits`, by one step. The
geometric mean ratio to upstream was 0.7039. In metered mode it matched
upstream overall. The 11 distinct Cairo 0 workloads gave a step ratio
of 0.2276. The [narrow product check](../adr/0024-narrow-product.md)
reduced dictionary transfers from 8,271 to 7,247 steps against 8,063 for
Cairo 0. Its dictionary squash lowering still has an incomplete certificate.
Recursive Fibonacci wins by just one step and is sensitive to ABI conventions.

| Comparison with Cairo 0 | At or below across 11 distinct workloads |
| --- | --- |
| Checked VM steps | 11 |
| Steps, memory holes and all builtins together, stock runner | 0 |
| Same criteria, standalone unmetered VM | 8 |

The paired runs of the same code observed one fewer memory hole on
every unmetered program when the runtime cost table was omitted. No
counts are subtracted. The [range proof](../adr/0027-unsigned-range.md) removed the last range check
from powered Fibonacci. Array sorting, dictionary transfers and
u256 arithmetic still exceed at least one standalone resource baseline.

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
git grep -h '^status =' 9377841 -- 'libfuncs/*/libfunc.toml' | sort | uniq -c
python3 -I bench/board/run.py
```
