# Cairo compatibility and proof coverage

The compatibility target is Cairo 2.19.6. This snapshot uses the native
front end and conformance gates at `36f4984`, with benchmark measurements
from [the board](../../bench/board/BOARD.md) at `f7dbe1d`. The earlier
integration checkpoint is preserved in the history of this file at `4bf94a4`.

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
| Equal gas when the reference returned a gas counter | 2/55 metered corpus programs |
| Sierra equal after declaration renumbering in both modes | 2 corpus programs |
| Byte-identical native Sierra in both modes | 0 corpus programs |
| Project and trait cases | 35 output cases and 20 diagnostic cases agreed in both modes |
| Generated programs, seed 21906 | 538 VM comparisons including 94 panics, plus 38 rejection checks |
| Pinned corelib parser | 165/165 files accepted |
| Upstream parser fixtures | 237/237 decisions matched, including 136 rejections |

The gas difference matters to programs that read gas or approach a budget
limit. The comparison uses a starting budget of 2⁴⁰ and does not establish
equivalence at other budgets. The corpus tests use the actual inputs in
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
| Generic IDs with a proved specialization in the catalogue | 219/287 |
| Complete whole-program certificates | 48/100 |
| Statements left unproved in the registry certificates | 357/26,612 |
| Gas amounts matching both producers, the oracle and the Lean wallet solver | 688/688 |

The registry counts apply to the pinned inputs. Native Sierra can contain
a different set of calls and have a different certificate scope. Partial
certificates rely on the unproved statements. The [kernel](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean)
states the hypotheses and the ill-typed invocation alternative for a complete
certificate. See [verification scopes](../../libfuncs/README.md) and the
[trust base](../spec/02-trust-base.md). In particular, 27 syscall IDs have
checked request and response layouts with the response itself supplied by an
external System contract. Seven IDs use external AIR contracts. The gas
solver uses verifier-supplied local costs. No external review or protocol
approval is implied.

## Off-chain performance

The [benchmark driver](../../bench/board/run.py) starts from the same upstream
Sierra for both optimization paths. The strict path requires an independent
checker verdict for each changed stage. The CASM lift and calling convention
remain trusted. On 131 unmetered programs, the strict path reduced VM steps
on 42 and increased them on one. Its geometric mean ratio to upstream was
0.8702. In metered mode it matched upstream overall. The 11 distinct Cairo 0
workloads gave a strict ratio of 0.7941. Powering and unrolling increase
bytecode size, and short loops can lose steps. The raw report includes
those trade-offs. These are VM step measurements, with no claim about
compiler latency, proof time or on-chain acceptance.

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
python3 -I tools/check_gas.py "$bin/hc-oracle" "$bin/hc" "$hs" "$check"
python3 -I tools/check_proof_scopes.py "$bin/hc-oracle" "$check" "$bin/hc" "$hs"
python3 -I tools/check_native.py "$bin/hc-oracle" "$bin/hc" "$hs" "$check" \
    build/runners/release/o2-run --strict --report build/conform/native.json
git grep -h '^status =' 36f4984 -- 'libfuncs/*/libfunc.toml' | sort | uniq -c
python3 -I bench/board/run.py
```
