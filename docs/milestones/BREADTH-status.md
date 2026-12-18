# Round 5 and breadth checkpoint

18 December 2026 · Cairo 2.19.6 · Previous integration `e0fe160`

Both back ends reproduce the original 60 supported programs and two new ones,
`int_consts` and `uint_narrow`. The Haskell front end still stops at
[`parseCairo`](../../hs/hc-front/src/HairyCairo/Front.hs), which returns
`NotYetImplemented`. An upstream compiler is required for Cairo input.

## What was measured

| Check | Result |
| --- | --- |
| Oracle recompilation and pinned outputs | 76 of 76 programs match |
| Rust and Haskell CASM, certificates and checker acceptance | 62 pass in both implementations, 14 declined by both |
| Oracle certificates using registry claims and upstream gas metadata | 18 complete, 58 partial |
| Generic libfunc IDs invoked by the pinned Sierra | 228 of 287, up from 138 in the original 61 programs |
| Generic IDs invoked by the 62 supported programs | 153 |
| Upstream lowered IR and local gas-cost exports | Both produced for all 76 programs |

The libfunc counts use the generic ID of each Sierra invocation, including
branches that a particular input may never take. They measure corpus coverage.
Each proof has its own preconditions. The hand-maintained [catalogue](../../libfuncs/README.md)
and the [registry](../../checker/HairyCairoChecker/SierraCasm/Sierra.lean) are
separate records. These measurements establish no blanket proof count.

The 14 declined cases and their first unsupported libfunc are pinned in the
[Rust](../../rs/hc-compile/tests/corpus.rs) and [Haskell](../../hs/hc-compile/test/Main.hs)
tests. Both compilers still lack the `sierra-text` command.

## Work preserved

| Branches | Included work and limits |
| --- | --- |
| `fe/syntax`, `fe/sem` | Both pointed to `d196bc4`. [Chapter 15](../spec/15-front-end.md) describes the pipeline. The Haskell syntax tree, token types, Core and Lowered interfaces are present. Parsing, resolution, type checking and monomorphisation remain open. |
| `fe/lower` | `hc-oracle lowered` exports upstream final lowered IR. Native lowering, Sierra generation and `hc-hs compile-cairo` remain open. No program has reached the native front-end fidelity ladder's F1 level. |
| `br/lib-int`, `br/lib-sys` | Six integer cases and nine SHA-512 or Starknet cases with oracle pins. Only the two new integer cases above pass both local back ends. |
| `br/lib-mem` | [Four exploratory sources](../../conformance/probes/memory/README.md) outside the corpus. Three run with the oracle. The earlier coupons draft fails compilation. |
| `r5/trust` | Heap semantics, refinements for unboxing and array operations, and multi-cell constant handling across the checker and producers. The array length proof covers one-cell elements. |
| `r5/gate` | `hc-o2` checks candidates with `--checker` or `HC_CHECK`, retries weaker rewrites and can fall back to unchanged code. Explicit `--unchecked` requests raw candidates. The gas solver builds in Lean. The checker CLI still trusts upstream gas amounts. |
| `r5/repr` | Opt-in interval and congruence analysis, range strengthening and an unchecked certificate draft. Independent validation remains open. |
| `r5/superopt` | The Lean `casm-so` checker builds. The Haskell search and rewrite sources are a draft outside the Cabal project. The driver still imports the missing `HairyCairo.Superopt.Bound` module. |
| `r5/breadth` | Loop preheaders, skipped functions, runner changes and the [108-program benchmark board](../../bench/board/BOARD.md). |

## Assurance

The five newly complete programs are `enum_payloads`, `erc20_event_serde`,
`erc20_supply_u256`, `generics_traits` and `option_result`. The other 13 are listed
in the [Round 4 report](M1-status.md). The theorem still assumes trusted gas amounts,
total memory, an allocation pointer bound and the range-check contract. It retains
the ill-typed invocation alternative. Partial certificates leave some statements
outside the theorem.

The baseline replay rejected all 1,156 claimed Sierra-to-CASM mutations. Of 105
unclaimed mutations, 103 were accepted and 79 of those changed execution.
[Review 2](../../conformance/forgeries/review2/README.md) tracks a narrower set of
VM-error cases with registry claims. The checkpoint has no independent review
or on-chain approval.

## Reproduction

Run `make check` for the corpus and compiler tests. To inspect the additional
exports and registry verdict for one program, run the following from the root.

```sh
case_dir=conformance/corpus/loop_sum
oracle=rs/target/release/hc-oracle
mkdir -p build/inspect
"$oracle" lowered "$case_dir/program.cairo" -o build/inspect/lowered.json
"$oracle" gas-costs "$case_dir/program.sierra.json" -o build/inspect/costs.json
"$oracle" gas-meta "$case_dir/program.sierra.json" -o build/inspect/meta.json
"$oracle" cert --claims registry "$case_dir/program.sierra.json" -o build/inspect/cert.json
checker/.lake/build/bin/hc-check sierra-casm "$case_dir/program.sierra.json" \
  "$case_dir/program.casm.json" build/inspect/cert.json --meta build/inspect/meta.json
```
