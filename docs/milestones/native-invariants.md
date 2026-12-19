# Native frontend invariant checks

Native Cairo compilation checks the [Core and Lowered representations](../spec/15-front-end.md)
before publishing Sierra. A failure reports an invariant ID, a byte span and
the function name. Lowered errors also identify the block. Generated helpers
and declarations without a source location can report bytes 0–0.

| Invariant | What is checked |
| --- | --- |
| INV-CORE-1 | Closed monomorphic functions, bound template variables, declared type arities and root identities |
| INV-CORE-2 | Lexical bindings, patterns, product and enum layouts, control flow, call signatures, references and coupons |
| INV-CORE-4 | Builtin sets and panic propagation after loop lifting and effect inference |
| INV-CORE-6 | Extern identifiers in the Sierra registry |
| INV-CORE-7 | Resolved trait calls and supported intrinsic names |
| INV-LOW-1 | Declared parameters and variables, definitions dominating uses |
| INV-LOW-2 | Operation inputs, branch arities, result layouts, user functions and returns |
| INV-LOW-3 | Linear consumption, explicit duplication and destruction, resource permissions |
| INV-LOW-4 | Builtin parameter and return prefixes for functions retained from Core |
| INV-LOW-5 | Panic result ABI and panic payload construction |
| INV-LOW-6 | Preservation of the original value and snapshot annotation |
| INV-LOW-7 | Reachable blocks, valid successors, acyclic edges and match fallthrough |
| INV-LOW-8 | Fully materialized edge transfers and identical live bindings at joins |

[Core lint](../../hs/hc-front/src/HairyCairo/Front/Core/Lint.hs) runs after
monomorphization. The effect check walks backwards from primitive requirements
through ordinary and coupon calls. It shares the primitive effect rules with
inference. Some intrinsic checks at the Core stage cover arity only.

[Lowered lint](../../hs/hc-front/src/HairyCairo/Front/Lower/Lint.hs) replays the
final blocks after ownership, placement and pruning. It uses the local Sierra
registry to specialize declarations without emitting statements. Branches
consume their inputs once and bind results independently. A consumed identifier
can be rebound, as in a stack store. A live binding cannot be overwritten.
Generated helpers without a Core counterpart are checked against their own
signatures. The checks do not establish source equivalence, gas parity or the
correctness of the shared registry.

Run the [Core controls](../../hs/hc-front/test/CoreLint.hs) and
[Lowered controls](../../hs/hc-front/test/LowerLint.hs) from the repository root.
They construct the IR directly and check that malformed cases fail with the
expected ID and location.

```sh
cd hs
cabal test hc-front:hc-front-test --test-show-details=direct
```
