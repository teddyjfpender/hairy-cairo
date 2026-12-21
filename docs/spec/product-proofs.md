# Use the Lean specification to change either compiler

Start with a consumer-owned Cairo file and the checker from a reviewed revision. Both native paths use the Haskell frontend. A shared lowering error can make both return the same wrong value. The checker therefore derives the expected value from the original file and proves each machine independently realizes it.

## Try a change

After `make setup lean hs rs`, run this from the repository root.

```sh
set -e
hs=$(cd hs && cabal list-bin --offline hc-hs)
d=$(mktemp -d)
cat > "$d/input.cairo" <<'CAIRO'
fn main(x: felt252, y: felt252, z: felt252) -> felt252 {
    x * y + z * x
}
CAIRO
python3 -I tools/prove_products.py "$d/input.cairo" --hs "$hs" --optimize --out "$d/result"
cat "$d/result/candidate.cairo"
python3 -I tools/prove_products.py "$d/input.cairo" --replay "$d/result" --policy strict
```

The first command compiles privately and publishes a new directory only if all required proofs pass. The last command needs the checker and the original file, with no compiler invocation. It rechecks both versions, every declaration, the lowering certificates and the actual machine images. It compares the reconstructed receipts with `proofs.json`. A changed original, weaker policy, missing comparison, different checker binary or stale artifact fails. To evaluate a bundle under a different checker build, invoke the low-level commands below and keep the new receipts separate.

| Proposed change | Options to use with `--out` | Policy for replay |
| --- | --- | --- |
| Current native products | `--hs "$hs"` | Omit `--policy` |
| Automatic factoring, inlining and redundant branch removal | `--hs "$hs" --optimize` | `strict` |
| External source rewrite | `--hs "$hs" --candidate rewrite.cairo --policy non-increasing` | `non-increasing` |
| New binaries with the same input | `--hs "$hs" --rust old/hc --new-hs new/hc-hs --new-rust new/hc --policy equivalent` | `equivalent` |

Unset candidate binaries reuse the baseline paths. A replacement Haskell binary is also the frontend for the candidate Rust driver. When proposing a change, the policy must hold separately for both old-to-new comparisons. A strictly improved Rust backend with an unchanged Haskell backend can use the weak policy for the bundle and a separate strict comparison of the Rust pair. The native Haskell-to-Rust baseline comparison always requires functional equivalence. No producer or candidate may provide the expected return value.

Use `--target-cairo 2.19.6` or `--target-cairo 2.22.0` to check just that release. Use `--entry main --id 0` for a single method instead of the default whole unit. Supply the same choices for replay. The whole-unit policy checks a nonempty file and consumes both complete function tables in declaration order with IDs starting at zero. It rejects additional, dropped or reordered IDs. A change that intentionally removes helpers needs the narrower entry claim.

## What the proof means

[FieldProgram.readAll](../../spec/HairyCairoSpec/Source/FieldProgram.lean) parses the independent [unmetered field fragment](automatic-proofs.md#scope-and-refusal). For each declaration and **every** field valuation, [compareAll](../../checker/HairyCairoChecker/Source/Products.lean) constructs a `Covers` proof. Each row contains a `Related` proof over a pair of replay trees.

* Each side supplies a concrete immutable memory and a complete execution through the restoring RET. The theorem includes evaluation of the typed Sierra function. There is no target-existence premise.
* `agreement` compares any pair of permitted returning `Automatic.Run` executions at the common inputs. The scalar matches the source and both caller frames are restored, even with separate memories and load bases. The progress theorem applies to prefixes on the constructed image.
* The cost comparison counts executed VM instructions including the outer RET on the **constructed** runs. `equivalent` imposes no cost bound. `non-increasing` requires candidate steps ≤ baseline steps on every input. `strict` requires < on every input. The proof makes no cost claim for alternative witnesses, gas, wall time, proving cost or fees.
* Each tree reports conservative inclusive bounds across all leaves. If bounds overlap, the checker can prove corresponding zero tests equivalent and recurse on both arms. When it cannot justify the correlation, it refuses. A refusal can mean incomplete proof search.
* [Polynomial](../../checker/HairyCairoChecker/Source/Polynomial.lean) translates expressions into the existing optimizer algebra with proofs of evaluation. Opposite signs are interchangeable only for a zero test. Before expansion the fallback limits each expression to 256 terms and a conservative degree bound of 64. The exact equality rule runs first.
* [Factor.optimize](../../checker/HairyCairoChecker/Source/Factor.lean) proves its AST rewrites for every valuation. `hc-check suggest-field FILE` only prints a proposal. The renderer expands earlier pure calls and lets and may remove `#[inline(never)]`. Replay checks the resulting code against the original expression even if the proposal generator is replaced.

The bundle records compiler hashes for reproducibility. The proof concerns the captured source, LIR, Sierra, CASM and certificates. It does not attest who produced those files or prove all executions of the Haskell and Rust compiler implementations correct. Use trusted build isolation for running candidate tools. The candidate text is a build input. Only the consumer's original file defines the theorem. The checker requires complete typed backends, unmetered native LIR replay, and a common profile. Receipts have `production: false`. This fragment has no external state, deployment, gas, heap, hints, loops or panic semantics.

## Replay individual pairs

Each directory contains `sierra.json`, `casm.json`, `cert.json`, `lir.json` and `lir-cert.json`. The source and the entry IDs are consumer inputs. Neither debug names nor receipt hashes select a theorem.

```sh
check=checker/.lake/build/bin/hc-check
p="$d/result/2.22.0"
"$check" unit-compare 2.22.0 "$d/input.cairo" strict "$p/rust" "$p/new-rust" --no-gas --json
"$check" entry-compare 2.22.0 "$d/input.cairo" main strict 0 "$p/haskell" 0 "$p/new-rust" --no-gas --json
```

## Regression coverage

`make test-products` is part of `make test-assurance`. [The recorded run](product-proofs-run.json) contains the inputs, proposals, per-function bounds and unit refusals. Four programs use automatic rewrites. A fifth supplies a separate candidate with the direction of a comparison reversed. Both products and both versions yielded the same bounds.

| Example | Baseline steps | Candidate steps |
| --- | ---: | ---: |
| Common factor | 4 | 3 |
| Factoring both arms | 5 | 4 |
| Eliminate equal arms and factor | 5 | 3 |
| Helper by itself | 4 | 3 |
| Caller after inlining and factoring | 10 | 4 |
| Reversed predicate, unequal branch lengths | 7–9 | 6–8 |

The last comparison needs a proof relating the branch predicates because the bounds overlap. A separate mutation improves only the longer branch. It passes `non-increasing` and fails `strict`. Changing a helper that the selected entry never calls passes the entry claim but fails whole-unit verification. Other controls exercise shared wrong results, sign reversal of the output, stale LIR, version mismatches, altered policies, forged receipts and refusal before publication.

A larger generated unit uses seed 78591. It contains 96 generated declarations plus a caller. Both native compiler paths passed the strict policy for all 97 on both versions. Of those declarations, 64 went from 4 steps to 3, 32 went from 6 to 5, and the caller went from 8 to 5. The batch report records the source hash, proposed source hash, CASM hashes and the distribution of proved bounds. These are small synthetic field programs. The figures do not predict a speedup on a deployed contract.

To repeat with new identifiers, coefficients and operands after building the checker, choose new seeds.

```sh
python3 -I tools/check_products.py --checker checker/.lake/build/bin/hc-check \
  --hs "$(cd hs && cabal list-bin --offline hc-hs)" --rust rs/target/release/hc \
  --seed 3521 --batch-seed 78591 --report build/conform/products.json
```
