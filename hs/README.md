# Haskell compiler and optimizer

[What verification covers](../docs/reference/coverage.md) has the present numbers. An older
[compatibility report](../docs/milestones/BREADTH-status.md), for Cairo 2.19.6, separates
native Cairo compilation, lowering of pinned Sierra, and proof coverage.
Each test answers a different question. Exact CASM agreement for a Sierra
program says nothing about how a front end chose that program.

| Package | Role |
|---|---|
| `hc-core` | Felt arithmetic, resource reports and the common test kit |
| `hc-front` | Parser, name and trait resolution, type and ownership checks, lowering, Sierra generation and project loading |
| `hc-sierra` | Versioned JSON and text readers, type and libfunc registry |
| `hc-casm` | Instruction model, encoding, assembly and CASM builder |
| `hc-compile` | Sierra to CASM, including gas and allocation pointer analysis |
| `hc-cert` | Encoding certificates and Sierra lowering witnesses |
| `hc-opt` | Cost model, Sierra rewrites, CASM optimization and candidate search |
| `hc-cli` | `hc-hs` compiler entry point |

## Build and compare

Run the following from the repository root. The Makefile prepares the frozen
Cabal dependency set and selects the Command Line Tools SDK on macOS.

```sh
make setup
make hs rs lean runners
make test-hs
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
mkdir -p build/haskell
"$HC_HS" compile-cairo conformance/corpus/loop_sum/program.cairo \
    -o build/haskell/native.json
"$HC_HS" compile-sierra build/haskell/native.json \
    -o build/haskell/main.casm.json --claims registry \
    --cert-v1 build/haskell/proof.json --gas-meta build/haskell/gas.json
rs/target/release/hc-oracle gas-costs build/haskell/native.json \
    -o build/haskell/costs.json
checker/.lake/build/bin/hc-check sierra-casm-complete \
    build/haskell/native.json build/haskell/main.casm.json \
    build/haskell/proof.json --costs build/haskell/costs.json \
    --meta build/haskell/gas.json --json
```

`make conform` compares the Haskell and Rust backends with the pinned
upstream compiler and replays the checker on their outputs. The
`--claims registry` option asks the producer to claim every supported
statement. The default `baseline` set is smaller. A registry witness may
still be partial. Use the complete checker above or the
[driver's strict publication policy](../docs/reference/commands.md#choose-the-verification-policy)
to require all statements. The wallet solver uses the verifier's cost table.
See the [trust base](../docs/spec/02-trust-base.md) for assumptions on
memory, builtins and external effects.

## Optimize

The [off-chain example](../docs/reference/optimizer.md#build-and-verify-optimized-code) runs
the rules of `hc-opt` through the Rust driver. `hc-opt rules` lists them. The
driver replays each accepted change and records the exact inputs and
outputs. A rule can decline a program.
A checked rewrite and a complete base lowering are separate requirements.
The [board](../bench/board/BOARD.md) reports accepted changes and actual VM
resources. For gas-sensitive workloads use the pinned upstream front end
through `hc compile-cairo --frontend upstream`. Native gas withdrawals
can differ even when return values match at a large budget.
