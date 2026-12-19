# 0043 Check a smaller unsigned product under the original gas schedule

Accepted on 18 December 2026 for off-chain experiments.

## Motivation

The stock verifier for a 128-bit product uses nine range-check cells.
A contract that frequently computes wide integer products can spend a
substantial part of a swap or loan calculation checking those products.
Changing the number of cells moves every later range-check pointer.
A peephole edit to the verifier alone would leave stale references.

## Arithmetic

Let `B = 2^64`, `D = B²` and split `a = a₁ B + a₀`. For a proposed
product `hi D + lo`, the new verifier checks

```text
hi B + B = x + a₁ b
x B + lo = a₀ b + D
```

The bias B gives a unique unsigned witness `x` below D. The
[arithmetic proof](../../spec/HairyCairoSpec/Opt/Wide.lean)
shows that every valid product has this witness, that the field
equations lift to integer equations under the bounds, and that the
equations imply the original product. The
[instruction proof](../../spec/HairyCairoSpec/Opt/WideLower.lean)
connects the layout to the arithmetic. The stock split hint remains
constrained. The local verifier uses 16 instructions, 10 AP cells and
six range-check cells in place of 23, 15 and nine respectively.

## Interface

Add `--compact-products` to both `hc optimize` and `hc verify` together
with `--preserve-gas --costs TABLE`. The caller still supplies the
original Sierra bytes, original schedule and any fixed entry costs.
This option selects the separate `hc-offchain/products/v1` bundle type.
When the alternative lowering is used, replay requires two complete
receipts.

* The ordinary receipt covers the stock layout and metering.
* The `hc-check sierra-casm-products` receipt covers the entire
  alternative lowering, including the new AP changes and range-check
  references. It must bind the same Sierra, gas metadata and cost table
  as the ordinary receipt. This is a different layout from the one
  authorized by an ordinary receipt.

The subsequent CASM layout pass is checked separately as described in
[0042](0042-metered-compaction.md). The reported range-check count can
decrease by three per verification. The original metered behavior still
relies on the range-check segment contract, Sierra typing and the
runtime assumptions of each lowering. The schedule is deliberately
unchanged. A smaller trace does not imply reduced Starknet fees, a
measured prover speedup or a class that a sequencer will accept.

## Reproduction

The [contract suite](../../bench/contracts/README.md) records the
original and candidate resource counters and checks the ordered host
effects. Both sides use the same starting budget and independent states.
The [metered board](../../bench/board/metered.py) also exercises alternate
arguments and withdrawal boundaries when available.
