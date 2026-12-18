# 0044. Check division by a singleton under the reference gas schedule

Accepted.

## Decision

When Sierra proves the divisor is a positive singleton and upstream
chooses the small-divisor algorithm, the optional off-chain lowering can
use six assertions and four AP cells. The ordinary lowering uses seven
assertions and five AP cells. Both consume three range-check cells.

Write `B = 2^128`, `p` for the field prime, `d` for the typed divisor,
`x` for the dividend and `q,r` for the DivMod hint outputs. Check that
`r`, `r + (B - d)` and `q` are all in `[0,B)` and assert `x = d*q + r`
using a temporary for the product. The first check prevents field wrap
when forming the biased residual. The second implies `r < d`. The
small-factor bound `(d+1)*B < p` ensures the final equality also holds
over natural numbers. No signature, application, test input, debug
name or output of a hint can select this optimization.

[The refinement](../../spec/HairyCairoSpec/Refine/Libfuncs/ConstantDiv.lean)
checks these assertions against the typed Sierra quotient and remainder.
The checker reads both bounds from the concrete divisor type. It matches
the changed hint cells, resulting AP, range-check uses and full fragment.
Correct typing, the VM model and builtin behavior are assumptions of the
compiler proof. AP alignment and compaction can change the net saving
at the caller.

## Replay

Use `--compact-arithmetic` with `--preserve-gas --costs TABLE` for both
`hc optimize` and `hc verify`. This option also enables [short unsigned
products](0043-metered-products.md). The independent `--compact-products`
option keeps its original semantics and receipt format. A changed lowering
requires a new `hc-check/sierra-casm-arithmetic/v1` receipt, the original
complete lowering, unchanged Sierra and identical trusted charges. The
metered executable remains an off-chain artifact. This optimization has
no claim on the gas schedule used to price transactions.
