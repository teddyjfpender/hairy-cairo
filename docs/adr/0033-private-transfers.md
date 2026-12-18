# 0033. Reduce funded transfers in a private dictionary

**Proposed**

## Context

An unmetered function can initialize a private dictionary, perform many
checked transfers, read its contents back and destroy the dictionary.
A simple change to a multiplication inside the loop leaves all the
dictionary accesses in place. Even when the result does not expose
those accesses, Cairo returns a gas refund for repeated keys.

## Decision

Consider batches that visit keys in ascending order, with payment
`a*r + k + b` from key `k` to its reflection `n-1-k` in round `r`. Require a
private, freshly created dictionary with a common opening balance `s`,
no other effects and no escaping dictionary, entries, or squashed data.
The fast path must check its numeric bounds at runtime. All other inputs
retain the original code with its conditional payments and panic paths.
Only unmetered entry points are eligible.

The [arithmetic proof](../../spec/HairyCairoSpec/Opt/Ledger.lean) establishes
a balance invariant at every point in the payment order. The recipient
reads the dictionary after the debit, including when a key pays itself.
If `n` and the round count `t` are below 2¹⁶ and `s` is below 2⁹⁶,
`s ≥ n*t` and `s ≥ a*t + n + b` suffice to fund every payment. After
all rounds, key `k` holds `s + t*(n-1-2*k)`. The result is the total,
a weighted checksum and the accepted transfer count.

| Observable | Value |
|---|---|
| Total | `n*s` |
| Six times the checksum | `n*(n+1)*(3*s+t-n*t)` |
| Accepted count | `n*t` |
| Repeated accesses | `n+4*n*t` |

The repeated count includes the final read of every initialized key.
The pinned 2.19.6 lowering refunds 4,050 per repeated access. Compare the
actual returned gas token even when the program uses no withdrawals.

## Consequences

The list of private arena allocations and range checks can change. The
unmetered contract observes return or panic data and the gas token and
requires a valid final arena. Removing the temporary dictionary leaves
the incoming arena unchanged. This is inappropriate for a program
observing its access history. A complete base certificate still requires
a proof of the original squash. Neither the algebra nor an accepted
rewrite upgrades the scope of a partial lowering.
