# 0033. Reduce funded transfers in a private dictionary

**Accepted**

## Context

An unmetered function can initialize a private dictionary, perform many
checked transfers, read its contents back and destroy the dictionary.
A simple change to a multiplication inside the loop leaves all the
dictionary accesses in place. Even when the result does not expose
those accesses, Cairo returns a gas refund for repeated keys.

## Decision

Match batches that visit keys in ascending order, with payment
`a*r + k + b` for literal `a, b < 2^32` from key `k` to its reflection `n-1-k` in round `r`. Require a
private, freshly created dictionary with a common opening balance `s`,
no other effects and no escaping dictionary, entries, or squashed data.
The fast path must check its numeric bounds at runtime. All other inputs
retain the original code with its conditional payments and panic paths.
Only unmetered entry points without internal callers are eligible.

The [recognizer](../../checker/HairyCairoChecker/Opt/Fold/Ledger.lean)
tracks symbolic operands across locals, spills, jumps and calls. It
checks both iterator arms, the order of reads and writes and all
success-path returns. A guard excludes every arithmetic failure on
that path. Each comparison hint selects a branch that must supply its
own range-checked difference. A miss calls the original, relocated body
with the advanced range-check pointer. The other arguments are unchanged.
The checker reconstructs both the plan and code, including fallback
instructions and hints, independently of the Haskell emitter.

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
rewrite upgrades the scope of a partial lowering. The symbolic interpreter,
mapping to CASM and unmetered entry convention are trusted code.

## Checks

[`check_ledger.py`](../../tools/check_ledger.py) compares the two VM
programs with a sequential model of the checked payments. It varies
rates, fees, parameter order, self-payments and insufficient funds.
Large batches at the guard limits use an independent sum of final
balances. They are excluded from the paired VM count. The tests also
require rejection of changes to the payment, final observations,
refund-producing access history, metering mode and certificate.
[`check_optimized.py`](../../tools/check_optimized.py) builds and
replays both front ends and checks that a change to the rate is refused,
even after the artifact digest has been updated.
