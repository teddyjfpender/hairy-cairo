# 0052. Give back the gas that a branch did not use

Accepted for experimental use.

## Context

A function without the gas counter charges for its dearest path on every call. By an
estimate from recorded contract calls, such functions burn 28 of the 157 million gas that remain
after the other passes. Upstream Cairo gives gas back only in
functions that hold the counter, and only at some of their branches.

## Decision

The rule `refund` of `hc optimize --contract` passes the counter through functions that lack it and adds
`redeposit_gas` at the start of cheaper branches. It cannot be used with `--allow-dearer`. The improvement
checker has a rule for a refund that only the new program makes, with a soundness proof.
[Chapter 25](../spec/25-improvement.md) describes the rule.

The counter goes last among the parameters and results. This costs one store for the call and one
for the return. A join of paths with different counters costs one store on each of them.

## Alternatives

- Refund where recorded calls become cheaper on average. It makes the dearest path dearer.
- Split a function by branch. Callers would need the condition before the call.
- Lower the charge without a refund. No single charge fits all paths.

## Consequences

A helper gets the counter only if another rewrite saved enough on its dearest path, so the pass
does little alone. The new program is longer.

After the search the pass removes sites with an estimated saving below 100 gas for each new statement
(`--refund-yield`), or below fifty times that if they only help calls that panic. It keeps those that
the checker needs to accept the program. The estimate gives a branch that ends in a panic 2% of the
runs. Dropping all refunds of such branches would save more code, but a failed
call also pays for gas, and it must not pay for the new stores. The search is limited to 32 candidates, so it can miss
sites. Classes with such functions need `hc-oracle class-repack --pass-gas`, which is off by default.
