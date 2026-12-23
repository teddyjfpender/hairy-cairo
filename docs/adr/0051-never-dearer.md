# 0051. Refuse each Sierra rewrite that can cost more gas on some path

Accepted for experimental use.

## Context

The replays of [ADR 0045](0045-repriced-sierra.md) check the structure of a rewrite. They do not
compare gas. On its own, branch inlining made 38 of the 377 recorded calls more expensive, because
the callee's branches now share one charge with the caller. Selecting sites by total gas on recorded
calls would hide such paths.

## Decision

`hc optimize --contract` accepts a site only if `hc-check sierra-improves` shows that the
new program never costs more on any path, up to the point where the old one runs out of gas. [Chapter 25](../spec/25-improvement.md) states the
claim, its premise and its limits. One checker covers narrow products, both kinds of inlining and
the removal of jumps. It compares whole programs, so a rewrite needs no certificate of its own.

The option is off by default. It conflicts with the rewrites that the checker cannot follow.

## Alternatives

- A rule for each pass. The proofs would repeat the treatment of calls, loops and gas.
- A bound on the total cost. It accepts a path that costs more if another costs less.
- A comparison of CASM. Both layouts and all addresses change, and the claim is about Sierra.

## Consequences

The claim stops where the old program runs out of gas. The new one can go on from there, reach other
requests and use more gas, also in a call that fails in the end. That exception is part of the
definition (`Upto.lacked`, `Upto.starved`) and was measured in [chapter 25](../spec/25-improvement.md).
Whoever turns the option on accepts it.

Some savings are lost, since a site is refused even if the dearer path is never taken in practice.
The search runs the checker several times. A new kind of rewrite needs a move in the graph or a
law, with a Lean proof. The link from the meaning on values to CASM is future work.
