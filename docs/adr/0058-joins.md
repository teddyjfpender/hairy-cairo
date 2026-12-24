# 0058. Give each way into a join its own copy of the code after it

Accepted for experimental use.

## Context

Sierra needs a value in the same cell on each way into a join. Stock Cairo therefore pushes all live
values again on each way, and jumps on all but one. The only pass against stack moves was `share`,
which saves 0.01%.

## Decision

The rule `joins` copies the code after a join, up to the next join or the return, into each way. The copy
uses the values where they are, so most pushes and the jump go away. The pass removes all pushes, asks
the 2.22.0 compiler, and puts back those behind each complaint.

A copied region has at most 64 rows, a join adds at most 96, and the estimated saving must be 8 gas
for each new row. The rule runs before `refund` and is in the default set. It has no certificate of its
own: [the improvement checker](../spec/25-improvement.md) pairs each copy with the original rows and refuses
a site that can cost more on some path.

## Alternatives

- Choose better cells for the locals of a function. Sierra does not name cells, except for
  `store_local`, so a rewrite of Sierra can only add or remove stores.
- Copy without a limit. The class size limit of the network and the price of longer code are against it.

## Consequences

The code gets longer in some classes. The limits were chosen on the recorded contracts, and
[chapter 28](../spec/28-results.md) has the results there and elsewhere. The search takes longer.
Pushes inside a straight piece of code, before a call or in a loop, stay as they are.
