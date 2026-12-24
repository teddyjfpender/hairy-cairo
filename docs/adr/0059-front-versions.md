# 0059. Search over versions of the front end

Accepted for experimental use.

## Context

How much to inline, and in which order to run common subexpressions, duplicate blocks and unused
parameters, has no best answer for all programs. The front end had one setting for the first and left the
others off. Its facts went to a file that no other step read.

## Decision

`hc optimize SOURCE --contract` accepts a Cairo program (a `.cairo` file, a `Scarb.toml` or a
directory). It compiles the program with six inlining limits and the orders of the three passes. A pass that
changes nothing ends its branch of the search, and equal programs are used once.

The output with default settings is the original. The pinned compiler prices each version, and the cheapest
one that `hc-check` accepts against the original is where the rules for Sierra start. At most 16 versions are
checked. The price of a program includes what its entry points need, since their caller pays that.
Limits of recursion from [`hc-facts/v1`](../spec/19-facts.md) up to 4,096 say how often a loop runs in that
price. They are an estimate, and a wrong one can only pick a worse version.

The comparison is the only thing that covers this step. It says that the version costs no more than the default
output and does the same. It does not say that the default output is right for the source.

## Alternatives

- Turn the passes on by default. They have no proof, and on most programs they change nothing.
- Search in the front end with a cost model. The official compiler is the better judge.

## Consequences

`hc verify` compiles the source again with default settings, so it needs `hc-hs`. It does not search.

A function that needs a builtin before it withdraws gas has no entry price in the comparison. It is
reported and left out, and then the checker refuses a version that changes it.

Deployed classes arrive as Sierra, so they get no versions. `hc-hs` compiles only a subset of contracts.
Value ranges still have no reader: the checker derives ranges inside a function itself and cannot take one
from a file.
