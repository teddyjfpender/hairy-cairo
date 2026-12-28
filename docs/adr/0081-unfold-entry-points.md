# 0081. Write entry points as one tree

Accepted for experimental use.

## Context

An ordinary token call spends most of its gas on requests to Starknet, and these have to stay. Of the rest, much goes
to code around calls: results are packed and matched again, values move to the top of the stack for a call, and a check
that has already passed runs again in the next function. The rules of `hc optimize` look at one place at a time and
cannot remove this.

## Decision

`hc-opt unfold` rewrites an entry point as one tree. It opens each call and copies the code after each join, as long as
the paths know different things. On each path it then knows the variants, the structs and the results so far. So a
match on a known variant goes away, and so does a checked operation that already ran on the same operands. It stores a value only where
an operation needs it in a cell. Paths that come to the same place with the same knowledge share the code again.

The pass is not trusted. `hc-check sierra-improves` compares the whole new class with the old one, with no change to the checker.
`tools/unfold_class.py` keeps the functions that it accepts. It is a separate step and no rule of `hc optimize`, like
[known calls](0077-known-calls.md).

The checker needs some help from the program, and none of it costs gas:

- It finds the result of a repeated operation by its name. So a value with that name stays alive until the place
  where the old program repeats the operation.
- It passes an extra refund of the new program at once. So each refund of the old program stays, with an empty struct before it that
  makes the new program wait for the old one.

## Alternatives

- Inline calls first and leave the rest to the rules of `hc optimize`. Without the copies after joins, the variants stay unknown.
- Let the checker pass a refund that only the old program makes. The proved graph has this move, but the search for a
  graph does not use it. It would save up to 1,700 gas more in a `transfer_from` of the pinned ERC20. It changes a definition
  below the frozen statements, so it is left for later.

## Consequences

The code gets much longer, for the pinned ERC20 more than three times. That costs more when the class is declared, and the
network has a limit. The old helper functions stay in the class, although nothing may call them any more.

Entry points with a loop stay as they are. In classes with much of that the step changes little.

`hc verify` does not cover the step. `hc certify NEW --original OLD` does.
