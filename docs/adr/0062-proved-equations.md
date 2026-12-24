# 0062. Equations that a user can prove

- Status: Accepted for experimental use
- Date: 2026-12-24

## Context

The improvement checker let one program skip an operation only if its operands were constants or the
same operation had run before. A right rule about two different operations, such as
`(a - b) + b = a`, was refused, and the report asked for a law in a proof file without saying which
one. The person who writes a rule for a compiler is often not a Lean expert.

## Decision

- An equation says that an operation takes a branch and gives results if its operands are results of
  earlier operations at certain branches, or numbers. It is data with a proof in one structure
  ([`Equations.lean`](../../spec/HairyCairoSpec/Improve/Equations.lean)).
- The checker takes the list of equations as an argument. Its theorem holds for every list. `hc-check`
  uses `Rules.library` ([`Rules.lean`](../../spec/HairyCairoSpec/Improve/Rules.lean)).
- `hc rule --lean spec` writes the equation of a rule, tries one tactic, and prints the entry for the
  library or the numbers that are left. `--proof FILE` checks a proof by hand.
- The library starts with sums and differences that undo each other, a short division by a larger
  number, and a second remainder by the same number.
- The equation is about values without types. A rule that needs the range of a type has no equation
  unless an operation in `given` implies the range.

## Consequences

- A new equation adds nothing to what a reader trusts beyond the meanings of operations that the claim uses
  already. It needs a build of `hc-check`.
- `hc rule` accepts a file with a proof only if Lean finds no other axioms in it. The proof runs on the
  machine of the person who wrote it. A certificate never depends on it.
- A match on a negated `bool` is still open. It needs a step that pairs two matches with swapped
  branches.
