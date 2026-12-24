# 0058. An operation workbench

- Status: Accepted for experimental use
- Date: 2026-12-23

## Context

[0055](0055-one-description-per-operation.md) describes each Sierra operation once. To add or
change one, an engineer still had to write the tests, the attacks and the Lean statement by hand,
and mistakes showed up late and without a line.

## Decision

- `hc op FILE` checks operations that a file describes. The file also has the reference function,
  in blocks that the backends never read. [The guide](../operation-workbench.md) has the format.
- Every line of its output is marked compared, measured or proved. The search for dishonest runs
  counts as measured. What it finds must first run on cairo-vm without hints.
- The Lean goal is about the emitted instructions, for every memory that satisfies them. Its
  definitions are in `spec/HairyCairoSpec/Refine/Operation.lean`. A proof may use only `propext`,
  `Classical.choice` and `Quot.sound`.
- The checker does not import that module and never sees such a file. Shipped descriptions, prices
  and certificates do not change. `hc compile --operations FILE` is off by default, says that it
  proves nothing, and refuses the options that ask for a certificate.
- `make check-operations` runs samples and seeded mistakes, and is part of `make check`.

## Consequences

- A cheaper template or a new operation can be tried in minutes, with its price and a proof goal.
- The tool trusts the engineer's reference function. A wrong one gives a wrong goal.
- The goal has the arguments in parameter cells and covers the range-check builtin only. Joining an
  operation to the checker needs its general proof as before.
- The Lean text and the tests come from the same reference function, through two small
  translations. A mistake in one of them can make an unproved goal differ from what was tested.
