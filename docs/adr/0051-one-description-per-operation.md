# 0051 One description per Sierra operation

- Status: Accepted
- Date: 2026-12-22

## Context

Each backend held its own tables of signatures, branches, reference kinds, `ap` changes and
prices, and its own copy of every code template. A change had to be made four times. Issue 50
asks for one description per operation.

## Decision

`libfuncs/operations.sierra-ops` describes every operation once. The format is in
`libfuncs/README.md`. Each backend reads the file with its own parser and its own evaluator, and
lowers the result with its own CASM builder. There is no code generator and no generated source.

Operations whose code is an algorithm over the reference expressions (stores, calls, enum
dispatch, boxes, dictionary squashing, gas withdrawal) name that algorithm. Its code stays in
each backend, written twice.

## Consequences

- The two backends no longer check each other's tables: a wrong price or template in the shared
  file is wrong in both. Comparison with the pinned upstream compiler replaces that check, and
  mutated descriptions show that the comparison can fail.
- The two backends still check each other's parser, evaluator, algorithms and CASM builder.
- The file is not trusted for soundness. The Lean checker does not read it.
- A mistake in the file's syntax is found when a backend first uses it, and by the test suites.
