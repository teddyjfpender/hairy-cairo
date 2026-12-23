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
lowers the result with its own CASM builder. No backend source is generated.

Operations whose code is an algorithm over the reference expressions (stores, calls, enum
dispatch, boxes, dictionary squashing, gas withdrawal) name that algorithm. Its code stays in
each backend, written twice.

`make described-goals` also writes the signatures as goals in Lean
(`checker/HairyCairoChecker/SierraCasm/DescribedGoals.lean`). A goal is only a statement. The
meaning of each operation stays hand-written in the spec, and the kernel checks each proof.

## Consequences

- The two backends no longer check each other's tables: a wrong price or template in the shared
  file is wrong in both. `make check-descriptions` replaces that check. For every operation
  instance of the corpus and of `conformance/descriptions` it compares parameter and output types,
  reference kinds, `ap` changes and prices with the pinned upstream compiler, then the program's
  words and hints. It also makes every single change of a fixed list to every description, and
  fails if a change goes unnoticed.
- Correct programs do not show a missing requirement on generic arguments (`need`). So the same
  command also generates small programs that each declare one operation or one type, over types
  and integers at the edges of the ranges, and compares which of them upstream and each backend
  accept. The mutations of a `need` must change one of these answers. A requirement that upstream's
  type rules already imply is not written, because no program can show it.
- The generated programs are a finite sample: they show a difference, not its absence. They cover
  the declarations only, not the refusals of statements. The backends refuse some declarations of
  `dummy_function_call` and `struct_deconstruct` that upstream accepts. The command lists these two
  operations and fails on any other difference, and on every declaration that only a backend accepts.
- No comparison covers the facts, the slack of buffers, the types' tags or the off-chain variants.
  Code and prices are compared with the Rust evaluator. The Haskell evaluator is compared through
  its CASM, its certificates and the declarations it accepts.
- The two backends still check each other's parser, evaluator, algorithms and CASM builder.
- The file is not trusted for soundness. The Lean checker does not read it, and
  no accepted certificate depends on a generated goal.
- A wrong parameter or result type can also show as a goal that has no proof.
- A mistake in the file's syntax is found when a backend first uses it, and by the test suites.
