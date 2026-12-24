# Libfuncs

One directory per generic libfunc of upstream cairo-lang 2.22.0 (the ids are
`CoreLibfunc::supported_ids()`; `index.json` lists them). This directory is data only.

```
libfuncs/<id>/
  libfunc.toml       id, status, Lean module of the proof, upstream source paths
  cost.json          per-invocation cost, upstream vs hairy-cairo (UNMEASURED until reproduced)
  lower_bound.json   lower bound on any sound implementation, with its argument (UNMEASURED)
```

`status` moves through `unimplemented` → `reproduced` (byte-identical CASM to upstream) →
`certified` (a Lean refinement proof, named in `lean_module`) → `improved` (cheaper than upstream
under the calibrated cost model, still certified). `tools/lint_structure.py` rejects `certified`
or `improved` without a `lean_module`.

A status of certified applies to the specialization and relation described
in the notes. The optional proof_scope field records an additional assumption
or limit on the result. See [ADR 0018](../docs/adr/0018-system-records.md) for
the scope names, the external System and builtin contracts, and how the checker
reports applicable scopes for each program.

Upstream source paths are relative to the cargo registry (`~/.cargo/registry/src/*/`); they cite
the files, nothing is copied. `casm_source` points at `invocations/mod.rs` when no module of the
same name exists in `cairo-lang-sierra-to-casm`.

Regenerate with `make libfuncs` (hand-edited `status`, `lean_module`, `proof_scope`, `notes` and measured JSON
files are preserved).

## Operation descriptions

`operations.sierra-ops` describes each operation once: generic arguments, signature, branches,
reference layout, builtins, `ap` change, price and code template. Each backend reads it with its
own parser and evaluator ([ADR 0055](../docs/adr/0055-one-description-per-operation.md)).
`make check-descriptions` compares the file with the pinned upstream compiler. After a change
of a signature, `make described-goals` rewrites the goals in Lean, and `make test-lean` checks
which of them are proved. The [operation workbench](../docs/operation-workbench.md) tests a new or changed
operation before that.

A statement ends at the end of its line, except inside brackets. `#` starts a comment.

| Declaration | Meaning |
|---|---|
| `tag NAME d0 .. d7` | A user type id as eight little-endian `u32` digits, written `$NAME`. |
| `fn name(params) = e` | A compile-time function. Its body sees only its parameters. |
| `def name(params) -> outs` .. `end` | A code procedure with its own scope. |
| `for A B in a b ; c d` .. `done` | Repeats the block once per row, replacing `{A}` and `{B}`. Quoted fields may hold spaces. |
| `extension NAME` | The operation is not in the pinned inventory. |
| `variant PROFILE` | The next operation replaces the ordinary one in that profile of the Rust backend. If its `only` condition fails, the ordinary one applies. |
| `op NAME(params)` | An operation. `T` is a type, `n` an integer, `&f` a function and `*xs` the rest. |

An operation has these lines, then its code:

| Line | Meaning |
|---|---|
| `let x = e` | A value for the rest of the description. |
| `need c, "message"` | Refuses the specialisation unless `c` holds. |
| `in p: T, ..` | Parameters. `p` is one cell, `p?` a cell or an immediate, `p+n` a buffer pointer that the code advances by at most `n` more cells, `p*` all cells, `p~` all cells as they are and `[p, q]` one name per cell. `each t ts => p: t` declares one parameter per element and `*ts` unnamed ones. |
| `out @Label cells: T ref, .. ; ap .. ; cost .. ; newvars` | A branch. The first falls through, unless `nofall` is given. |
| `branch each i xs => ..` | One branch per element. |
| `fact name args` | What the operation says about values. Only the facts walk reads it. |
| `code` | The template follows. `code if c` uses it only when `c` holds. |
| `native name args` | Names an algorithm of the backends. |

Without code, the outputs reuse the argument cells. The reference kinds are `same(i)`,
`part_of(i)`, `tmp(i)`, `local`, `const`, `add`, `gen`, `cells` and `none`. A price is a number of
steps followed by pairs such as `rc 2` or `hole 1`. Words that start with `@` name rules of the
`ap` and gas solvers.

| Statement | Meaning |
|---|---|
| `a, b = tmp` | Allocates cells. |
| `x := e` | Allocates a cell and asserts its value. |
| `x ?= e` | The same, unless `e` is already a cell. |
| `x == e` | An assertion. `qm31 x == e` is its QM31 form. |
| `let x = e` | Names a value, a sum of two variables or the cell `p[k]`, without code. |
| `put b x, y` / `get b x, y` | Writes to or reads from a buffer and advances it. |
| `ifnz x L`, `goto L`, `at L` | Control flow. |
| `fail`, `ap n` | An unsatisfiable assertion and an `ap` advance. |
| `hint Name(a=e) -> b=x` | A hint. |
| `when c` .. `else` .. `end`, `each x in xs` .. `end` | Compile-time choice and repetition. |
| `pad` .. `end` | Allocates a cell if the block left `ap` unchanged. |
| `do p(args)`, `a, b = do p(args)` | Expands a procedure. |
