# Libfuncs

One directory per generic libfunc of upstream cairo-lang 2.19.6 (the ids are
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
