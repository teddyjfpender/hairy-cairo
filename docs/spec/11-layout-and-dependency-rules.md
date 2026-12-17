# 11 Layout and dependency rules

## 11.1 Canonical tree

The tree below is normative. `tools/check_layout.py` fails if a top-level entry exists
that is not listed, or a listed required entry is missing.

```
hairy-cairo/
  README.md  SPEC.md  REQUIREMENTS.md  Makefile
  docs/
    spec/       00-overview … 14-risks (numbered, kebab-case, one chapter per file)
    adr/        NNNN-kebab-title.md, README.md index, 0000-template.md
  spec/         Lean package HairyCairoSpec
    lakefile.lean  lean-toolchain  HairyCairoSpec.lean
    HairyCairoSpec/{Felt.lean, Casm/, Sierra/, Core/, Cost/, Refine/}
  checker/      Lean package HairyCairoChecker; exe hc-check
    lakefile.lean  lean-toolchain  HairyCairoChecker.lean  Main.lean
    HairyCairoChecker/
  libfuncs/
    <libfunc_id>/   libfunc.toml  cost.json  lower_bound.json
  hs/           cabal.project; packages:
    hc-core/ hc-sierra/ hc-casm/ hc-compile/ hc-cert/ hc-opt/ hc-front/ hc-cli/
  rs/           Cargo.toml (workspace), Cargo.lock; crates:
    hc-core/ hc-sierra/ hc-casm/ hc-oracle/ hc-conform/ hc-bench/ hc-cli/
  conformance/  README.md  corpus/  forgeries/
  bench/        README.md  programs/  cost-tables/  results/
  tools/        check_layout.py  check_deps.py  check_lean_axioms.py  …
```

## 11.2 `libfuncs/<libfunc_id>/`

One directory per generic libfunc id, named exactly as upstream (`u128_overflowing_add`).
`libfuncs/` is data only: no code, no build step.

`libfunc.toml`:

```toml
id = "u128_overflowing_add"
family = "Uint128"                       # top-level CoreLibfunc variant
signature = "fn(RangeCheck, u128, u128) -> (RangeCheck, u128) | (RangeCheck, u128)"
upstream_sierra = "cairo-lang-sierra-2.19.6/src/extensions/modules/int/unsigned128.rs"
upstream_casm   = "cairo-lang-sierra-to-casm-2.19.6/src/invocations/int/unsigned128.rs"
allowed = ["all", "audited"]             # membership in starknet allowed lists
status = "todo"                          # todo | specified | implemented | proved
proof_module = ""                        # e.g. "HairyCairoSpec.Refine.Libfuncs.Uint128.OverflowingAdd"
variants = ["upstream"]
```

`cost.json`: measured per-branch cost of each variant (steps, holes, range checks,
builtins, est_stwo_cells with cost-table version), produced by `hc-bench libfunc`.
`lower_bound.json`: §6.6.

`status` transitions only forward, and `proved` requires a non-empty `proof_module`
that exists in `spec/` and passes the axiom check.

## 11.3 Dependency rules (enforced by `tools/check_deps.py`)

| Rule | Statement | How it is checked |
|------|-----------|-------------------|
| DEP-1 | `spec/` depends on nothing in the repository. | `spec/lakefile.lean` has no `require` of a path inside the repo; no Lean `import` outside `HairyCairoSpec.*`, `Std.*`, `Init.*`, `Lean.*`. |
| DEP-2 | `checker/` depends only on `spec/`. | Its lakefile requires only `../spec`; imports are `HairyCairoChecker.*`, `HairyCairoSpec.*`, core. |
| DEP-3 | `hs/` and `rs/` never depend on `checker/` internals. | No path reference to `checker/` in `*.cabal`, `cabal.project`, `Cargo.toml`, or source. They may invoke the built `hc-check` binary in tests. |
| DEP-4 | `libfuncs/` is data. | Only `libfunc.toml`, `cost.json`, `lower_bound.json` (and, after ADR, `variants/`). |
| DEP-5 | No trust escapes in Lean. | No `sorry`, `admit`, `axiom`, `native_decide` in `spec/` or `checker/` except entries in `tools/lean-allowlist.txt` (empty at M0). Also `#print axioms` on key theorems (05 §5.4). |
| DEP-6 | Only `rs/hc-oracle` links upstream `cairo-lang-*` crates, pinned `=2.19.6`. | Parse `rs/*/Cargo.toml`. `hc-conform` and `hc-bench` may depend on `hc-oracle`. |
| DEP-7 | No upstream source copied into the repo. | Heuristic: no file contains the upstream Apache header text or a `// Copyright StarkWare` line; reviewed manually on new files. |
| DEP-8 | No git submodules. | `.gitmodules` must not exist. |
| DEP-9 | Haskell package graph is a DAG in the order `hc-core ← hc-sierra, hc-casm ← hc-compile ← hc-cert, hc-opt ← hc-cli`; `hc-front` depends on `hc-core` only until M5. | Parse `build-depends`. |
| DEP-10 | Rust crate graph: `hc-core ← hc-sierra, hc-casm ← hc-cli`; `hc-oracle` depends on no `hc-*` crate except `hc-core`; production crates never depend on `hc-oracle`. | `cargo metadata`. |

## 11.4 Naming

- Directories and files: kebab-case, except Lean modules (UpperCamelCase, matching
  module names) and Haskell modules (UpperCamelCase).
- Haskell modules: `HairyCairo.<Package>.<Area>`, for example `HairyCairo.Casm.Encode`.
- Rust crates: `hc-<area>`; modules snake_case.
- Libfunc directories: exactly the upstream generic id.
- No `utils`, `misc`, `helpers` or `common` modules; name the concept.
