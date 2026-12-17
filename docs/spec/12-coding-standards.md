# 12 Coding standards

Taste is a requirement here, not a preference. These rules are short so they are
followed.

## 12.1 All languages

- One concept per module. A module's first lines say what it is for and cite the upstream
  file it mirrors, if any.
- Names describe the domain (`GasWallet`, `ApTracking`), never the mechanism (`Helper`,
  `Manager`, `Util`).
- No dead code, no commented-out code, no TODO without an issue or a milestone tag
  (`TODO(M3): …`).
- Errors carry the invariant or obligation id they violate (`INV-…`, `OBL-…`).
- Every number in prose, comments, or docs is either produced by a recorded command or
  marked UNMEASURED.

## 12.2 Lean (`spec/`, `checker/`)

- Lean core and `Std` only (ADR 0005).
- Policy of [05-lean-spec §5.4](05-lean-spec.md): no `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, or `implemented_by`/`extern` under theorems.
- Definitions computable where the checker executes them; `theorem`s for properties,
  `def`s with `decide`-able `Prop`s for checks the checker runs.
- Relational specs (`Prop`) are the source of truth; executable functions come with a
  soundness theorem relating them to the relation.
- Proofs are structured: named intermediate lemmas over long tactic blocks; no proof
  longer than about 60 lines without a reason in a comment.
- `set_option maxHeartbeats` changes need a comment with the measured need.
- Warnings are errors in CI (`lake build` with `-DwarningAsError=true`).

## 12.3 Haskell (`hs/`)

- GHC 9.6.6, `default-language: GHC2021`.
- `ghc-options: -Wall -Werror -Wcompat -Widentities -Wincomplete-record-updates
  -Wincomplete-uni-patterns -Wmissing-deriving-strategies -Wredundant-constraints
  -Wunused-packages`. `-Wall -Werror` is mandatory.
- `StrictData` in IR packages. `Text` not `String`; `ByteString` for bytes; `Natural` /
  `Integer` with explicit bounds for felts, never `Int` for field values.
- No partial functions (`head`, `tail`, `fromJust`, `!!`, `read`, `error` outside
  `impossible` with an invariant id). Total pattern matches.
- Newtypes for every id (`StatementIdx`, `VarId`, `LibfuncId`).
- Property tests (QuickCheck or Hedgehog) for every encoder/decoder pair and every
  invariant validator.
- `hlint` and `ormolu` are used when installed; `make lint` skips them with a notice
  when they are missing (they are not installed at M0).

## 12.4 Rust (`rs/`)

- Toolchain 1.96 (from `cargo --version`); edition 2024.
- `#![forbid(unsafe_code)]` in every crate.
- `cargo clippy --all-targets -- -D warnings`; `cargo fmt --check` with a committed
  `rustfmt.toml`.
- No `unwrap`/`expect`/`panic!` in library code except in an `impossible` helper that
  names the invariant id; tests may unwrap.
- Error types via `thiserror`-style enums with the invariant id; no stringly-typed
  errors across crate boundaries.
- Upstream types never leak past `hc-oracle`'s public API: it converts to `hc-core`
  types at the boundary.
- `Cargo.lock` committed; upstream crates pinned with `=`.

## 12.5 Python (`tools/`)

- Standard library only; run as `python3 -I tools/<script>.py` (isolated mode, so
  nothing from the working directory is imported).
- Each tool exits non-zero with a one-line reason per violation, in
  `path:line: RULE-ID message` form.

## 12.6 Commits

- One logical change per commit; message says what and why.
- Each commit message ends with the attribution trailer required by the repository's
  contribution policy.
- Never commit generated outputs except pinned corpus artefacts (with manifest) and
  scoreboard results.
