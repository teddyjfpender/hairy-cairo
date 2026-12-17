# hairy-cairo

A certifying compiler for Cairo: Cairo → Core → Lowered IR → Sierra → CASM.

Each compilation stage emits a certificate. A small checker written in Lean validates
the certificate against a Lean specification of the source and target languages. The
trusted base is therefore meant to be the Lean spec and the checker, not either compiler.

**Status: the trust-base claim is a target, not yet a fact.** Each certified libfunc
implementation is proved in Lean, but the checker's glue (layout, references, calls, ap
changes, hints) is executable code with no proof that acceptance implies refinement:
REQ-SND-1 (`check_sound`) is open. Until it is proved, the glue is trusted; the M1 adversarial
review found five forgeries it accepted (fixed, and kept as regression tests; see
[docs/milestones/M1-status.md](docs/milestones/M1-status.md)). `tools/lint_structure.py` keeps
this paragraph here until `check_sound` exists.

There are two implementations, cross-checked by differential testing and byte-identical
output:

| Tree   | Language | Role |
| ------ | -------- | ---- |
| `hs/`  | Haskell  | Reference compiler, cost-driven optimiser, independent certificate producer |
| `rs/`  | Rust     | Production compiler (Scarb / language-server compatible) and the wrapper around the upstream oracle |
| `spec/`, `checker/` | Lean 4 | Semantics of CASM, Sierra and the IRs; the certificate checker `hc-check` |

The pinned upstream oracle is `cairo-lang` 2.19.6, used as a cargo dependency and never
vendored.

## Where to read next

- [SPEC.md](SPEC.md): engineering specification, goals, non-goals, chapter map, glossary.
- [REQUIREMENTS.md](REQUIREMENTS.md): numbered requirements with verification methods and milestones.
- [docs/spec/](docs/spec/): the specification chapters (00 to 14).
- [docs/adr/](docs/adr/): architecture decision records.

## Layout

```
hairy-cairo/
  README.md  SPEC.md  REQUIREMENTS.md  Makefile
  docs/spec/      numbered specification chapters
  docs/adr/       architecture decision records
  spec/           Lean package HairyCairoSpec (semantics; depends on nothing in the repo)
  checker/        Lean package; depends only on spec/; builds the hc-check executable
  libfuncs/<id>/  per-libfunc data: signature, upstream source, cost, lower bound, proof module
  hs/             cabal project (hc-core, hc-sierra, hc-casm, hc-compile, hc-cert, hc-opt, hc-front, hc-cli)
  rs/             cargo workspace (hc-core, hc-sierra, hc-casm, hc-oracle, hc-conform, hc-bench, hc-cli)
  conformance/    corpus (sources + pinned oracle outputs) and forgeries (must be rejected)
  bench/          benchmark programs, versioned cost tables, scoreboard results
  tools/          lint and structure checks (python3 -I, stdlib only)
```

The dependency rules between these trees are in
[docs/spec/11-layout-and-dependency-rules.md](docs/spec/11-layout-and-dependency-rules.md)
and are enforced by `tools/`.

## Build and check

```
make setup   # once, needs the network: corelib archive (sha256-checked), missing crates
make check   # the gate: structure lint, fmt/clippy, Lean build + axiom audit, Haskell and Rust
             # builds and tests, conformance (oracle byte equality, Rust/Haskell differential,
             # certificates accepted, forgeries rejected)
make bench   # oracle scoreboard in bench/results/ (cost estimates are UNCALIBRATED)
```

Toolchains: GHC 9.6.6 with cabal, Rust 1.96.0 (`rs/rust-toolchain.toml`), Lean
`leanprover/lean4:v4.37.1` via elan, Python 3 (stdlib). On macOS the Makefile links Haskell
with the Command Line Tools (see `hs/README.md`).

## Status

Milestone M1 (trusted base and first byte-identical compiler), not yet exited. The Haskell
compiler reproduces upstream's Sierra→CASM output on the corpus programs inside its subset and
writes `hc-cert/sierra-casm/v1` certificates that `hc-check` validates against proved libfunc
implementations; the Rust production compiler does not compile yet. What is measured, what is
proved and what blocks M1 exit: [docs/milestones/M1-status.md](docs/milestones/M1-status.md).
Roadmap: [docs/spec/13-roadmap.md](docs/spec/13-roadmap.md).
