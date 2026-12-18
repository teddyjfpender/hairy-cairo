# hairy-cairo

A certifying compiler for Cairo, under development. The Haskell and Rust back ends
compile a subset of Sierra to CASM. Upstream Cairo 2.19.6 supplies the front end.

The [Round 5 and breadth checkpoint](docs/milestones/BREADTH-status.md) records results
for 76 programs, including 62 where both back ends match the upstream CASM and 18 with
complete registry certificates. It also lists the unfinished front-end and optimiser work.

**The Lean theorem `check_sound` (REQ-SND-1) applies only to `complete` certificates
and has explicit hypotheses.** If `hc-check` accepts a `complete`
`sierra-casm` certificate, every run of each function (calls, recursion and loops included) that
returns in its own frame is matched by a Sierra execution of the function under `meaning p md`
(`checker/HairyCairoChecker/SierraCasm/Kernel.lean`). The checker trusts upstream gas
metadata. The proof assumes total memory, `ap < 2^64` and the range-check builtin's
contract (`RcHyp`) at each certified statement. Its conclusion retains an "ill-typed
invocation" alternative. For partial certificates the glue for uncertified statements
remains trusted. The [M1 review history](docs/milestones/M1-status.md) describes
earlier findings and regression tests.

Differential tests compare the two implementations against each other and the upstream oracle.

| Tree   | Language | Role |
| ------ | -------- | ---- |
| `hs/`  | Haskell  | Reference compiler, cost-driven optimiser, independent certificate producer |
| `rs/`  | Rust     | Sierra-to-CASM compiler and wrapper around the upstream oracle |
| `spec/`, `checker/` | Lean 4 | Semantics of CASM, Sierra and the IRs; the certificate checker `hc-check` |

The pinned upstream oracle is `cairo-lang` 2.19.6, used as a cargo dependency and never
vendored.

## Where to read next

- [SPEC.md](SPEC.md): engineering specification, goals, non-goals, chapter map, glossary.
- [REQUIREMENTS.md](REQUIREMENTS.md): numbered requirements with verification methods and milestones.
- [docs/spec/](docs/spec/): the specification chapters (00 to 15).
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

Milestone M1 remains open. See the [checkpoint](docs/milestones/BREADTH-status.md)
for current coverage, the [benchmark board](bench/board/BOARD.md) for off-chain
measurements and the [roadmap](docs/spec/13-roadmap.md) for later stages.
