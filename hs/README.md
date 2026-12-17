# hs — Haskell reference implementation

The reference compiler, optimiser and an independent second implementation of every reader and
encoder, so that the Rust side can be differentially tested against it.

| Package | Role |
|---------|------|
| `hc-core` | felts, resource reports; also the `hc-core:test-kit` sublibrary every test-suite uses |
| `hc-sierra` | Sierra program model and textual reader (independent of the Rust one) |
| `hc-casm` | instruction model and encoding (mirrors `spec/HairyCairoSpec/Casm`) |
| `hc-compile` | Sierra → CASM (skeleton: `return()` only) |
| `hc-cert` | certificate emission in the format `hc-check` reads |
| `hc-opt` | cost model: estimates from measured resources and a cost table |
| `hc-front` | Cairo front end (explicit placeholder) |
| `hc-cli` | `hc-hs`: `cert-casm`, `sierra-sections`, `version` |

Every package compiles with `-Wall -Werror` and more (see each `.cabal`'s `common warnings`) and
has a test-suite (`cabal test all`). Dependencies are GHC boot packages plus `aeson`, `QuickCheck`
and `SHA`, all available in the local cabal store, so builds run `--offline`.

GHC 9.6.6 on this machine: the Xcode linker (ld-1267) cannot read the Command Line Tools 27 SDK
stubs that GHC's `rts` package points at, so the Makefile sets
`DEVELOPER_DIR=/Library/Developer/CommandLineTools` for Haskell targets on macOS when that
directory exists.

Not installed here: `hlint`, `ormolu`. `make lint` runs them when present and says so when not.
