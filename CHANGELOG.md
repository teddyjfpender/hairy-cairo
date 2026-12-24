# Changes

This file lists what changed for people who use hairy-cairo. There has been no release yet.

## Unreleased

Everything here is experimental. It supports Cairo 2.22.0, and only macOS on Apple silicon is tested.

### Added

- `hc certify` compiles a Cairo file, a Scarb library or a contract class, runs every check of the build, and
  reports what is proved, what is assumed and what is not covered. It has a JSON report and exit codes for CI.
  See [the reference](docs/certify.md). It reads a contract class itself and stops if the official code in
  `hc-oracle` reads another program.
- `hc certify` can prove some programs from the Cairo source to CASM, with the exact words of a panic. The checker reads
  the source. It does not have to know the file.
- `hc optimize --contract` rewrites the Sierra of a contract so that it never costs more gas, up to the point
  where the old program runs out of gas. `hc verify` checks the result again. See
  [Optimize for gas](docs/guide/optimize.md#contracts-and-never-dearer).
- `make install` checks the toolchains, builds only the tools that a user needs, and tries them once.
  `make doctor` runs only the check. See [Install](docs/guide/install.md).
- A guide for users, with a page for [each task](docs/README.md), an
  [explanation without Lean](docs/how-it-works.md) and a draft list of [assumptions](docs/assumptions.md).
- An [example workflow](docs/guide/examples/certify.yml) for GitHub Actions. We have not run it on GitHub.

- `hc certify` separates proofs from the Cairo source that hold only for an honest placement of memory, as the new
  claim `source-to-casm-honest`. It names the assumptions `honest_placement` and `gas_headroom`, the variables
  such as `HC_CHECK` that replaced a program, and the versions that a contract class states.
- The report of `hc optimize --contract` names the entry points that it did not compare, in `not_compared`.
- `hc-hs` reads, moves and assigns the members of a tuple, as in `q.0`.

### Changed

- Most programs without a gas counter no longer get `source-to-casm` or `source-to-casm-exact`. **A script that uses
  `--require` with one of them has to ask for `source-to-casm-honest`**, which is a weaker claim.

- The README is short. Its longer parts moved to [reference pages](docs/README.md#look-something-up) and to
  [Contributing](CONTRIBUTING.md).
- An error about a missing tool or core library names what is missing.

### Removed

- Support for Cairo 2.19.6. Every tool accepts only 2.22.0.
- The separate optimizer programs and the option `--through`. Use `hc optimize` with `--rules`.

### Known limits

- For most programs, the proof starts at Sierra and does not cover the Cairo source.
- With a gas counter, a proof from the source allows a run to panic with `Out of gas` wherever the source can run
  out of gas, also if there was enough.
- A contract gets only the claim `sierra-to-casm`. No check covers a whole Starknet call.
- The promise "never dearer" of `hc optimize --contract` stops where the old program runs out of gas. It is about
  the meaning of the Sierra, and no theorem connects it with the CASM yet.
