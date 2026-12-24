# Changes

This file lists what changed for people who use hairy-cairo. There has been no release yet.

## Unreleased

Everything here is experimental. It supports Cairo 2.22.0, and only macOS on Apple silicon is tested.

### Added

- `hc certify` compiles a Cairo file, a Scarb library or a contract class, runs every check of the build, and
  reports what is proved, what is assumed and what is not covered. It has a JSON report and exit codes for CI.
  See [the reference](docs/certify.md). It reads a contract class itself and stops if the official code in
  `hc-oracle` reads another program.
- `make install` checks the toolchains, builds only the tools that a user needs, and tries them once.
  `make doctor` runs only the check. See [Install](docs/guide/install.md).
- A guide for users, with a page for [each task](docs/README.md), an
  [explanation without Lean](docs/how-it-works.md) and a draft list of [assumptions](docs/assumptions.md).
- An [example workflow](docs/guide/examples/certify.yml) for GitHub Actions. We have not run it on GitHub.

### Changed

- The README is short. Its longer parts moved to [reference pages](docs/README.md#look-something-up) and to
  [Contributing](CONTRIBUTING.md).
- An error about a missing tool or core library names what is missing.

### Known limits

- For most programs, the proof starts at Sierra and does not cover the Cairo source.
- A contract gets only the claim `sierra-to-casm`. No check covers a whole Starknet call.
- The optimizer lowers steps of programs that run off-chain. It does not lower the gas of a contract.
- Cairo 2.19.6 still works with `--target-cairo 2.19.6`. It is not part of the release gate and will be removed.
  Until then, `make legacy-2.19.6` runs its checks.
