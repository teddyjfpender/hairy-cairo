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

- `hc certify` proves more programs from the Cairo source to CASM: those that have no gas counter although they are compiled with
  gas, which is the default. A program without loops usually has none. The proof covers every run that a verifier accepts, wherever it puts its memory.
- The strengths `exact, no run shown`, `exact-words, no run shown` and `panic-results, no run shown` say that every accepted run follows the source,
  but not that a run exists. Before, most of these programs had no claim from the source to CASM.
- The claim `source-to-casm-honest` is a weaker form of `source-to-casm`, for runs with an honest placement of memory only.
- `hc certify` names the assumption `gas_headroom`, the variables such as `HC_CHECK` that replaced a program, and the
  versions that a contract class states.
- `hc certify` checks that the compiled functions are the functions of the source with the same names, and lists them
  under each claim about the source. Before, a faulty front end could exchange or drop functions and still get such
  a claim. The check is `source-names`.
- For a program with a gas counter, `hc certify` prints how much gas is enough. A run that starts with
  `gas_per_site` for each turn of a loop and each recursive call gives the result of the source. Before, the proof allowed such a run to
  panic with `Out of gas`, whatever it started with.
- `hc certify` can prove programs that divide felts with `felt252_div`.
- `hc certify` follows `u256` and `u512` from the source: arithmetic, comparisons, conversions, wide products, long division,
  square roots, and the functions of `core::math` for inverses and products modulo a number. It still refuses `&`, `|` and `^` on integers.
- The report of `hc optimize --contract` names the entry points that it did not compare, in `not_compared`.
- `hc-hs` reads, moves and assigns the members of a tuple, as in `q.0`.

### Changed

- The strength `exact, if a run returns` is now `exact`, because the theorem also gives a run for each input. In the
  same way, `exact, stored file, if a run returns` is now `exact, stored file`.
- `hc certify` finds the files of a program itself, from its `mod` lines and from Scarb. Before, a faulty front end could
  leave out the first file of a Scarb project and get a claim about another file. A list from the front end that does not
  fit is an error now, and a project with a dependency gets no claim about the source.
- `hc certify` accepts a core library in any directory that `HC_CORELIB` names, and can prove a file named `lib.cairo`
  from its source. The report names the functions that are only parts of others.
- `hc certify` refuses a program that reads a file outside its directory through a symbolic link.
- The README is short. Its longer parts moved to [reference pages](docs/README.md#look-something-up) and to
  [Contributing](CONTRIBUTING.md).
- An error about a missing tool or core library names what is missing.

### Removed

- Support for Cairo 2.19.6. Every tool accepts only 2.22.0.
- The separate optimizer programs and the option `--through`. Use `hc optimize` with `--rules`.

### Known limits

- For most programs, the proof starts at Sierra and does not cover the Cairo source.
- With a gas counter, a proof from the source says when a run has enough gas, but the bound is not tight: a run that
  starts with less may still panic with `Out of gas` although it had enough.
- A contract gets only the claim `sierra-to-casm`. No check covers a whole Starknet call.
- The promise "never dearer" of `hc optimize --contract` stops where the old program runs out of gas. It is about
  the meaning of the Sierra, and no theorem connects it with the CASM yet.
