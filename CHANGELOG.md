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
- `make dist` builds an archive with all programs and the core library, for people who do not want to build. Nothing is
  published yet. See [Download](docs/guide/download.md).
- `hc-oracle` finds a core library in `lib/` next to the directory of the programs, before it looks in the cache.
- A guide for users, with a page for [each task](docs/README.md), an
  [explanation without Lean](docs/how-it-works.md) and a draft list of [assumptions](docs/assumptions.md).
- An [example workflow](docs/guide/examples/certify.yml) for GitHub Actions. We have not run it on GitHub.

- `hc certify` separates proofs from the Cairo source that hold only for an honest placement of memory, as the new
  claim `source-to-casm-honest`. It names the assumptions `honest_placement` and `gas_headroom`, the variables
  such as `HC_CHECK` that replaced a program, and the versions that a contract class states.
- `hc certify` checks that the compiled functions are the functions of the source with the same names, and lists them
  under each claim about the source. Before, a faulty front end could exchange or drop functions and still get such
  a claim. The check is `source-names`.
- `hc certify` proves whole calls of contracts. The claim `contract-class` says that every call that ends is a call of
  the Sierra program, with the same system calls, gas and result. If only some entry points can be proved, the claim is
  `contract-entry-points`, and the report names them and the reasons for the others. The report lists what the proof
  assumes about Starknet, such as `class_replies`. The checker has the new command `hc-check contract-class`.
- The report of `hc optimize --contract` names the entry points that it did not compare, in `not_compared`.
- `hc-hs` reads, moves and assigns the members of a tuple, as in `q.0`.
- `hc certify --frontend upstream` compiles with the official Cairo 2.22.0 front end, for programs that ours does not support,
  such as a program with `println!`. The claims then start at Sierra, and none is about the source. Our front end stays the
  default. If it refuses a program that the official one accepts, `hc certify` and `hc optimize` print the command to use.
  The JSON report has the new fields `frontend` and `suggestion`. See
  [the reference](docs/certify.md#the-official-front-end).
- `hc certify` accepts executables of Scarb, such as a new project from `scarb new`. The function that Scarb adds around an
  executable is not covered, and the report says so.
- If a plain Cairo file has a contract, the report of `hc certify` says that it does not cover the contract class.
- `hc certify -o` stops at once if the directory exists, and not after the checks.
- `hc optimize --frontend upstream` accepts a Scarb project, a file with modules, and a program with warnings.
- `hc optimize` and `hc verify` say what to give in place of a missing file, a contract class, a Sierra file without `--sierra`,
  a directory without a project, or a workspace with several packages.
- After a refusal, the report says what the official compiler thinks of the same program. It has clearer texts for a missing
  module file, an unused variable, a contract given as source, a project without a function and a missing dependency.

### Changed

- Most programs without a gas counter no longer get `source-to-casm` or `source-to-casm-exact`. **A script that uses
  `--require` with one of them has to ask for `source-to-casm-honest`**, which is a weaker claim.

- The strength `exact, if a run returns` is now `exact`, because the theorem also gives a run for each input. In the
  same way, `exact, stored file, if a run returns` is now `exact, stored file`.
- `hc certify` finds the files of a program itself, from its `mod` lines and from Scarb. Before, a faulty front end could
  leave out the first file of a Scarb project and get a claim about another file. A list from the front end that does not
  fit is an error now, and a project with a dependency gets no claim about the source.
- `hc certify` reads the files of all targets before it starts any program except Scarb, and compares them after the
  last one. Before, a front end that wrote to the files of another workspace member could get a claim about a text that
  it had removed again. A stray file is excused only below the directory in `HC_CORELIB`, no longer below every
  directory `corelib/src`.
- `hc-check source-sierra` and `hc-check source-casm` read each file once, so the digests in a receipt always belong to
  the text that was checked.
- Warnings of Scarb about a manifest no longer stop `hc certify` and `hc build`. They appear on standard error. The
  error for a Scarb project with `HC_CORELIB` says what to do.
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
- With a gas counter, a proof from the source allows a run to panic with `Out of gas` wherever the source can run
  out of gas, also if there was enough.
- The claims about calls of a contract do not say that a call ends or succeeds. They do not cover L1 handlers, and the
  model of a call is ours. Many entry points of larger contracts are refused, for example because of a loop that uses
  storage. A contract from `hc optimize --contract` can have fewer covered entry points than the original.
- The promise "never dearer" of `hc optimize --contract` stops where the old program runs out of gas. It is about
  the meaning of the Sierra, and no theorem connects it with the CASM yet.
