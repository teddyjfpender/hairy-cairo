# Changes

This file lists what changed for people who use hairy-cairo.

## v0.1.0

The first release, as source code only.

Everything here is experimental. It supports Cairo 2.22.0, and only macOS on Apple silicon is tested.

### Added

- `hc bound --compare` also lists the entry points that only the old class has.
- `hc op` says that a Lean proof does not cover an output marked `owed(..)`.
- `hc certify` compiles a Cairo file, a Scarb library or a contract class, runs every check of the build, and
  reports what is proved, what is assumed and what is not covered. It has a JSON report and exit codes for CI.
  See [the reference](docs/certify.md). It reads a contract class itself and stops if the official code in
  `hc-oracle` reads another program.
- `hc certify` can prove some programs from the Cairo source to CASM, with the exact words of a panic. The checker reads
  the source. It does not have to know the file.
- `hc optimize --contract` rewrites the Sierra of a contract so that it never costs more gas, up to the point
  where the old program runs out of gas. `hc verify` checks the result again. See
  [Optimize for gas](docs/guide/optimize.md#contracts-and-never-dearer).
- `hc gas` gives the gas of Starknet Foundry tests to source lines, and `hc gas diff` names the edits behind a
  change. See [Find where gas goes](docs/gas.md). These are measurements and not proofs.
- `hc advise` proposes patches that save gas in those tests. See [Make a contract cheaper](docs/advise.md).
- `hc bound` gives an upper limit of the gas of an entry point for all inputs. See
  [Limit the gas of an entry point](docs/bound.md), which says what is proved.
- `hc same` tells for each entry point of two contract classes whether the behaviour is the same. See
  [the guide](docs/same.md). For an entry point without a proof, the report says how many inputs came to the change, and
  warns if none did. The search also chooses the account, the block, the signature and all other fields of the
  transaction, and tries constants that only one version has.
- `hc verify --class` compares the class that you will declare with the verified program and with the original class.
  `hc optimize --contract` and `hc verify --contract` take a contract class directly, without `hc-oracle class-inputs`.
- `hc certify --casm` compares a compiled class from Scarb or the network with the code that was certified.
- The reports of `hc certify` and `hc same` have the class hash and the digest of each class, and the digests of the
  programs that made the report. `hc version` prints the commit.
- `hc diff` lists what changed between two versions of a contract: the entry points that reach other code, the ABI with
  the effect on callers, and the size. It is a comparison and not a proof. See [the guide](docs/diff.md).
- `hc op` tests a new Sierra operation, and `hc rule` a rewrite rule. See the
  [operation workbench](docs/operation-workbench.md) and the [optimization lab](docs/optimization-lab.md).
  `hc optimize --contract` has two new rules for operations on constants and repeated operations, and takes your own
  rules with `--pattern`.
  `hc op` looks for inputs without any run, says in the report what a proof does not cover, and with `--on`
  estimates [what an operation would save](docs/operation-workbench.md#is-it-worth-it) on recorded calls. `hc rule` tests a
  rule that no program has a use of on uses made from its text, says why it does not rewrite a use, and with
  `--lean` writes and proves [the equation behind a rule](docs/optimization-lab.md#prove-a-rule).
- All commands with a report have the same exit codes, options, JSON fields and words. See
  [Conventions](docs/reference/conventions.md). [Which command do I need?](docs/guide/README.md) and a shorter `hc --help`
  lead to the right one.
- `make install` checks the toolchains, builds only the tools that a user needs, and tries them once.
  `make doctor` runs only the check. See [Install](docs/guide/install.md).
- A guide for users, with a page for [each task](docs/README.md), an
  [explanation without Lean](docs/how-it-works.md) and a draft list of [assumptions](docs/assumptions.md).
- An [example workflow](docs/guide/examples/certify.yml) for GitHub Actions. We have not run it on GitHub.

- `hc certify` separates proofs from the Cairo source that hold only for an honest placement of memory, as the new
  claim `source-to-casm-honest`. It names the assumptions `honest_placement` and `gas_headroom`, the variables
  such as `HC_CHECK` that replaced a program, and the versions that a contract class states.
- `hc certify` checks that the compiled functions are the functions of the source with the same names, and lists them
  under each claim about the source. Before, a faulty front end could exchange or drop functions and still get such
  a claim. The check is `source-names`.
- The report of `hc optimize --contract` names the entry points that it did not compare, in `not_compared`.
- `hc-hs` reads, moves and assigns the members of a tuple, as in `q.0`.
- Errors have a [code and a next step](docs/errors.md), and with `--json` they are JSON on the standard output. The reports
  have the field `next`, too.
- A page for [scripts and coding agents](docs/guide/agents.md).
- `hc advise` has one patch for all suggestions that go together, `together.patch`. The file of a patch that breaks stored
  data says so in its name.
- `hc advise` names the entries of a map that several functions of one call read.
- `hc same --expect FILE` reads which entry points a pull request changes on purpose. The exit code tells about the
  others. `hc gas diff --max-increase` can be given again for one entry point, as in `Token.transfer=20000`.
- `hc same` and `hc gas` write their JSON report and a short Markdown table to files with `--report` and `--markdown`. See
  [Check what a pull request changes](docs/guide/ci.md#check-what-a-pull-request-changes).
- `hc gas --run --release` measures the release build, and the report names the Scarb profile.
- `hc same` proves callers of a recursive function that take its result apart and build it again, where compiler
  versions differ. See the [measurement](docs/spec/29-same-behaviour.md#296-measurements) with Cairo 2.18 and 2.22.
- `hc bound` has a second name for each parameter that stays the same when lines move, and `conditional` in the JSON.
- [What stands behind each claim](docs/spec/30-claims-of-commands.md) of `hc gas`, `advise`, `bound`, `op`, `rule`,
  `same`, `diff`, `optimize` and `verify`. A test fails if one of them prints a claim or writes a JSON field that the page does not explain.
- `hc bound` says how strong each limit is: `limit_basis` in the JSON, and the first line of each entry point.
- `hc bound CLASS --compare OLD` gives one line for each entry point with the limits of two classes, for example before and
  after `hc optimize`.
- `hc bound` warns if the saved Foundry run of the package has the prices of another Starknet version, and says what the
  last run of a loop adds.
- `hc advise` reads a value once before an `if` or a `match` if every way needs it, lists the places where it cannot, and
  lists storage variables of the type `u256` with the gas of the second slot.
- `hc advise` knows all functions of the core library that cannot reach storage.
- `hc-oracle class-repack` accepts classes of older compilers, from Sierra 1.5 on, and keeps their version. `hc optimize`
  refuses an older class at once.
- The JSON of `hc advise --measure` has the measured L2 gas alone, as `l2_gas_saving`, and the tests that passed without
  gas to compare, as `passed_without_gas`.

### Changed

- `hc-check` starts about four times faster and is a sixth of its size, because the Lean compiler is no longer in it.
  `hc certify` starts it eight times or more, so it takes about half of the time on a small program.
- `hc certify` and `hc same` show a name for an entry point only if its hash is the selector. Before, a class file could show
  any name. A name that does not fit is now a warning.
- The counts of `hc same` include the entry points of a class that only one version has.
- `hc certify` and the other commands for classes accept a class from the network, whose ABI is text.
- `hc gas` and `hc advise` stop with exit code 2 if the source changed after the tests ran. Before, they gave the gas of
  the old program to the lines of the new one, with a warning. An `--entry` that no call has is an error, too.
- `hc gas`, `hc gas diff` and `hc advise` name the tests that fail, and end with exit code 1. Before, a change that broke
  tests could pass `--max-increase`. A saved run that was stopped is `unknown`.
- The mean and the lines of an entry point in `hc gas` leave out calls that end with a panic, and say so.
- `hc gas --run --test TEXT` runs only these tests in Foundry.
- `hc advise` no longer suggests the value that was written in place of a read if the type has its own form in storage, and
  no longer reads once around a write if a function reads storage by a system call. Both patches could change results.
- A test call of an entry point that does not exist costs 0 gas in `hc gas`, and no longer makes the report `unknown`.
- `hc gas diff` names the declaration that was edited. Before, it could name another one with the same name.
- Most programs without a gas counter no longer get `source-to-casm` or `source-to-casm-exact`. **A script that uses
  `--require` with one of them has to ask for `source-to-casm-honest`**, which is a weaker claim.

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
- `hc same`, `hc bound` and `hc certify` refuse a class file if its source changed after the build. Before, they gave an
  answer about the old code without a warning. `--allow-stale` accepts it.
- `hc bound` no longer says `for all inputs` about a limit that depends on a value of `--set`. A limit with loops, events
  or calls of other contracts is called `estimated`, and the limits say `if the call returns`.
- `hc advise --measure` no longer adds estimated storage gas to the line `measured`, and gives `tests fail` if a fuzz test
  does not pass any more. The report says which amounts are means.
- `hc op` calls the cost of a branch `estimated`, names what it did not compare, and says `unknown` if it did not search
  for dishonest runs. It no longer accepts an unfinished proof by hand if the file prints the axioms of a finished
  lemma before. `hc rule` says that `never more gas` is about Sierra and ends where the old code runs out of gas.
- `hc same` proves that every entry point that it supports is the same as itself, and as one with equal code in another
  class. Before, a function with several ways to return could stay undecided.
- `hc gas --run` and `hc advise --run` show the error of the compiler if the project does not build. Before, they
  replaced the last gas report and said that it names no test.
- `hc verify` says why a bundle does not belong to the source: the front end, the mode, or another program. If a front
  end refuses or does not support the source, it gives an error (exit code 2 or 3) and no longer says `refused`.
- `hc optimize` and `hc verify` say `unknown` if the CASM of an off-chain program is not proved to follow its Sierra, and
  that no theorem covers a whole change of CASM. The estimated gas of a contract says that it predicts no call.

### Fixed

Faults of versions of `main` before this release:

- `--report` and `--markdown` could replace a source file of your program, for example a module that the input
  names. They now refuse every existing Cairo file, manifest and input.
- `hc same` could prove two functions the same that differ, if one uses `bounded_int::trim_max` on a type
  whose greatest value is the field prime minus one.
- `hc advise` could suggest leaving out the second of two equal calls that emit an event or send a message
  to L1.
- `hc advise` could change a result if a name means something else at the second place: a division whose operand
  is declared again, a name of the contract state that is declared again, a closure with the name of a function, and two
  suggestions with `let (quotient, remainder)` in `together.patch`. A struct with a member that is read through a
  variable is no longer suggested for packing.
- `hc gas`, `hc gas diff` and `hc advise` accepted old traces after an edit in a path dependency that has only
  constants or types. They now follow the path dependencies of the manifests. The check of old class files reads each
  form of a path in a manifest.
- `hc rule` called a rule tested if each run left before the operation that the rule replaces. Such runs no longer
  count, and the report says how many there are (`inputs_left_early`). If no run came there, the exit code is 3.
- `hc same` and `hc diff` ignored a wrong name in `--entry` next to a right one. `hc same` answered `same` for two
  classes without entry points, and now says `not decided`.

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
