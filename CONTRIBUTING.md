# Contributing

This page is for people who change hairy-cairo. To use it, [install](docs/guide/install.md) it.

You can help without writing proofs. A small program that is refused, or a message that is hard to understand, is
a useful [issue](https://github.com/teddyjfpender/hairy-cairo/issues). If the checker accepts something wrong, say
so in the title.

## Build and check a change

```
make doctor  # check the toolchains, change nothing
make setup   # download missing dependencies, verify corelib and prepare offline builds
make check   # the gate: structure lint, fmt/clippy, Lean build + axiom audit, Haskell and Rust
             # builds and tests, conformance (oracle byte equality, Rust/Haskell differential,
             # certificates accepted, forgeries rejected)
make bench   # oracle scoreboard in bench/results/ (cost estimates are UNCALIBRATED)
```

[Install](docs/guide/install.md#what-you-need) lists the versions of the toolchains. `make setup` needs network
access once. `make check` works offline. It takes long and uses several cores. To limit it, run

```sh
make -j2 check HC_CHECK_JOBS=2
```

While you work, use the quick test:

```sh
make quick
```

It looks at the files that you changed since you left `main`, builds what they need and runs the tests that fit, the
short ones first. Then it says what it did not run. `make quick PLAN=1` only lists the steps, and `BASE=COMMIT` compares
with another commit. A green quick test is **no** reason to skip `make check`.

You can also run one part yourself:

| You changed | Run |
| --- | --- |
| Lean files in `spec/` or `checker/` | `make lean`, then `make audit-axioms test-lean` |
| Rust files in `rs/` | `make rs lint-rs test-rs` |
| Haskell files in `hs/` | `make hs test-hs` |
| Documents | `python3 -I tools/test_docs.py`, then `make test-docs` |
| A text or a JSON field of `hc gas`, `advise`, `bound`, `op`, `rule`, `same`, `diff`, `optimize` or `verify` | `python3 -I tools/test_claims.py`. A new claim needs a row in [the table](docs/spec/30-claims-of-commands.md) |
| The layout, a Makefile rule or a tool | `make lint-structure` |

For Lean, [Work on the proofs](docs/reference/proofs.md) shows how to build one module, add an operation and find the lemmas, and
[the map of the Lean code](docs/reference/lean-map.md) says what each folder is for.

The slow test scripts have groups. `--list` shows them, and `--only` runs some of them on the tools that you built:

| You changed | Run |
| --- | --- |
| How `hc certify` reads input, checks a claim or reports it | `tools/test_certify.py --only input`, `source`, `backend`, `class` or `report` |
| `hc optimize`, or the checker for cheaper Sierra | `tools/check_improvement.py --only divisions`, for example |
| `hc bound` | `tools/test_bound.py --only command,forged` |
| `hc same` | `tools/check_same_command.py --only report` |
| `hc diff` | `tools/check_diff_command.py --only abi`, for example |
| A page with commands | `tools/test_docs.py --run ... --only docs/certify.md`. For a page of the path for a contract, add `docs/guide/README.md`, which runs the whole path. |

Start them with `python3 -I`, and take the other arguments from the rule `conform` of the `Makefile`. `HC_CHECK_JOBS=4`
runs four programs at the same time. The last line of such a run starts with `PARTIAL`. It is no result of
the script, and the gate always runs all groups.

Run the whole `make check` before you propose the change, and say in the proposal on which commit it passed.

To find out what to improve, let agents use the tools as different users. [Persona loops](docs/reference/persona-loops.md)
explains how, with the scripts.

## Rules

- **Lean:** no `sorry`, no new axiom and no `native_decide`. The gate refuses them.
- **Trust:** a new assumption has a name, is explained in [Assumptions](docs/assumptions.md), and is off by default.
- **Tests:** do not weaken a check, raise a time limit or add an exception to make a change pass.
- **Claims:** a document says no more than its theorem. State a limit next to its claim. Take numbers from a
  record that a command makes, and name the command.
- **Source:** do not copy code from the official compiler into this repository. It is a dependency.
- **Decisions:** a change of the design needs a short [decision record](docs/adr/README.md).

[Coding standards](docs/spec/12-coding-standards.md) has the rules for each language, and
[Layout and dependency rules](docs/spec/11-layout-and-dependency-rules.md) says which part may use which.

## Change a document

Write short sentences in plain English. Say what a word means where you use it first. Start with what the
reader can do.

`tools/test_docs.py` checks the documents, and its first lines describe the marks that it reads:

- Every link must lead to a file and a heading.
- Commands in the guide run during `make check`, and must print what the page shows.
- The six pages of [the path for a contract](docs/guide/README.md) must also work one after another in one terminal.
- The coverage numbers in the README and in [What verification covers](docs/reference/coverage.md) come from the records, such as
  `conformance/certify-coverage.json`. `tools/certify_coverage.py --write` measures that one again.
- [Read a report](docs/guide/read-a-report.md) and [Assumptions](docs/assumptions.md) must explain every word that
  `hc certify` can print.

`make write-docs` replaces the coverage record, the numbers and the printed output. Review what it changed.

## Details of the setup

Setup uses the committed Cabal freeze file and the Cargo lockfiles needed
by the gate. The first run may need network access. Every check verifies both
the Cairo source archive and the paths and contents of every corelib file.
If verification fails, move the damaged cache entry under
`~/.cache/hairy-cairo/` aside and repeat `make setup`. A custom `HC_CORELIB`
for the gate must point to the same pinned tree's absolute `corelib/src` path.
The O1 and O2 regression tests use the locally built runners by default.
Set `C0_PYTHON` to a Cairo 0 environment for live historical remeasurement.

On macOS the Makefile links Haskell with the Command Line Tools (see [hs/README.md](hs/README.md)).

## Layout

```
hairy-cairo/
  README.md  CONTRIBUTING.md  CHANGELOG.md  SPEC.md  REQUIREMENTS.md  Makefile
  docs/guide/     pages for users, with runnable examples
  docs/reference/ longer pages on commands, the optimizer and coverage
  docs/spec/      numbered specification chapters
  docs/adr/       architecture decision records
  spec/           Lean package HairyCairoSpec (semantics; depends on nothing in the repo)
  checker/        Lean package; depends only on spec/; builds the hc-check executable
  libfuncs/<id>/  per-libfunc data: signature, upstream source, cost, lower bound, proof module
  hs/             cabal project (hc-core, hc-sierra, hc-casm, hc-compile, hc-cert, hc-opt, hc-front, hc-cli)
  rs/             cargo workspace (hc-core, hc-sierra, hc-casm, hc-compile, hc-oracle, hc-conform, hc-bench, hc-cli)
  conformance/    corpus (sources + pinned oracle outputs) and forgeries (must be rejected)
  bench/          benchmark programs, versioned cost tables, scoreboard results
  tools/          lint and structure checks (python3 -I, stdlib only)
```

The dependency rules between these trees are in
[chapter 11](docs/spec/11-layout-and-dependency-rules.md) and are enforced by `tools/`.

## Build the download

`make dist` builds and tests the archive that [the download page](docs/guide/download.md) describes, in a
clean checkout. It compiles the Rust programs again, with neutral names for the directories of your machine, so the
first run takes long. The result is in `build/dist/`. `make dist` publishes nothing.
[The release checklist](docs/release-checklist.md) has the other steps.

## Qualify a local preview

Run `make setup` and then `make -j3 ci` in a clean checkout. The second
command runs the full gate and produces a host-specific, unsigned archive
under `build/packages/`. For a packaging-only check use `make package`.
The package keeps the compiler, checker and optimizers together.
The [preview instructions](docs/preview.md) include example commands and the
assumptions behind them. The archive excludes the oracle, corelib and VM.

The packaging test moves the tools outside the repository, clears the tool
search path and uses an empty home directory. It checks metered and unmetered
receipts, replays an optimized bundle, executes four inputs in the pinned VM
and requires a changed executable to fail replay. `preview.json` records the
commit, archive digest and smoke test results. A separate check with a trusted
digest reads every archive member without executing any packaged binary.

<!-- not run: it names a file of yours -->
```sh
python3 -I tools/package_preview.py verify "$ARCHIVE" --sha256 "$EXPECTED_SHA256"
```
