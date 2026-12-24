# hairy-cairo

hairy-cairo compiles Cairo programs and gives a proof about each result. You run one command. It
tells you what is proved about your compiled program, what the proof assumes and what it does not cover.
It supports Cairo 2.22.0. It is experimental, nobody has audited it, and no result is meant for production.

## Start

The tools are built from source. From the root of this repository, run

<!-- not run: tools/test_install.py tests this command -->
```sh
make install
```

It checks for Python, Rust, GHC, cabal and Lean first. If one is missing, it says how to get it and builds
nothing. The first build needs about 10 GiB of disk space. It took 42 and 47 minutes in our two tests. Only
macOS on Apple silicon is tested. See [Install](docs/guide/install.md).

Save this program as `total.cairo`:

```cairo file=total.cairo
fn main() -> felt252 {
    let mut total = 0;
    let mut i = 1;
    while i != 11 {
        total += i;
        i += 1;
    }
    total
}
```

Then check it:

```sh
export PATH="$PWD/build/bin:$PATH"
hc certify total.cairo
```

This is the real output, with lines left out where you see `...`:

```text
CERTIFIED: Sierra to CASM
  Claims: lowered-to-sierra, sierra-to-casm, typed-family, source-to-sierra
  The Cairo source is covered only up to Sierra, by a proof of its own.
...
  What the proofs assume
...
  * range_check (2x): Every cell of the range check builtin holds a number below 2^128, and
    the program gets the right part of that memory.
...
What this report does not cover
  * One proof from the Cairo source to CASM. There are two proofs that meet at Sierra, and
    no theorem joins them.
  * Whether the program does what you want. This is not an audit.
...
```

`hc certify` also takes a Scarb project or a contract class. [Continue here](docs/guide/first-program.md).

## What a certificate means

**Sierra** is the form of a program between Cairo and machine code. **CASM** is the machine code that the
Cairo virtual machine runs. A certificate connects the two:

- **It means:** take any run of the CASM that returns and meets the assumptions in the report. Its result is one
  that the Sierra program allows, or the Sierra program reaches an operation with a value of the wrong type. With
  the claim `typed` or `typed-family`, the second case cannot happen for arguments of the right types.
- **It does not mean** that your program is correct or safe, that a run ends, or that the Sierra matches your
  Cairo source. Some programs also have a proof from the source. The first line of the report says which, and
  how strong that proof is.

A separate checker decides, so a fault in the compiler does not make a certificate wrong. [How it
works](docs/how-it-works.md) explains this without Lean. [Assumptions](docs/assumptions.md) lists what you trust.

## Find where gas goes

```sh
hc gas path/to/package --run
hc gas diff path/to/old path/to/new --max-increase 1%
```

The first command gives the gas of your Starknet Foundry tests to source lines,
also the gas that a call pays for lines that it did not run. The second one names
the edits behind each change, and can fail in CI. Every total is compared with the
gas report of Foundry. These are measurements and not proofs.
[Find where gas goes](docs/gas.md) describes the reports.

```sh
hc advise path/to/package --run --measure
```

This lists changes to the source that save gas in those tests, each with a patch,
the expected saving and the assumption under which it is safe. `--measure` builds
each patch on a copy and runs your tests with it. No file of yours is changed.
The rules read the source text and are not proved.
[Make a contract cheaper](docs/advise.md) describes them.

```sh
hc bound target/dev/shop_Shop.contract_class.json --entry checkout
```

This gives an upper limit of the gas of an entry point for all inputs, and the
path behind it. A loop without a known end or an unknown contract is a named
parameter and never a guess. Lean checks the gas that the program itself takes.
How often a loop runs is computed and not proved.
[Limit the gas of an entry point](docs/bound.md) says exactly which part is which.

## Compare two versions of a contract

```sh
hc same old/target/dev new/target/dev
```

`hc same` tells for each entry point of two contract classes whether the behaviour is the same.
`same` is proved, `different` comes with an input on which the official runner shows it, and everything
else is `not decided`. Gas is not compared. [The guide](docs/same.md) explains the answers.

## Change the compiler

```sh
hc op my_operation.libfuncs
hc rule my_rules.txt --on path/to/programs
```

`hc op` checks a new Sierra operation or a changed template from one description. It compares both
backends, checks the price, runs edge cases on the VM, searches for wrong results that a dishonest
prover could get accepted, and states what must be proved in Lean. See the
[operation workbench](docs/operation-workbench.md).

`hc rule` tries a rewrite of Sierra that a short text describes. It says where the rule applies, what
each path saves, whether the proved checker accepts it for all inputs, and the smallest input that
speaks against it. `hc rule --mine --on DIR` looks for operations that a rule could save. See the
[optimization lab](docs/optimization-lab.md).

## What hairy-cairo is and is not

hairy-cairo is a **certifying compiler with a verified validator**. The compilers are not proved correct. Each
compilation emits certificates, and a validator proved sound in Lean checks them against the meaning of the input.

- **Does:** for each program the validator accepts, give a kernel-checked proof that the compiled artifact matches
  that meaning, within the stated scope and the [trusted base](docs/spec/02-trust-base.md). Optimizers and backends are untrusted.
- **Does not:** prove the compiler correct for every input. A program outside the supported fragment is refused, not
  certified. Opt-in contracts in the trusted base are assumptions until they are proved. No receipt is
  production-ready yet (`production: false`).

In short: Lean checks the proof about the validator. The decision about your program comes from the compiled
program `hc-check`, which you have to trust. A proof must cover every run that a prover could get accepted, and
not only [the runs of an honest virtual machine](docs/honest-runs.md).

## Coverage

<!-- coverage: made from conformance/certify-coverage.json by tools/test_docs.py --write -->
| Input | Total | Certified (Sierra to CASM) | Also a proof about the possible results | Source to CASM: same results in every accepted run that returns | Source to CASM: same results, **only for an honest placement of memory** | Source to CASM: open after `Out of gas` | Source to CASM: only for this exact file |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Test programs, with a gas counter | 100 | 100 | 39 | 2 | 0 | 5 | 10 |
| The same programs, without a gas counter | 100 | 99 | 34 | 0 | 10 | 0 | 0 |
| Starknet example contracts | 17 | 17 | 0 | - | - | - | - |

All inputs are for Cairo 2.22.0. The compiler refuses 1 of them without a gas counter, because the program needs one.
<!-- end of coverage -->

We chose these programs, so they say little about yours. Each program counts in at most one of the last four
columns. These are different claims, so do not add them up.
- **Honest placement:** code, stack and range checks lie far apart in memory. A verifier also accepts other runs, and
  the official runner packs its memory before a proof. This proof [does not cover them](docs/assumptions.md#honest-runs-only).
- **Open after `Out of gas`:** there, the proof allows a panic with `Out of gas`, also if there was enough.
- **Only for this exact file:** we wrote a specification for this text. Any change of the file ends the proof.

## Documentation

- **Use it:** [install](docs/guide/install.md), [first program](docs/guide/first-program.md),
  [certify a contract](docs/guide/certify-a-contract.md), [read a report](docs/guide/read-a-report.md),
  [optimize for gas](docs/guide/optimize.md), [use it in CI](docs/guide/ci.md),
  [troubleshooting](docs/guide/troubleshooting.md)
- **Understand it:** [how it works](docs/how-it-works.md), [assumptions](docs/assumptions.md),
  [honest runs and accepted runs](docs/honest-runs.md)
- **Everything else:** [index of all documents](docs/README.md), [changes](CHANGELOG.md), [contributing](CONTRIBUTING.md)
- **Licence:** [MIT](LICENSE). A few definitions have [their own terms](THIRD_PARTY.md)
