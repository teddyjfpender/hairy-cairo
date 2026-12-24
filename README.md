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
  Claims: lowered-to-sierra, sierra-to-casm, typed-family
  The Cairo source is NOT covered.
...
  What the proofs assume
...
  * range_check (2x): Every cell of the range check builtin holds a number below 2^128, and
    the program gets the right part of that memory.
...
What this report does not cover
  * The step from the Cairo source to Sierra. The report starts at Sierra.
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
  Cairo source. A few programs also have a proof from the source. The first line of the report says which.

The compiler can be wrong without making a certificate wrong, because a separate checker decides.
[How it works](docs/how-it-works.md) explains this without Lean. [Assumptions](docs/assumptions.md) lists
what you still have to trust.

## What hairy-cairo is and is not

hairy-cairo is a **certifying compiler with a verified validator**. The compilers
are not proved correct. Each compilation emits certificates, and a validator
proved sound in Lean checks them against the meaning of the input.

- **Does:** for each program the validator accepts, give a kernel-checked proof
  that the compiled artifact matches that meaning, within the stated scope and
  the [trusted base](docs/spec/02-trust-base.md). Optimizers and both backends
  stay untrusted.
- **Does not:** prove the compiler correct for every input. A program outside
  the supported fragment is refused, not certified. Opt-in contracts in the
  trusted base are assumptions until they are proved. No receipt is
  production-ready yet (`production: false`).

In short: Lean checks the proof about the validator. The decision about your program comes from the compiled
program `hc-check`, which you have to trust. A proof must cover every run that a prover could get accepted, and
not only [the runs of an honest virtual machine](docs/honest-runs.md).

## Coverage

<!-- coverage: made from conformance/certify-coverage.json by tools/test_docs.py --write -->
| Input | Total | Certified (Sierra to CASM) | Also a proof about the possible results | Also a proof from the Cairo source, by reading it | The same, for a stored file |
| --- | ---: | ---: | ---: | ---: | ---: |
| Test programs, with a gas counter | 100 | 89 | 34 | 2 | 5 |
| The same programs, without a gas counter | 100 | 89 | 29 | 0 | 0 |
| Starknet example contracts | 17 | 17 | 0 | - | - |

The compiler refuses 11 test programs, because they declare `extern` functions, which Cairo reserves for its
core library. All inputs are for Cairo 2.22.0.
<!-- end of coverage -->

We chose these test programs, so they say little about yours. A *stored file* is one that the checker knows by
its exact text, with a specification that we wrote for it. Any change of that file ends its proof from the source.

## Documentation

- **Use it:** [install](docs/guide/install.md), [first program](docs/guide/first-program.md),
  [certify a contract](docs/guide/certify-a-contract.md), [read a report](docs/guide/read-a-report.md),
  [optimize for gas](docs/guide/optimize.md), [use it in CI](docs/guide/ci.md),
  [troubleshooting](docs/guide/troubleshooting.md)
- **Understand it:** [how it works](docs/how-it-works.md), [assumptions](docs/assumptions.md),
  [honest runs and accepted runs](docs/honest-runs.md)
- **Everything else:** [index of all documents](docs/README.md), [changes](CHANGELOG.md),
  [contributing](CONTRIBUTING.md)
