# hairy-cairo

hairy-cairo compiles Cairo programs and gives a proof about each result. You run one command. It
tells you what is proved about your compiled program, what the proof assumes and what it does not cover.
It supports Cairo 2.22.0. It is experimental, nobody has audited it, and no result is meant for production.

## Start

On a Mac with Apple silicon, [download](docs/guide/download.md#get-it) the programs. Or build them from source, here in the root:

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

Then check it. After the download, leave out the first line. The output below is real, with lines left out where you see `...`:

```sh
export PATH="$PWD/build/bin:$PATH"
hc certify total.cairo
```

```text
CERTIFIED: Sierra to CASM
  Claims: lowered-to-sierra, sierra-to-casm, typed-family, source-to-sierra
  The Cairo source is covered only up to Sierra, by a proof of its own.
...
  What the proofs assume
...
  * allocation (1x): New memory never overlaps memory that is in use.
...
What this report does not cover
  * One proof from the Cairo source to CASM. There are two proofs that meet at Sierra, and
    no theorem joins them.
  * Whether the program does what you want. This is not an audit.
...
```

`hc` compiled the file itself, and the report is about that code, not about the output of `scarb build`. `hc run total.cairo`
runs the program. `hc certify` also takes a Scarb project or a contract class. If our front end does not know a part of Cairo,
[the official one](docs/guide/first-program.md#the-official-front-end) can take its place. [Continue here](docs/guide/first-program.md).

## What a certificate means

**Sierra** is the form of a program between Cairo and machine code. **CASM** is the machine code that the
Cairo virtual machine runs. A certificate connects the two:

- **It means:** take any run of the CASM that returns and meets the assumptions in the report. Its result is one
  that the Sierra program allows, or the Sierra program reaches an operation with a value of the wrong type. With
  the claim `typed` or `typed-family`, the second case cannot happen for arguments of the right types.
- **It does not mean** that your program is correct or safe, that a run ends, or that the Sierra matches your Cairo source.
  Some programs also have a proof from the source. The first line of the report says which, and how strong that proof is.

A separate checker decides, so a fault in the compiler does not make a certificate wrong. [How it
works](docs/how-it-works.md) explains this without Lean. [Assumptions](docs/assumptions.md) lists what you trust.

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

<!-- coverage: made from conformance/certify-coverage.json and bench/contracts/original.json by tools/test_docs.py --write -->
| Input | Total | Certified (Sierra to CASM) | Also a proof about the possible results | Source to CASM: same results in every accepted run that returns | Source to CASM: the same, but the proof does not show that a run exists | Source to CASM: the same if the run starts with enough gas | Source to CASM: only for this exact file |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Test programs, compiled with gas (the default) | 100 | 100 | 39 | 14 | 8 | 7 | 7 |
| The same programs, compiled without gas | 100 | 99 | 34 | 11 | 9 | 0 | 0 |
| Starknet example contracts | 17 | 17 | 1 | - | - | - | - |

All inputs are for Cairo 2.22.0. The compiler refuses 1 of them without gas, because the program asks for its gas. In the example contracts, calls that end are covered for 99 of 116 entry points, under the [assumptions about Starknet](docs/assumptions.md#calls-of-a-contract) and only with `--require finished-calls-listed`: all of them in 11 contracts, and none in 4. The claim `contract-class`, which needs a prover of its own, holds for 0 of these contracts. For 88 of the 116, `hc-check contract-source` also compares finished calls with [the entry point as written in Cairo](docs/spec/24-source-to-sierra.md#248-entry-points-of-contracts): all of them in 7 contracts, and none in 6. This check is experimental: four reviews found thirteen sources that it accepted wrongly before the release, we found two more, and the fourth review a way round the tool for the cross-check; its reading of Cairo is tested and not proved, and it is no defence against someone who writes the source to deceive you. `hc certify` does not run it. With `--frontend upstream`, the official Cairo compiler makes the Sierra, and nothing is claimed about the source: 100 of 100 test programs with gas are certified, and 12 of 12 small programs, of which our own front end compiles 12. `hc certify NEW --original OLD` compares an optimized contract with the original. 29 of 29 classes have the claim `optimized-to-original`: 12 public ones and 17 examples, with 522 entry points. In 11 of these classes the optimizer changed nothing, so the claim compares equal programs there. 292 of the entry points can reach code that it changed. All of the entry points need [assumptions about Starknet and the caller](docs/assumptions.md#original). 221 need no assumption about types inside the contract.
<!-- end of coverage -->

The table uses the default build without the [optional class prover](docs/spec/metered-calls.md#require-a-call-proof). We chose these programs, so they say little about yours. The last four columns are different claims, so do not add them up.
- **A run exists:** shown only for [memory with much room between its parts](docs/assumptions.md#honest-runs-only).
- **Enough gas:** the report prints a bound for each turn of a loop and each recursive call. A run that starts with less may
  panic with `Out of gas`, and the proof does not say if it really needed more. It also does not show that a run exists.
- **Only for this exact file:** we wrote a specification for this text. Any change of the file ends the proof.

## Documentation

- **Use it:** [which command do I need?](docs/guide/README.md), [install](docs/guide/install.md), [download](docs/guide/download.md),
  [first program](docs/guide/first-program.md), [certify a contract](docs/guide/certify-a-contract.md), [prove counter rollback](docs/spec/metered-calls.md),
  [read a report](docs/guide/read-a-report.md), [optimize for gas](docs/guide/optimize.md), [use it in CI](docs/guide/ci.md),
  [troubleshooting](docs/guide/troubleshooting.md)
- **More commands:** [`hc gas`](docs/gas.md) shows the gas of your tests by source line, [`hc advise`](docs/advise.md)
  proposes patches that save it, [`hc explore`](docs/guide/optimize.md#search-a-trusted-cairo-package-with-hc-explore)
  measures combinations against stateful calls, [`hc campaign`](docs/guide/campaign.md) discovers tests and compares measured candidates, [`hc bound`](docs/bound.md) limits the gas of an entry point, [`hc facts`](docs/facts.md)
  lists what it can do, [`hc diff`](docs/diff.md), [`hc same`](docs/same.md) and [`hc upgrade-check`](docs/upgrade-check.md) compare
  two versions, [`hc review`](docs/guide/review-a-pull-request.md) puts their answers on one page, and [`hc op`](docs/operation-workbench.md) and [`hc rule`](docs/optimization-lab.md) test operations and rewrite rules
- **Understand it:** [how it works](docs/how-it-works.md), [assumptions](docs/assumptions.md), [honest runs and accepted runs](docs/honest-runs.md)
- **Everything else:** [index of all documents](docs/README.md), [changes](CHANGELOG.md), [contributing](CONTRIBUTING.md)
- **Licence:** [MIT](LICENSE). A few definitions have [their own terms](THIRD_PARTY.md)
