# hairy-cairo

hairy-cairo compiles programs and contracts for Cairo 2.22.0, and gives a proof about each result. You run one command. It
tells you what is proved about your compiled code, what the proof assumes and what it does not cover.

- **For Cairo developers:** check the compiled code of a contract, look for a cheaper class that is checked against the first one, and
  see in CI when a proof is lost.
- **For people who work on compilers and proofs:** compilers whose output is checked, and a checker with a soundness
  theorem in Lean 4.

**It is experimental. Nobody has audited it, and no result is meant for production.**

## Start

On a Mac with Apple silicon, [download](docs/guide/download.md#get-it) the programs. Or build them from source, here in the root.
That needs about 10 GiB of disk space, and took 42 and 47 minutes in our two tests:

<!-- not run: tools/test_install.py tests this command -->
```sh
make install
```

If a tool is missing, it says how to get it and builds nothing. Only macOS on Apple silicon is tested. See [Install](docs/guide/install.md).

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

Then check it. After the download, leave out the first line:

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
  * allocation (1x): New memory never overlaps memory that is in use.
...
What this report does not cover
  * One proof from the Cairo source to CASM. There are two proofs that meet at Sierra, and
    no theorem joins them.
  * Whether the program does what you want. This is not an audit.
...
```

For a contract, Scarb builds the class and `hc certify` checks that file: [the path for a contract](docs/guide/README.md).

## What a certificate means

**Sierra** is the form of a program between Cairo and machine code. **CASM** is the machine code that the Cairo virtual machine
runs. A certificate connects the two:

- **It means:** take any run of the CASM that returns and meets the assumptions in the report, also one that only a dishonest prover
  would make. Its result is one that the Sierra
  program allows, or the Sierra program reaches an operation with a value of the wrong type. With the claim `typed` or
  `typed-family`, the second case cannot happen for arguments of the right types.
- **It does not mean** that your program is correct or safe, that a run ends, or that the Sierra matches your Cairo source. Some
  programs also have a proof from the source. The first line of the report says which, and how strong that proof is.
- **It is about the code that `hc` checked.** For a Cairo file, `hc` makes that code itself. What `scarb build` makes from the same
  file is other code.

The compilers are not proved correct, and you do not have to trust them for the step from Sierra to CASM. A separate checker, `hc-check`,
decides about each result, and Lean checks the proof about its rules. **You do have to trust** the compiled program `hc-check` and the
other things in [Assumptions](docs/assumptions.md). No independent expert has reviewed that list. A program that the checker does not support is refused, not
certified. [How it works](docs/how-it-works.md) explains this without Lean.

## Coverage

<!-- coverage: made from conformance/certify-coverage.json and bench/contracts/original.json by tools/test_docs.py --write -->
| What we checked | Result |
| --- | --- |
| Test programs, from Sierra to CASM | 100 of 100 certified with gas, and 99 of 100 without gas |
| The same programs, from the Cairo source to CASM | 14 of 100 have the strongest claim with gas, and 11 of 100 without gas. Some others have a weaker one. |
| Starknet example contracts, from Sierra to CASM | 17 of 17 certified. The report covers nothing of their Cairo source. |
| Calls of these contracts that end | Covered for 99 of 116 entry points, only on request and under [assumptions about Starknet](docs/assumptions.md#calls-of-a-contract) |
| Optimized contracts, against the original | 29 of 29 have the claim, under [more assumptions](docs/assumptions.md#original). In 11 of them the optimizer had changed nothing. |
<!-- end of coverage -->

We chose these inputs, so the numbers say little about your program. [What verification covers](docs/reference/coverage.md) has every
number, with the weaker claims and their limits.

## Where to go next

| You want to | Read |
| --- | --- |
| Check a contract, and look for a cheaper class, from nothing to CI | [The path for a contract](docs/guide/README.md) |
| Find the command for a question, such as "what changed?" or "where does the gas go?" | [Which command do I need?](docs/guide/README.md#i-write-contracts) |
| Understand a report | [Read a report](docs/guide/read-a-report.md) |
| Decide whether to rely on it | [Assumptions](docs/assumptions.md), and [what is ready, command by command](docs/reference/command-status.md) |
| Work on the compiler or the proofs | [Contributing](CONTRIBUTING.md) |
| Find any other page | [All documents, by question](docs/README.md) |

[Changes](CHANGELOG.md) lists what is new. The licence is [MIT](LICENSE), and a few definitions have [their own terms](THIRD_PARTY.md).
