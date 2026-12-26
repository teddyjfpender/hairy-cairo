# Release notes

**Draft for v0.2.0. A person has to review it before it is published.**

---

## hairy-cairo v0.2.0

hairy-cairo compiles Cairo 2.22.0 programs and gives a proof about each result. One command, `hc certify`, tells you what
is proved about your compiled program, what the proof assumes, and what it does not cover.

**It is experimental. Nobody has audited it, and no result is meant for production.** No independent expert has reviewed
the [assumptions](assumptions.md) behind the proofs. [Issue 77](https://github.com/teddyjfpender/hairy-cairo/issues/77) tracks that review.

### Get it

This release is source code only. It is tested on macOS with Apple silicon.

    git clone --branch v0.2.0 https://github.com/teddyjfpender/hairy-cairo.git
    cd hairy-cairo
    make install
    export PATH="$PWD/build/bin:$PATH"

`make install` first checks for the tools that it needs, and says how to get what is missing. See [Install](guide/install.md),
then [certify your first program](guide/first-program.md).

### New in this version

- **Keep a proof after an optimization.** `hc certify NEW --original OLD` compares the machine code of an optimized contract
  with the Sierra of the original: the same calls to Starknet and the same result, for no more gas, up to where the original
  runs out of gas. If you proved a property of the original in Lean, theorems say
  [when it still holds](guide/optimize.md#keep-a-property-that-you-proved). The property must be about our model of the original Sierra.
- **Review a pull request with one page.** `hc review OLD NEW` joins the behaviour, the storage, the interface and the gas of two
  versions. Each line says whether it is proved, measured, compared or estimated.
- **Check an upgrade.** `hc upgrade-check` says for each stored variable whether the new version reads what the old one
  wrote. It is a comparison and not a proof, and [its page](upgrade-check.md) lists its limits.
- **See what a contract can do.** `hc facts` and `hc panics` list the storage, the calls and the failures of each entry point.
- **Run a program.** `hc run` runs a function in the official Cairo VM, with arguments and results as you write them in Cairo.
- **Certify calls of a contract that end.** With `--require finished-calls-listed`, the proof covers calls of the entry points
  that the checker accepts, with the system calls, the gas and the result, from Sierra to CASM. It does not say that a call
  ends, and it assumes that Starknet replies as documented.
- **Prove a payment.** For two simple forms of a `u128` payment with a fee and for a plain transfer, `hc certify` proves the exact
  balances or the exact error, on request. This proof ends at Sierra.

### What it does not do

- A certificate does not say that your program is correct or safe, or that a run ends.
- For most programs, the proof starts at Sierra and does not cover the Cairo source.
- Some accepted proofs use facts about the prover and about Starknet that are not proved. The report names them, and
  [the list of assumptions](assumptions.md) explains them.
- L1 handlers are not covered, and many entry points of larger contracts are refused.
- Most optimized contracts saved nothing or very little in our tests. Measure your own calls.

[The README](../README.md#coverage) has the measured coverage, and [the changes](../CHANGELOG.md) list everything else.
- Use only projects whose build you would run, and only Lean proof files that you wrote or have read. Both can run code on
  your computer.
