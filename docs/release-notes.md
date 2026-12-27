# Release notes

These are the notes of v0.2.0, published on 26 December 2026. The text for the next version replaces them. A person has to
review it before it is published.

---

## hairy-cairo v0.2.0

This is the first release that you can download. v0.1.0 was source code only. hairy-cairo compiles
Cairo 2.22.0 programs and gives a proof about each result. One command, `hc certify`, tells you what is proved about your compiled program, what
the proof assumes, and what it does not cover.

**It is experimental. Nobody has audited it, and no result is meant for production.** No independent expert has reviewed
the [assumptions](assumptions.md) behind the proofs. [Issue 77](https://github.com/teddyjfpender/hairy-cairo/issues/77) tracks that review.

### Get it

For macOS on Apple silicon. You need no Rust, Haskell or Lean:

    curl -LO https://github.com/teddyjfpender/hairy-cairo/releases/latest/download/hairy-cairo-macos-arm64.tar.gz
    curl -LO https://github.com/teddyjfpender/hairy-cairo/releases/latest/download/hairy-cairo-macos-arm64.tar.gz.sha256
    shasum -a 256 -c hairy-cairo-macos-arm64.tar.gz.sha256
    tar xzf hairy-cairo-macos-arm64.tar.gz
    export PATH="$PWD/hairy-cairo/bin:$PATH"

[The download page](guide/download.md) has the details and says how to remove it. Then
[certify your first program](guide/first-program.md).

- Commit: 9e254d314c840b666c0b8250402b684308e3eb54
- SHA-256 of `hairy-cairo-macos-arm64.tar.gz`: a646bb6158d4405321e7bca4af66746660b361ed8e7ce677b1d24f54a8ea05e7

### What you can do with it

- **Certify a program.** `hc certify` takes a Cairo file, a Scarb library or a compiled contract class, and has a JSON
  report and exit codes for CI. A checker decides, and it is proved sound in Lean.
- **Certify calls of a contract that end.** With `--require finished-calls-listed`, the proof covers calls of the entry
  points that the checker accepts, with the system calls, the gas and the result, from Sierra to CASM. It does not say
  that a call ends, and it assumes that Starknet replies as documented.
- **Prove some programs from the Cairo source.** This works for a small part of all programs today.
- **Prove a payment.** For two simple forms of a `u128` payment with a fee and for a plain transfer, `hc certify` proves the exact
  balances or the exact error, on request. This proof ends at Sierra.
- **Compare two versions of a contract.** `hc same` looks for a difference in behaviour, `hc diff` lists what changed,
  `hc upgrade-check` compares the storage, and `hc facts` lists what each entry point can do. Each report says what is proved and what is
  only compared or estimated.
- **Review a pull request with one page.** `hc review OLD NEW` joins the behaviour, the storage, the interface and the gas of two
  versions.
- **Run a program.** `hc run` runs a function in the official Cairo VM, with arguments and results as you write them in Cairo.
- **Optimize.** `hc optimize` lowers the steps of programs that you prove off-chain. With `--contract` it rewrites the Sierra
  of a contract, and a check says that it never costs more gas, up to the point where the old program runs out of gas.
- **Keep a proof after an optimization.** `hc certify NEW --original OLD` compares the machine code of the optimized contract with the
  Sierra of the original. If you proved a property of the original in Lean, theorems say
  [when it still holds](guide/optimize.md#keep-a-property-that-you-proved). The property must be about our model of the original Sierra.

### What it does not do

- A certificate does not say that your program is correct or safe, or that a run ends.
- For most programs, the proof starts at Sierra and does not cover the Cairo source.
- Some accepted proofs use facts about the prover and about Starknet that are not proved. The report names them, and
  [the list of assumptions](assumptions.md) explains them. The weakest one is about the builtins across the calls of a contract, and
  [issue 111](https://github.com/teddyjfpender/hairy-cairo/issues/111) says what is missing.
- `hc upgrade-check` compares and does not prove. [Its page](upgrade-check.md) lists unusual storage code for which it can be wrong.
- Use only projects whose build you would run, and only Lean proof files that you wrote or have read. Both can run code on
  your computer.
- No contract has a proof that every call ends with the right result. L1 handlers are not covered, and
  many entry points of larger contracts are refused.
- Most optimized contracts saved nothing or very little in our tests. Measure your own calls.

[The README](../README.md#coverage) has the measured coverage, and [the changes](../CHANGELOG.md) list everything else.

### Known limits of the download

- Tested on macOS 27.3 with Apple silicon only. It may not start on an older macOS.
  There is no archive for Linux, Intel or Windows.
- The programs are not signed with an Apple developer account, and the archive is not signed. Unpack it with `tar` in the
  terminal, not in the Finder.
- The programs contain parts of other projects. `THIRD_PARTY.md` and `LICENSES/` in the archive name them and
  their licences. Three programs contain GNU MP (LGPL 3 or later, or GPL 2 or later). Its source code is next to the archive, in
  `gmp-6.2.1.tar.xz` and `gmp-6.3.0.tar.xz`.
