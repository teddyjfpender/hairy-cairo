# Release notes

These are the notes of v1.0.0-rc-alpha, an early candidate for v1.0.0 without a download. The last release with a download is
[v0.2.0](https://github.com/teddyjfpender/hairy-cairo/releases/tag/v0.2.0).

---

## hairy-cairo v1.0.0-rc-alpha

**This is an early candidate, and not v1.0.0.** It has all work up to 28 December 2026 in one place, to build and to try. The complete
check has **not** passed on this commit. There has been no full release audit and no independent expert has reviewed the [assumptions](assumptions.md). Do not
use a result for production.

There are no programs to download. Build them from the source, as below. The [v0.2.0
download](https://github.com/teddyjfpender/hairy-cairo/releases/tag/v0.2.0) stays the latest release.

### Build it

You need a Mac with Apple silicon, about 10 GiB of disk space, Python 3.12, Rust 1.96.0, GHC 9.6.6, cabal 3.16.1.0 and Lean 4.37.1.
Linux is not tested.

```sh
git clone --branch v1.0.0-rc-alpha https://github.com/teddyjfpender/hairy-cairo.git
cd hairy-cairo
make doctor
make install
export PATH="$PWD/build/bin:$PATH"
hc version
```

`make doctor` lists what is missing and changes nothing. `make install` took 42 and 47 minutes in two earlier tests, and ends with a
small program that it compiles, checks and runs. `make install JOBS=2` needs less memory. [Install](guide/install.md) has the
details, and [the path for a contract](guide/README.md) comes next.

### What is new since v0.2.0

- **From the Cairo source to optimized CASM.** `hc certify CLASS --source FILE` compares the entry points of a contract with the source as
  you wrote it, also for an optimized class. It covers 88 of 116 entry points of our example contracts, and 16 of 19 of
  OpenZeppelin's `ERC20Upgradeable` 4.0.1. It is experimental and gives no claim, because our reader of Cairo is tested and not proved.
- **Properties of a real token.** What `transfer`, `approve` and `transfer_from` of that ERC20 do is proved in Lean, for the compiled code of the
  original and of each accepted optimized class.
- **A cheaper token.** `tools/unfold_class.py` brings a `transfer` of that ERC20 from 196,330 to 173,800 gas, if amounts and balances are below
  2^128. The code gets more than three times as long, and other classes save little or nothing. Do not combine it with `hc optimize`: `hc
  certify` refused the result against the original.
- **Clearer commands.** Errors name what you probably meant and the next step, and `hc explain CODE` says what a message means.
- **New guides:** one path from the installation to CI, a small Lean project on our theorems, and a map of the Lean code.
- **Shorter proofs.** About 7,000 lines of Lean fewer, with every protected statement unchanged.

[The changes](../CHANGELOG.md) have the full list.

### New assumptions

The owner has not yet approved these for a final release, and no expert has reviewed them.

- **Six conditions on the operating system of Starknet**, [O1 to O6](assumptions.md#builtins-across-calls), for claims about calls of a
  contract. Lean derives the per-call rules given those conditions, valid whole segments and the call bound.
  The [technical audit](spec/os-assumptions.md) adds instruction proofs, an outer bootloader comparison
  and replay of an older OS. Inner task correspondence, complete path coverage and proof-system
  guarantees remain open. AddMod and MulMod are excluded.
- **Our reader of Cairo contracts**, only for the comparison with the source. Reviews found fifteen sources that it had accepted wrongly. They
  are repaired, and there can be more.
- **The premises of the [external call prover](assumptions.md#metered-call-prover)**, only if you turn it on.

### What was checked, and what was not

- A complete check ran on the commit `a55b5d06`, before the last seven branches were joined. One step ran out of time on a
  busy machine, twice. Everything else passed. Without a time limit, the part that had run out of time passed.
- Each joined branch passed the checks of its own area, except as listed next. **The complete check has not run on the joined commit.**
- The last repairs of `hc explain` and of the error messages have not had all of their tests.
- The Lean guide and the map of the Lean code have not been reviewed.
- One finding about the reader of the source is open: it can refuse a component whose method has the same name as another one, although it
  read it before. The unfinished repair is on the branch `codex/oz-coverage-repairs`.

### What remains for v1.0.0

[Issue 162](https://github.com/teddyjfpender/hairy-cairo/issues/162) is the complete list. The main points:

1. Finish the open points above, and pass the complete check in one run.
2. Read the rest of the language of real contracts from source: `ByteArray`, constructors, L1 handlers.
3. Trust less in our reader of Cairo: prove it, or check it against a second one.
4. Prove that a call ends, and cover a whole class with one theorem.
5. Have independent experts review the assumptions, above all those about the operating system of Starknet.
6. Make the cheaper token calls part of `hc optimize`, also for entry points with loops.
7. Offer signed downloads, also for Linux, after a legal review of the licences.
