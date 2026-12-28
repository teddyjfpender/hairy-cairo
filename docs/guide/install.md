# Install hairy-cairo

*Step 1 of [the path for a contract](README.md).*

You get the command `hc` and its checker, built from source. The first build took 42 and 47 minutes in our two tests and needs about
10 GiB of disk space. **On a Mac with Apple silicon, the [download](download.md) needs no build.** To change the tools, also read
[Contributing](../../CONTRIBUTING.md).

hairy-cairo is experimental. [The README](../../README.md#what-a-certificate-means) says what its proofs cover.

## The short version

<!-- not run: tools/test_install.py tests this command -->
```sh
git clone https://github.com/teddyjfpender/hairy-cairo.git
cd hairy-cairo
make install
export PATH="$PWD/build/bin:$PATH"
```

If a tool is missing, `make install` says so and builds nothing. Do what it prints,
then run it again. At the end it compiles one program, checks the result with the
Lean checker and runs it. Only then does it report success.

The `export` line lasts until you close the terminal. To keep it, add it to the
startup file of your shell, with the full path in place of `$PWD`.

## Platforms

| Platform | State |
| --- | --- |
| macOS on Apple silicon | Tested on macOS 27.3.1 |
| macOS on Intel | Not tested. The installer prints a warning and continues. |
| Linux | Not tested. The installer prints a warning and continues. |
| Windows | Not supported. The installer stops. |

## What you need

`make doctor` checks this list and changes nothing. The versions come from the files
that pin them, so the installer and the build always ask for the same ones.

| Tool | Version | How to get it |
| --- | --- | --- |
| Python | 3.12 or newer, as `python3` | [python.org](https://www.python.org/downloads/), or `brew install python` |
| Rust | exactly 1.96.0 | Install [rustup](https://rustup.rs), then `rustup toolchain install 1.96.0 --profile minimal --component clippy,rustfmt` |
| GHC, the Haskell compiler | exactly 9.6.6, as `ghc-9.6.6` | Install [ghcup](https://www.haskell.org/ghcup/), then `ghcup install ghc 9.6.6` |
| cabal, the Haskell build tool | 3.16.1.0. Another version gives a warning, because no other is tested. | `ghcup install cabal 3.16.1.0 --set` |
| Lean, the proof checker | exactly 4.37.1 | Install [elan](https://github.com/leanprover/elan), then `elan toolchain install leanprover/lean4:v4.37.1` |
| C linker | macOS: the Apple Command Line Tools. Xcode alone is not enough. Linux: a compiler named `cc`. | macOS: `xcode-select --install` |

You also need `make` and `git`. On macOS both come with the Command Line Tools. The
version of `make` that Apple ships is enough.

You need network access for the first build. It downloads the Cairo 2.22.0 core library
from GitHub, Rust crates from crates.io and Haskell packages from Hackage. The core
library is compared with a pinned SHA-256 digest.

## What it builds

| Program | What it does |
| --- | --- |
| `hc` | The command you use. It compiles, [certifies](../certify.md), [runs](first-program.md#run-it), optimizes and verifies. |
| `hc-check` | The checker written in Lean. It decides whether a certificate is accepted. |
| `hc-hs` | The Haskell compiler. `hc` starts it to read Cairo source and to compile a second time. |
| `hc-opt` | The rules of the optimizer for off-chain programs. `hc` starts it. |
| `hc-oracle` | The official Cairo 2.22.0 compiler in a small wrapper. It computes gas costs, runs programs for `hc run`, and compiles Cairo source when you ask for it. |
| `o2-run` | Runs a compiled off-chain program in the Cairo VM and prints the steps. |

`hc` looks for the other programs in its own directory, so keep them together.

Outside the checkout, the build writes only to the download caches: `~/.cache/hairy-cairo`
for the core library, and the usual caches of cargo and cabal.

## Options

| Command | Effect |
| --- | --- |
| `make install PREFIX=/some/directory` | Install into `/some/directory/bin` in place of `build/bin`. |
| `make install JOBS=2` | Run at most two jobs at once. Use it when memory is short. |
| `make install OFFLINE=1` | Download nothing. It fails if something was never downloaded. |

Run `make install` again after `git pull`. It rebuilds only what changed.

## Time and disk space

Allow about 10 GiB of disk space. One first build used 4.9 GiB in the checkout. The
Haskell package cache took 1.3 GiB more and the Rust crates 0.2 GiB. The checkout of
an earlier test build used 8.2 GiB.

Two first builds from nothing took 42 and 47 minutes, at two jobs on a busy
machine with Apple silicon. The toolchains were already installed, and every download
cache was empty. Your time will differ. A repeated `make install` after a small change
took 25 seconds.

## Build a Scarb project

`hc build` and `hc certify` read a project through Scarb, the Cairo package manager. `hc optimize` and `hc verify` do
the same with `--frontend upstream`. They accept only Scarb 2.22.0. If your `scarb` has another version, you can keep it. Download the
right one to the hairy-cairo cache and name it for `hc` only:

```sh
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
```

Run this line from the root of the checkout or of the unpacked [download](download.md).

`hc same` and `hc bound` start Scarb only if a class file is older than its source, to see whether
[a new build gives the same class](../errors.md#a-class-file-that-is-older-than-its-source).

## Measure the gas of tests

[`hc gas`](../gas.md) and [`hc advise`](../advise.md) read the traces of Starknet Foundry, which `make install` does not
bring. Install it with [its own instructions](https://foundry-rs.github.io/starknet-foundry/getting-started/installation.html).
Foundry needs `universal-sierra-compiler`, and one that knows the Sierra version of your Scarb. With an old one no test
runs, and `hc gas --run` ends with the [code](../errors.md) `foundry-failed` and shows the reason.

If the programs are not on your `PATH`, set `SNFORGE` and `UNIVERSAL_SIERRA_COMPILER` to them. No other command needs Foundry.

## Check the installed checker

After an upgrade, run the checker from the same directory as `hc`.
An older checker may lack a command that the compiler offers.

```sh
export PATH="$PWD/build/bin:$PATH"
hc-check capabilities --json
```

```text
{"commands":["source-sierra-transfer","source-sierra-split","source-sierra-surcharge"],"format":"hc-check-capabilities/v1"}
```

This lists the commands for recorded Sierra calls in this checker. It does
not check a program. Use `hc version --tools --json` to find the paths and
digests of the selected programs. That inventory does not run the checker.
If you have a certificate file named `capabilities`, pass `./capabilities`.

## When something fails

| Message | What to do |
| --- | --- |
| `PROBLEM` in the first list | Follow the line below it, then run `make install` again. |
| `cargo ... first on PATH` | Another Rust, often from Homebrew, hides rustup. Put `~/.cargo/bin` first on your `PATH`. |
| `corelib verification failed` | A cached file is damaged. Move `~/.cache/hairy-cairo` aside and try again. |
| `this step failed with exit code ...` | The real error is above this line. The message names the command and directory, so you can run it alone. |
| `cannot run hc-hs ...`, `cannot run hc-check ...` | The programs were separated. Use the directory that `make install` printed. |
| `expected Scarb and Cairo 2.22.0 ...` | `hc build` or `hc certify` found another Scarb. The message names it. See [Build a Scarb project](#build-a-scarb-project). |
| `HC_... are set in your shell` | These variables replace the installed programs. Remove them with `unset`. |

## Remove it

Delete the checkout, the `PREFIX/bin` programs if you chose a `PREFIX`, and
`~/.cache/hairy-cairo`.

Next: [certify your first program](first-program.md).
