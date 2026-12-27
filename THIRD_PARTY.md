# Third-party material

hairy-cairo is released under the [MIT License](LICENSE). The material below comes from other
projects and keeps its own terms.

## Included in this repository

| Where | Source | Licence | Changes |
| --- | --- | --- | --- |
| Parts of `spec/HairyCairoSpec/Air/Step.lean`: the machine state, the instruction operands and the next-state relation | `Verification/Semantics` in [starkware-libs/formal-proofs](https://github.com/starkware-libs/formal-proofs), commit `d0dd8279612a248cbc6bf6d286030bf0bb2a37ff` | [Apache License 2.0](LICENSES/Apache-2.0.txt) | Rewritten for Lean core and the Cairo field. Clauses for the opcode extensions were added. |
| `conformance/contract-source/openzeppelin/packages`: 25 source files | [OpenZeppelin/cairo-contracts](https://github.com/OpenZeppelin/cairo-contracts), commit `bba6a71b15b2cd9b9a215b145aa49af8a6043a45` | [MIT License](conformance/contract-source/openzeppelin/LICENSE) | None |
| `conformance/openzeppelin-erc20/class.json`: a compiled contract, for tests and proofs | [OpenZeppelin/cairo-contracts](https://github.com/OpenZeppelin/cairo-contracts) 4.0.1, commit `bba6a71b15b2cd9b9a215b145aa49af8a6043a45` | MIT License, `conformance/openzeppelin-erc20/LICENSE` | None after the build. Its manifest names the build settings. |

The relation is described in J. Avigad, L. Goldberg, D. Levit, Y. Seginer and A. Titelman,
"A Verified Algebraic Representation of Cairo Program Execution", CPP 2022,
[arXiv:2109.14534](https://arxiv.org/abs/2109.14534).

## Used but not included

These are fetched when you build or test, and are not copied in this repository.

| Project | Used for | Licence |
| --- | --- | --- |
| [starkware-libs/cairo](https://github.com/starkware-libs/cairo) | Reference compiler, test runner and the Cairo core library | Apache License 2.0 |
| cairo-vm-lean, whose repository is not public | Optional comparison of machine models | Apache License 2.0 |

Rust and Haskell packages keep the licences stated in their own packages. The exact versions are in
the lock files.

## Included in the download

The archive of `make dist` has programs that contain parts of other projects, and a copy of the Cairo core library.
Its directory `LICENSES/` has these texts. Those marked with * are written by `make dist` and are not in the repository.

| Part | Where it is | Licence | Text |
| --- | --- | --- | --- |
| Cairo core library 2.22.0, unchanged, from [starkware-libs/cairo](https://github.com/starkware-libs/cairo) | `lib/` | Apache License 2.0 | `LICENSES/cairo-corelib.txt`* |
| Rust crates, among them the Cairo compiler and cairo-vm. The file lists each one with the address of its source code. | `hc`, `hc-oracle`, `o2-run` | Mostly MIT or Apache License 2.0. A few have the Mozilla Public License 2.0 or another one. | `LICENSES/rust-crates.txt`*, `LICENSES/MPL-2.0.txt`, `LICENSES/starknet-types-core.txt` |
| Rust standard library | the same programs | MIT or Apache License 2.0, and those of its parts | `LICENSES/rust-library.html`* |
| Haskell packages. The file lists each one with the address of its source code. | `hc-hs`, `hc-opt` | BSD and MIT licences | `LICENSES/haskell-packages.txt`* |
| Runtime and libraries of GHC 9.6.6 | the same programs | BSD licences | `LICENSES/ghc-9.6.6.txt` |
| Lean 4.37.1 runtime and library | `hc-check` | Apache License 2.0 | `LICENSES/lean-release.txt`*, `LICENSES/Apache-2.0.txt` |
| mimalloc and libuv, as a part of the Lean runtime | `hc-check` | MIT, and other permissive licences for parts of libuv | `LICENSES/lean-4.37.1.txt` |
| [CaDiCaL](https://github.com/arminbiere/cadical), as a part of the Lean library | `hc-check` | MIT | `LICENSES/lean-release.txt`* |
| [GNU MP](https://gmplib.org), version 6.2.1 with GHC and 6.3.0 with Lean | `hc-hs`, `hc-opt`, `hc-check` | GNU Lesser General Public License 3 or later, or GNU General Public License 2 or later | `LICENSES/LGPL-3.0.txt`, `LICENSES/GPL-3.0.txt` |

GNU MP is linked statically. The source code of the programs is in this repository, at the commit in `manifest.json`.
[The installation page](docs/guide/install.md) says how to build them, also with toolchains that have another version of
GNU MP.
The source code of GNU MP is at [gmplib.org](https://gmplib.org/download/gmp/), and [each release](https://github.com/teddyjfpender/hairy-cairo/releases)
with a download also has both versions. GHC builds its copy of 6.2.1 with
[a small patch](https://github.com/ghc/ghc/tree/ghc-9.6.6-release/libraries/ghc-bignum/gmp).
