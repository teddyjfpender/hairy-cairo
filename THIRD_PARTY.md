# Third-party material

hairy-cairo is released under the [MIT License](LICENSE). The material below comes from other
projects and keeps its own terms.

## Included in this repository

| Where | Source | Licence | Changes |
| --- | --- | --- | --- |
| Parts of `spec/HairyCairoSpec/Air/Step.lean`: the machine state, the instruction operands and the next-state relation | `Verification/Semantics` in [starkware-libs/formal-proofs](https://github.com/starkware-libs/formal-proofs), commit `d0dd8279612a248cbc6bf6d286030bf0bb2a37ff` | [Apache License 2.0](LICENSES/Apache-2.0.txt) | Rewritten for Lean core and the Cairo field. Clauses for the opcode extensions were added. |

The relation is described in J. Avigad, L. Goldberg, D. Levit, Y. Seginer and A. Titelman,
"A Verified Algebraic Representation of Cairo Program Execution", CPP 2022,
[arXiv:2109.14534](https://arxiv.org/abs/2109.14534).

## Used but not included

These are fetched when you build or test, and are not copied here.

| Project | Used for | Licence |
| --- | --- | --- |
| [starkware-libs/cairo](https://github.com/starkware-libs/cairo) | Reference compiler, test runner and the Cairo core library | Apache License 2.0 |
| [cairo-vm-lean](https://github.com/starknet-innovation/cairo-vm-lean) | Optional comparison of machine models | Apache License 2.0 |

Rust and Haskell packages keep the licences stated in their own packages. The exact versions are in
the lock files.
