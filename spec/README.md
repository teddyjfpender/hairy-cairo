# spec — HairyCairoSpec

The trusted specification, as a Lean 4 lake package that depends on Lean core only (no Mathlib, no
other package in this repository). Every certificate claim is stated against these definitions.

| Module | Contents |
|--------|----------|
| `Felt` | the STARK prime and `Felt := Fin PRIME` |
| `Casm/Instruction` | decoded instruction: offsets, registers, operand source, result, updates, opcode, extension |
| `Casm/Encoding` | `encode` / `decode` of instruction words, with kernel-checked examples (`ret`) |
| `Casm/Memory` | partial memory, registers, address arithmetic |
| `Casm/Step` | one VM step (`Step`) and runs (`Run`) for the stone opcode extension |
| `Sierra/Program` | Sierra abstract syntax |
| `Sierra/Types` | scalar value types and what their cells denote (range facts per representation) |
| `Sierra/Libfunc` | libfunc semantics as branch relations (`felt252_add`, `u128_overflowing_add`, …) |
| `Core/Syntax` | typed Core skeleton |
| `Cost/Model` | resources, cost tables, calibrated estimates |
| `Refine/SierraCasm` | what it means for CASM code to implement a libfunc, against every memory |

Rules (enforced by `tools/lint_structure.py`): no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern` or `unsafe` outside `tools/lean_allowlist.txt` (empty); imports only
`HairyCairoSpec.*`, `Init`, `Std`. Builds with `lake build --wfail` (warnings, including missing
docstrings, are errors).

Open proof obligations (stated in prose until proved): `decode (encode i) = some i` for every
well-formed `i`, and `decode w = some i → encode i = w`. Today they are checked on examples by
`decide` and on every corpus word by the Rust and Haskell test-suites.

Toolchain: `lean-toolchain` pins `leanprover/lean4:v4.37.1`.
