# spec — HairyCairoSpec

The trusted specification, as a Lean 4 lake package that depends on Lean core only (no Mathlib, no
other package in this repository). Every certificate claim is stated against these definitions.

| Module | Contents |
|--------|----------|
| `Felt` | the STARK prime and `Felt := Fin PRIME` |
| `Casm/Instruction` | decoded instruction: offsets, registers, operand source, result, updates, opcode, extension |
| `Casm/Encoding` | `encode` / `decode` of instruction words; `decode_encode` and `encode_decode` proved for every well-formed instruction |
| `Casm/Ast` | assembly-level instructions (`CellRef`, `ResOperand`, `Instr`) and `Instr.repr`/`words`, mirroring `cairo-lang-casm 2.19.6` `assemble` |
| `Casm/Memory` | write-once memory as a fixed partial map, registers, address arithmetic, `Loaded` |
| `Casm/Step` | one VM step (`Step`) and runs (`Run`) for the stone opcode extension |
| `Casm/Semantics` | `Instr.Sem` per instruction kind and the bridge `Instr.sem_of_step` from encoded words to it |
| `Casm/Run` | runs confined to a code fragment (`RunIn`); steps counted by the run length |
| `Sierra/Program` | Sierra abstract syntax |
| `Sierra/Types` | scalar value types and what their cells denote (range facts per representation) |
| `Sierra/Libfunc`, `Sierra/Libfuncs/*` | libfunc semantics as deterministic branch relations on cell values (felt252, mem, uint, enum) |
| `Core/Syntax` | typed Core skeleton |
| `Cost/Model` | resources, cost tables, calibrated estimates |
| `Refine/Reference` | upstream reference expressions (`CellExpr`, `RefExpr`), evaluation, `ap` shifts |
| `Refine/Implements` | `Compiled` fragments; `Implements` (every memory, so every hint value) and `HintsConstrained`; range-check hypothesis |
| `Refine/Libfuncs/*` | templates mirroring upstream and their `_sound` proofs: felt252 add/sub/mul/const/is_zero, store_temp/rename/dup/drop, jump, branch_align, u8–u128 overflowing add/sub and eq, two-variant enum_init/match |
| `Refine/Glue` | `call`/`ret` frame lemmas for `function_call` and `return` |
| `Refine/Golden` | templates instantiated as in corpus programs equal upstream's words (`decide`) |

Rules (enforced by `tools/lint_structure.py`): no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern` or `unsafe` outside `tools/lean-allowlist.txt` (empty); imports only
`HairyCairoSpec.*`, `Init`, `Std`. Builds with `lake build --wfail` (warnings, including missing
docstrings, are errors).

Open: the whole-program theorem (composing per-statement `Implements` with the checker's glue
checks by induction over runs), gas/cost accounting, enums with more than two variants,
`felt252_div`, and the remaining libfuncs. `u128_lt` is not a separate generic libfunc in 2.19.6;
`<` on unsigned integers compiles to `overflowing_sub`, which is proved.

Toolchain: `lean-toolchain` pins `leanprover/lean4:v4.37.1`.
