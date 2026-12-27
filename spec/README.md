# spec — HairyCairoSpec

The trusted specification, as a Lean 4 lake package that depends on Lean core only (no Mathlib, no
other package in this repository). Every certificate claim is stated against these definitions.

| Module | Contents |
|--------|----------|
| `Felt` | the STARK prime and `Felt := Fin PRIME` |
| `Casm/Instruction` | decoded instruction: offsets, registers, operand source, result, updates, opcode, extension |
| `Casm/Encoding` | `encode` / `decode` of instruction words; `decode_encode` and `encode_decode` proved for every well-formed instruction |
| `Casm/Ast` | assembly-level instructions (`CellRef`, `ResOperand`, `Instr`) and `Instr.repr`/`words`, mirroring `cairo-lang-casm 2.22.0` `assemble` |
| `Casm/Memory` | write-once memory as a fixed partial map, registers, address arithmetic, `Loaded` |
| `Casm/Step` | one VM step (`Step`) and runs (`Run`) for the stone opcode extension |
| `Casm/Semantics` | `Instr.Sem` per instruction kind and the bridge `Instr.sem_of_step` from encoded words to it |
| `Casm/Run` | runs confined to a code fragment (`RunIn`); steps counted by the run length |
| `Sierra/Program` | Sierra abstract syntax |
| `Sierra/Types` | scalar value types and what their cells denote (range facts per representation) |
| `Sierra/Libfunc`, `Sierra/Libfuncs/*` | libfunc semantics as branch relations on cell values (felt252, mem, uint, enum, locals and structs, gas); all deterministic except `alloc_local` (any value) |
| `Core/Syntax` | typed Core skeleton |
| `Cost/Model` | resources, cost tables, calibrated estimates |
| `Source/{Contract,Equality,Closed,Reader,Policy}` | observational preservation, a resolved example, closed source interpretation, typed Core, folding and compatibility |
| `Target/*` | [Sierra and CASM as instances of the source contract](../docs/spec/21-target-progress.md): accepted runs on any memory, the reference prover, its possible failures, the proofs that these are machines of `Simulation` and a platform of `EndToEnd`, whole programs as passes of that statement, and controls on real instructions |
| `Simulation/*` | [transition systems, measured matching, pass evidence and checked witnesses](../docs/spec/22-simulation.md) that give `Preserves` for whole programs with loops, calls and recursion; CASM, Sierra and Lowered instances; a checked relocation pass; controls |
| `Cairo/{Value,Primitive,Core,Eval,Laws,Meaning,Examples}` | [semantics of a Cairo source fragment](../docs/spec/20-cairo-source-semantics.md): typed values, the corelib operation table, an evaluator and its behaviours |
| `Cairo/{Surface,Lexer,Parser,Elaborate,Check,Reader,Equal,SourceExamples}` | reader for that fragment: from the bytes of a file to a core program, or a refusal with a reason |
| `Cairo/{Sound,Halts,Gas,Cells,LoopExamples}` | theorems for every accepted file: no stuck run, termination, sufficient gas, and the cells that a runner sees |
| `SourceSierra/*` | [symbolic runs of the source semantics](../docs/spec/24-source-to-sierra.md): terms and facts, a machine for the evaluator, all shapes of the arguments, induction over finished Sierra runs, and a bound on the length of every run |
| `Math/Unsigned`, `Math/Signed`, `Refine/MathUnsigned`, `Refine/MathSigned` | [integer laws and exact Sierra bridges](../docs/spec/mathematical-operations.md) |
| `Refine/LocalWitness` | a disjoint frame, code and range-check layout for constructive CASM executions |
| `Refine/Automatic*` | [automatic typing](../docs/spec/automatic-typing.md), total evaluation and uniqueness for admitted functions |
| `Gas/Path` and `Host/*` | path budgets, nested calls, rollback, pool arithmetic and ordered effects |
| `EndToEnd/*` | [the end-to-end statement](../docs/spec/19-end-to-end.md): open programs, outcomes and host contract, accepted runs of a platform, composition, a control-flow check for forward code, a platform for one call of a function, contracts linked behind one host, and controls |
| `Air/*` | a [model of the AIR step](../docs/spec/19-end-to-end.md) over field elements, for review against its cited sources, its relation to `Casm.Step`, and the lift to whole runs of checked code |
| `Starknet/*` | [the Starknet host of Cairo 2.22.0](../docs/spec/26-starknet-host.md) as a host of that statement: storage, events, calls, deployments, prices and rollback, its laws, an evaluator, linked contracts, and controls |
| `Refine/Reference` | upstream reference expressions (`CellExpr`, `RefExpr`), evaluation, `ap` shifts |
| `Refine/Implements` | `Compiled` fragments; `Implements` (every memory, so every hint value) and `HintsConstrained`; range-check hypothesis |
| `Refine/Libfuncs/*` | templates mirroring upstream and their `_sound` proofs: felt252 add/sub/mul/const/is_zero, store_temp/rename/dup/drop, jump, branch_align, u8–u128 overflowing add/sub and eq, two-variant enum_init/match; `Locals`: `build_identity` (upcast, `*_to_felt252`, ap-tracking, …), struct_construct/deconstruct, alloc_local, store_local, finalize_locals, redeposit_gas; `Gas`: withdraw_gas (constant cost) |
| `Refine/Env` | variable environments, `Agree` (references evaluate to the variables' values), `RunIn.split`/`append` |
| `Refine/Soundness` | whole-function refinement: annotated programs (`Annot`, `Annot.Valid`), the Sierra meaning (`Returns`, `IllTyped`), and `Annot.sound` |
| `Refine/Glue` | `call`/`ret` frame lemmas for `function_call` and `return` |
| `Refine/Calls` | whole-program refinement with calls and recursion: runs over register predicates (`RunS`), frames told apart by `fp` (`Annot.Live`), frame facts (`Frm`), `Annot.ValidC` and `Annot.soundC` |
| `Refine/CallSite` | one executed call of a valid annotation, whatever led to it: if the callee returns, the caller holds results of the callee's Sierra body (`docs/spec/call-sites.md`) |
| `Refine/Golden` | templates instantiated as in corpus programs equal upstream's words (`decide`) |

Rules (enforced by `tools/lint_structure.py`): no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern` or `unsafe` outside `tools/lean-allowlist.txt` (empty); imports only
`HairyCairoSpec.*`, `Init`, `Std`. Builds with `lake build --wfail` (warnings, including missing
docstrings, are errors).

## What is proved

`Annot.sound` (in `Refine/Soundness`): for a valid annotation of a program whose statements are
invocations of libfuncs with `Implements` proofs and `return`s (no `function_call`), every run of
the loaded code from a statement whose environment agrees with the Sierra variables, that stays in
the program and stops at a `return`, either is matched by a Sierra execution (`Returns`) that
returns exactly the values the run leaves at `[ap - n] .. [ap - 1]` with `fp` unchanged, or the
Sierra execution reaches an ill-typed invocation (`IllTyped`: a libfunc precondition fails).
Loops are covered (induction on the run length). Hypotheses, each per state the run visits:
`ap < 2^64`, the range-check segment hypothesis `RcHyp` at each statement, memory is total (only
`alloc_local` needs it); plus code loaded below `2^64`. The checker instantiates this as
`check_sound_callFree` (`checker/README.md`).

What is proved about gas (`Sierra/Libfuncs/Gas`, `Refine/Libfuncs/Gas`): `withdraw_gas` charging
`k` takes branch 0 exactly when the gas counter `g` satisfies `k <= g` and returns `g - k`, and
branch 1 exactly when `g < k` and returns `g` unchanged (given `g < 2^128`, the counter's type
invariant); `redeposit_gas` returns `g + k`. That is a cost *relation* between the counter
values; `k` is the constant in the emitted code (or certificate), and that it equals upstream's
gas metadata for the statement (OBL-LF-COST, OBL-GLUE-GAS) is **not** proved here. Neither is any
claim that the counter bounds execution steps. The checker's `Gas/Tariff` decides, for the
whole-program gas receipt only, that every kernel fragment's per-branch steps, range checks and
builtin records fit the solver's tariff, and `Gas/Trace` sums them over the branches of a returning
execution: a builtin pointer returns advanced by exactly the cells counted (`Cursors.Sound.advance`)
and stored local cells never exceed the reserved ones (`Holes.Sound.balance`). See
`docs/spec/mathematical-operations.md`. The runtime-priced forms
(`Sierra/Libfuncs/Runner`, `Prices`) charge `k + Σ count · price` with prices read from the
runner's `BuiltinCosts` table; `Gas/Tokens` states that sum and `Gas/Deltas` how each form moves
the counter. `Gas/Host` names the opt-in Starknet OS host contract STARKNET-SYSCALL-GAS-HOST
(`SyscallGasHost`: at every syscall invocation reached from the entry, the record read at the
System pointer it passes has response gas at most its request gas) and derives a
syscall's counter move from it (`delta_syscall`). It is a hypothesis of the whole-program
theorem for programs with syscalls, never an axiom. `Gas/Reserve` proves that
`gas_reserve_create` and `gas_reserve_utilize` conserve the counter plus the live reserve, the
ledger's second account (`Gas/Ledger`, `resVal`, `resFlow`). `Gas/Squash` bounds
`felt252_dict_squash`'s refund by the dictionary's entry count (`squash_refund_le`, by induction
over the squash loop). `Gas/Arena` names the second opt-in contract, SEGMENT-ARENA-VALIDATED
(`ArenaHost`: the segment arena's table is validated and every reached dictionary allocation and
squash uses a row of it; a program that only accesses a dictionary parameter names it too), values a dictionary pointer at `5020` per record since its segment's
start, and proves that this credit pays for a squash's steps, range checks and refund
(`squash_paid`). `Gas/Credit` proves how the credit moves through structs, enums, locals and
dictionary libfuncs; it is the ledger's third account (`Layout.cred`).

`Annot.soundC` (in `Refine/Calls`) extends this to `function_call`: a run from a function's entry
(with `ap = fp`) that ends when a `return` executes in the entry's own frame is matched by a
Sierra execution in which every call runs its callee (`Returns.call`), recursion included
(induction on the run length). `ap`-based references survive a call when the callee's `ap` change
is known. The checker instantiates it as `check_sound`.

The [automatic typing checker](../docs/spec/automatic-typing.md) rules out
`IllTyped` on its admitted inputs. The [closed comparison checker](../docs/spec/18-independent-assurance.md)
also validates a proposed memory image and proves execution through RET.
Extending this result to open programs requires constructing compatible
memories across instructions, calls, range checks and other builtins.
The standalone [arithmetic witnesses](../docs/spec/mathematical-operations.md)
address individual operations on a fixed layout.

The [gas path theorem](../docs/spec/gas-model.md) bounds graph charges under
the selected tariff. It leaves the connection to physical resources open.

`lean-toolchain` pins `leanprover/lean4:v4.37.1`.
