# 05 Lean specification and checker

## 5.1 Packages

| Package | Directory | Depends on | Produces |
|---------|-----------|------------|----------|
| `HairyCairoSpec` | `spec/` | Lean core and `Std` only | Library: semantics, libfunc implementations and their proofs, soundness theorem |
| `HairyCairoChecker` | `checker/` | `HairyCairoSpec` only | Executable `hc-check`; library of certificate parsers |

Each package has its own `lakefile.toml` and `lean-toolchain`. The toolchain is pinned to
the Lean installed at M0 (`leanprover/lean4:v4.37.1`, from `lean --version`), and bumped
only by ADR. Mathlib is **not** a dependency (ADR 0005): the checker must build fast
and stay small, and the arithmetic we need (finite fields mod the Stark prime, bounded
integers, bit-vectors) is within core Lean and `Std`. If a proof genuinely needs Mathlib,
it goes in a separate, non-trusted `spec-extras/` package that the checker does not
import, and an ADR records why.

## 5.2 Module map: `spec/HairyCairoSpec/`

This is the target map (M1 to M5). As built at M1 the refinement layer is
`Refine/{Implements, Exec, Reference, Glue, Golden}` and `Refine/Libfuncs/*` (one module per
proved libfunc family); `Refine/Annotation` and `Refine/Soundness` (the whole-program
composition) do not exist yet. `decode_encode` and `encode_decode` are proved for every
well-formed instruction (REQ-SND-5). `spec/README.md` lists the modules as they are;
[docs/milestones/M1-status.md](../milestones/M1-status.md) records what is proved.

| Module | Content |
|--------|---------|
| `Felt.lean` | `Felt252 := Fin P` with `P = 2^251 + 17·2^192 + 1`; ring operations; decidable equality. |
| `Casm/Instruction.lean` | CASM instruction AST mirroring `InstructionBody` (8 bodies), operands (`CellRef`, `ResOperand`, `DerefOrImmediate`), `inc_ap`. |
| `Casm/Encoding.lean` | Bit layout from `encoder.rs`; `encode`, `decode`; theorem `decode_encode`. |
| `Casm/Memory.lean` | Write-once partial memory `Addr → Option Felt252`; segments; relocatable values; holes. |
| `Casm/Step.lean` | One VM step: fetch, decode, operand resolution, `res`, assertions, `pc`/`ap`/`fp` update, opcode extensions. Relational (`Step : State → State → Prop`) plus an executable `step?` with `step?_sound`. |
| `Casm/Builtins.lean` | Relational specs of range_check (128-bit), range_check96, pedersen, poseidon, bitwise, ec_op, add_mod, mul_mod, blake. Trusted (02-trust-base §2.4). |
| `Casm/Hints.lean` | Hint AST (all 43 variants: 30 core, 7 deprecated, 2 starknet, 4 external) as **syntax only**. Hints have no semantics in the spec; the VM treats hint-written cells as arbitrary. |
| `Sierra/Program.lean` | `Program`, `TypeDeclaration`, `LibfuncDeclaration`, `Statement`, `Function`, `GenericArg`, mirroring `program.rs`. |
| `Sierra/Types.lean` | Core types (46 families), type info (storable, droppable, duplicatable, zero_sized), sizes (mirrors `cairo-lang-sierra-type-size`). |
| `Sierra/Libfunc.lean` | Signature (`LibfuncSignature`, `BranchSignature`, `OutputVarReferenceInfo`, `SierraApChange`) and the libfunc relation type `Inputs → BranchIdx → Outputs → Prop`. |
| `Sierra/Libfuncs/<Family>.lean` | The relation for every generic libfunc in the family. One file per upstream extension module. |
| `Sierra/Semantics.lean` | Big-step and small-step semantics of Sierra programs over the libfunc relations, including gas accounting. |
| `Core/Syntax.lean`, `Core/Typing.lean` | Core calculus (M5). |
| `Core/Lir.lean` | LIR and its semantics (M4). |
| `Cost/Model.lean` | Cost token types (12, mirroring `CostTokenType`), per-execution resource counts as a function of a trace. |
| `Refine/Annotation.lean` | Statement annotations (refs, ap tracking, frame state, gas wallet) and their meaning as a predicate on VM state. |
| `Refine/Libfuncs/<Family>/<Id>.lean` | The CASM implementation(s) of each libfunc as a Lean function from specialisation to instructions, and the proofs OBL-LF-REFINE, -HINT, -AP, -COST (and -COMPLETE where proved). |
| `Refine/Glue.lean` | Glue rules: calls, returns, store_temp/store_local, branch_align, ap tracking libfuncs, function prologue. |
| `Refine/Soundness.lean` | The theorem of 02-trust-base §2.2, assuming the per-libfunc lemmas and the glue checks. |

## 5.3 Module map: `checker/HairyCairoChecker/`

The v1 checker reads Sierra, CASM and certificates in `SierraCasm/`.
`Registry` derives the proved implementations and their allowed hints.
`Glue` checks the layout, entries, references, stack changes, branch
targets and hint citations described in [04 §4.2](04-certificates.md).
`Shape` checks necessary conditions on unclaimed statements. A partial
certificate still relies on those statements.

For every complete certificate, `SierraCasm/Kernel.lean` independently
checks the proposed annotation against the program. The Lean theorem
`check_sound` establishes `CheckSound` (REQ-SND-1), including calls,
recursion and the [deferred checks](../adr/0013-libfunc-refinements.md).
It proves partial correctness for runs that return, under the memory,
code placement, range-check and typing conditions described in the
[checker guide](../../checker/README.md#soundness). An ill-typed Sierra
execution is an explicit alternative conclusion. The theorem is about
the parsed data. Parsing and canonical serialization are separate concerns.
External operations have [explicit proof scopes](../adr/0018-system-records.md).

The table below describes the target module layout. The current executable
also supports the earlier [certificate envelope](04-certificates.md)
and the type-size interface.

| Module | Content |
|--------|---------|
| `Json.lean` | Canonical JSON reader (rejects non-canonical input). Uses `Lean.Json` parsing plus a canonical re-serialise-and-compare check. |
| `Sierra/Parse.lean` | Sierra JSON (`VersionedProgram`) → `HairyCairoSpec.Sierra.Program`. |
| `Casm/Parse.lean` | CASM bytecode and hint side table → instructions via `Casm.Encoding.decode`. |
| `Cert/SierraCasm.lean` | Certificate parser and the obligation checks OBL-GLUE-*. |
| `Cert/LirSierra.lean` | M4. |
| `Check.lean` | `check : Program → Casm → Cert → Except Rejection Unit` and `theorem check_sound : check p c k = .ok () → Refines p c`. |
| `Main.lean` | `hc-check sierra-casm <program.sierra.json> <program.casm.json> <cert.json>`; exit 0 accept, 1 reject with reason, 2 usage or parse error. |

## 5.4 Axiom and tactic policy

- Forbidden in `spec/` and `checker/`: `sorry`, `admit`, `axiom` declarations,
  `native_decide`, `implemented_by` on anything a theorem depends on, `@[extern]` on
  anything a theorem depends on, `unsafe` definitions.
- Allowed axioms in `#print axioms check_sound`: `propext`, `Classical.choice`,
  `Quot.sound`. `make audit-axioms` (`tools/axiom_audit.lean`, part of `make check`)
  collects the axioms of every theorem and definition in `HairyCairoSpec` and
  `HairyCairoChecker`, rejects `opaque` constants (other than `deriving Repr` printers), and
  fails on anything else.
- The reviewed allowlist of exceptions lives in `tools/lean-allowlist.txt` and is empty
  at M0. Adding an entry requires an ADR.
- `decide` is allowed; `simp` and `omega` are allowed; long-running `decide` on large
  finite domains must be justified in a comment with its measured run time.

## 5.5 Libfunc proof workflow

1. Write the Sierra relation in `Sierra/Libfuncs/<Family>.lean`, citing the upstream
   file and line of the signature (for example
   `cairo-lang-sierra-2.19.6/src/extensions/modules/int/unsigned128.rs`).
2. Write the implementation in `Refine/Libfuncs/<Family>/<Id>.lean`, matching the
   upstream invocation (for example `cairo-lang-sierra-to-casm-2.19.6/src/invocations/int/unsigned128.rs`)
   instruction for instruction. M1 requires byte identity.
3. Prove OBL-LF-REFINE, -HINT, -AP, -COST.
4. Fill `libfuncs/<id>/libfunc.toml` with `lean_module` and set `status = "certified"`.
5. Add the libfunc to the conformance corpus and at least one forgery per obligation.

## 5.6 Relationship to cairo-vm-lean

The read-only `cairo-vm-lean` repositories (Apache-2.0) model the Cairo VM in much
greater depth (AIR, builtins, bootloader). `HairyCairoSpec.Casm` is intentionally a small
VM model sufficient for refinement proofs. Where the two disagree, that is a finding to
investigate, recorded as an issue. A later milestone may prove our `Casm.Step` equivalent
to theirs; that is not on the M1 to M6 path.
