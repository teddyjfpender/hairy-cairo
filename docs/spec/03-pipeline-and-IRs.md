# 03 Pipeline and IRs

Every IR has one owner module per implementation (`hc-core` defines the types in both
`hs/` and `rs/`), a written list of invariants, and a validator that checks them. A
stage's output is validated before the next stage starts; a failed validator is a
compiler bug, reported with the invariant id.

Invariant ids are `INV-<IR>-<n>` and are referenced from tests and certificates.

## 3.1 Cairo AST (hc-front)

The front end (3.1 to 3.3) is specified in detail by [15-front-end](15-front-end.md), which wins
where the two differ.

The parsed and name-resolved surface program. No invariants beyond "parses and resolves
under cairo-lang 2.22.0 rules". With
`--frontend upstream`, the Sierra comes from the oracle instead.

## 3.2 Core

A typed, monomorphic core calculus.

```
Program  ::= { TypeDecl } { FnDecl }
TypeDecl ::= struct T { fields } | enum T { variants } | extern T (Sierra core type)
FnDecl   ::= fn f (params) -> ty implicits [RangeCheck, GasBuiltin, ...] panics? { Expr }
Expr     ::= var | lit | let x = Expr; Expr | call f(args) | extern g(args)
           | construct T(args) | match e { arms } | snapshot e | desnap e
           | box e | unbox e | drop x | dup x
```

| Id | Invariant |
|----|-----------|
| INV-CORE-1 | Closed and monomorphic: no type variables, no trait dispatch remaining. |
| INV-CORE-2 | Well-typed under the Core typing rules (`HairyCairoSpec.Core.Typing`). |
| INV-CORE-3 | Linear: every variable is consumed exactly once, except through explicit `dup` (requires `Copy`) or `drop` (requires `Drop`). |
| INV-CORE-4 | Implicits explicit: every function's implicit parameters are listed and threaded. |
| INV-CORE-5 | Panics explicit: panicking functions return `PanicResult<T>`. |
| INV-CORE-6 | Every `extern` call names a libfunc in the pinned libfunc registry. |

The **Core lint** checks INV-CORE-1 to 6 plus style rules (unused bindings,
redundant `dup`, unreachable arms).

## 3.3 LIR: Lowered IR

Modelled on upstream `cairo-lang-lowering` (`objects.rs`: `Lowered`, `Block`,
`BlockEnd { Return, Panic, Goto, Match }`, `Statement { Const, Call, StructConstruct,
StructDestructure, EnumConstruct, Snapshot, Desnap, IntoBox, Unbox }`) with two
additions: **per-value representations** and **explicit resource tokens**.

```
Lir      ::= { Function }
Function ::= params: [Var], blocks: BlockId ↦ Block, entry: BlockId
Block    ::= stmts: [Stmt], end: Return [Var] | Panic Var | Goto BlockId Remap
                                | Match (Extern call arms | Enum var arms)
Var      ::= id × Type × Repr
Repr     ::= Felt252 | Bounded lo hi | UInt w (w ∈ {8,16,32,64,128})
           | SInt w | U256Limbs | Opaque (any non-numeric type)
```

| Id | Invariant |
|----|-----------|
| INV-LIR-1 | SSA: each variable defined once; every use dominated by its definition. |
| INV-LIR-2 | Every block reachable from the entry; every `Goto` remapping total on the target's inputs. |
| INV-LIR-3 | `Match` arms exhaustive and in libfunc-branch order. |
| INV-LIR-4 | `Repr` consistent with `Type` (`Bounded lo hi` only for integer-valued types, `lo ≤ hi`, interval within the type's range). |
| INV-LIR-5 | A `Bounded` value's interval is justified: produced by a libfunc whose output range is at least as tight, or by an explicit range-check statement. |
| INV-LIR-6 | Resource tokens (RangeCheck, GasBuiltin, other builtins) used linearly. |
| INV-LIR-7 | No `NotSet` block ends (`BlockEnd::NotSet` upstream). |

## 3.4 Sierra

Exactly the upstream format: `Program { type_declarations, libfunc_declarations,
statements, funcs }` (`cairo-lang-sierra-2.22.0/src/program.rs`, line 118), statements
`Invocation | Return`, both the JSON (`VersionedProgram`) and text forms. We never
extend Sierra; anything we need lives in certificates.

| Id | Invariant (all checked upstream by `ProgramRegistry` too) |
|----|-----------|
| INV-SIERRA-1 | Every type and libfunc declaration specialises successfully against the 2.22.0 registry. |
| INV-SIERRA-2 | Every invocation's arguments and branch results match the libfunc signature. |
| INV-SIERRA-3 | Every branch target is a valid statement index; fallthrough targets are the next statement. |
| INV-SIERRA-4 | Variables are linear between statements (consumed once), per the `OutputVarReferenceInfo` rules. |
| INV-SIERRA-5 | Function signatures match their entry statements and every `Return`. |
| INV-SIERRA-6 | ap-change and gas metadata exist and are consistent (upstream `validate_metadata`). |

## 3.5 CASM-IR

A CASM program before encoding, with the information the certificate needs kept
explicit rather than recomputed.

```
CasmIr   ::= { Segment }               -- one per Sierra statement, plus prologues
Segment  ::= origin: StatementIdx | Prologue f | ConstSegment k
             instrs: [Instr]
Instr    ::= body: InstructionBody, inc_ap: Bool, hints: [Hint]
             -- InstructionBody exactly as upstream: AddAp, AssertEq, QM31AssertEq,
             -- Call, Jnz, Jump, Ret, Blake2sCompress
Reloc    ::= (instr index, RelocationKind, target)
```

| Id | Invariant |
|----|-----------|
| INV-CASM-1 | Every operand offset fits in a signed 16-bit field (`CellRef.offset: i16`). |
| INV-CASM-2 | Every relocation resolves to an instruction boundary; no relocation remains after `encode`. |
| INV-CASM-3 | Every hint's output cells are listed with a `constrained-by` reference in the certificate (§4.4). |
| INV-CASM-4 | Each segment's instructions are contiguous and in statement order (matches upstream layout; required for byte identity). |
| INV-CASM-5 | Bytecode size ≤ the configured maximum (`SierraToCasmConfig.max_bytecode_size`). |

## 3.6 CASM bytes

A sequence of field elements, produced by `encode` as in
`cairo-lang-casm-2.22.0/src/encoder.rs` (see [01-compat §1.5](01-compat.md)), followed by
const segments. Invariant INV-BYTES-1: `decode (encode ir) = ir` modulo hints, which
are not part of the bytecode and travel in a side table indexed by pc.

## 3.7 Stage contracts

| Stage | Input invariants assumed | Output invariants guaranteed | Certified from |
|-------|--------------------------|------------------------------|----------------|
| front | none | INV-CORE-* | not certified as a stage. For some programs, [chapter 24](24-source-to-sierra.md) checks the Sierra against the source directly |
| lower | INV-CORE-* | INV-LIR-* | not certified; LIR is validated |
| gen | INV-LIR-* | INV-SIERRA-* | `hc-check lir-sierra` (cert LIR→Sierra) |
| compile | INV-SIERRA-* | INV-CASM-* | `hc-check sierra-casm` (cert Sierra→CASM) |
| encode | INV-CASM-* | INV-BYTES-1 | the checker decodes |
