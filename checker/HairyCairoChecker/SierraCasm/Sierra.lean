import HairyCairoChecker.SierraCasm.Json
import HairyCairoChecker.Registry
import HairyCairoSpec.Sierra.TypeSize

/-! # The Sierra program, as the `sierra-casm` checker reads it

A `VersionedProgram` (version 1) as `cairo-lang 2.19.6` writes it: declarations, statements and
functions. Type sizes are upstream's (`HairyCairoSpec.Sierra.typeSizes`), computed once per
program; the registry implementation of each libfunc is re-derived from its declaration here
(`Sierra.implFor`), never read from the certificate. -/

namespace HairyCairoChecker.V1

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (TypeArg TypeDecl TypeSizes typeSizes)

/-- A branch of an invocation: target statement (`none` = fallthrough) and result variables. -/
structure SBranch where
  /-- Target statement. -/
  target : Option Nat
  /-- Result variables. -/
  results : List Nat

/-- A Sierra statement. -/
inductive SStmt where
  /-- `libfunc(args) -> branches`. -/
  | invoke (libfunc : Nat) (args : List Nat) (branches : List SBranch)
  /-- `return(args)`. -/
  | ret (args : List Nat)
  deriving Inhabited

/-- A declaration: generic id and generic arguments. -/
structure Decl where
  /-- Generic id, for example `u128_overflowing_add` or `Enum`. -/
  generic : String
  /-- Generic arguments as JSON (`{"Type": …}`, `{"Value": …}`, `{"UserFunc": …}`, …). -/
  args : List Json

/-- A Sierra function. -/
structure SFunc where
  /-- Function id. -/
  id : Nat
  /-- Entry statement. -/
  entry : Nat
  /-- Parameters: variable and type. -/
  params : List (Nat × Nat)
  /-- Return types. -/
  rets : List Nat

/-- A parsed Sierra program. -/
structure Sierra where
  /-- Types by id. -/
  types : List (Nat × Decl)
  /-- Libfuncs by id. -/
  libfuncs : List (Nat × Decl)
  /-- Statements in order. -/
  stmts : Array SStmt
  /-- Functions. -/
  funcs : List SFunc
  /-- Upstream's type sizes. -/
  sizes : TypeSizes
  /-- Selected by the verifier only. Never taken from input JSON or a certificate. -/
  compactProducts : Bool := false
  /-- Opt-in checking of the off-chain singleton division lowering. -/
  compactDivisions : Bool := false

/-- `{"id": n, …}`. -/
def idOf (j : Json) : Except String Nat := do
  let n ← j.getObjValAs? Nat "id"
  unless n < 2^64 do throw "OBL-SIERRA-FORMAT: identifier outside u64"
  return n

/-- The type a `{"Type": {"id": …}}` argument names. -/
def typeArg (j : Json) : Option Nat := do
  let t ← (j.getObjVal? "Type").toOption
  (idOf t).toOption

/-- The value a `{"Value": …}` argument holds. -/
def valueArg (j : Json) : Option Int := do
  let v ← (j.getObjVal? "Value").toOption
  (bigIntOfJson v).toOption

/-- Calls have whole-program semantics, outside the local libfunc registry. -/
def Decl.calls (d : Decl) : Bool :=
  ["function_call", "coupon_call", "dummy_function_call"].contains d.generic

private def userFunctionArg (j : Json) : Option Nat :=
  ((j.getObjVal? "UserFunc").bind idOf).toOption

/-- Check the encoded type IDs and arities, including zero-sized parameters.
Estimation calls in general need not describe a runnable target. -/
private def matchesSignature (args : List Json) (types : List Nat) : Option (List Json) := do
  let n :: rest := args | none
  guard (valueArg n == some (Int.ofNat types.length))
  guard ((rest.take types.length).mapM typeArg == some types)
  return rest.drop types.length

/-- Resolve the actual function. A coupon belongs to this function and a
dummy call can only be claimed when both signatures coincide exactly. -/
def calleeFrom (p : Sierra) (get : Nat → Option SFunc) (decl : Decl) : Option SFunc := do
  guard decl.calls
  let user :: args := decl.args | none
  let fid ← userFunctionArg user
  let f ← get fid
  match decl.generic, args with
  | "function_call", [] => return f
  | "coupon_call", [] =>
    guard (p.types.any fun (_, ty) =>
      ty.generic == "Coupon" && ty.args.mapM userFunctionArg == some [fid])
    return f
  | "dummy_function_call", flag :: types =>
    let _ ← valueArg flag
    let returns ← matchesSignature types (f.params.map (·.2))
    let [] ← matchesSignature returns f.rets | none
    return f
  | _, _ => none

/-- The kernel resolves calls from the original declarations directly. -/
def calleeOf (p : Sierra) (decl : Decl) : Option SFunc :=
  calleeFrom p (fun fid => p.funcs.find? (·.id == fid)) decl

/-- A generic argument, as far as type sizes need it. -/
def typeArgOf (j : Json) : TypeArg :=
  match typeArg j, valueArg j with
  | some t, _ => .type t
  | none, some v => .value v
  | none, none => .other

/-- A declaration entry. -/
def declOfJson (j : Json) : Except String (Nat × Decl) := do
  let id ← idOf (← j.getObjVal? "id")
  let long ← j.getObjVal? "long_id"
  let args ← getList long "generic_args"
  for arg in args do
    let [(tag,v)] := (← arg.getObj?).toList | throw "OBL-SIERRA-FORMAT: ambiguous argument"
    match tag with
    | "Value" =>
      let _ ← (bigIntOfJson v).mapError fun e => s!"OBL-SIERRA-FORMAT: {e}"
    | "UserType" =>
      let _ ← (magnitudeOfJson (← v.getObjVal? "id")).mapError fun e => s!"OBL-SIERRA-FORMAT: {e}"
    | "Type" | "UserFunc" | "Libfunc" =>
      let _ ← idOf v
    | _ => throw "OBL-SIERRA-FORMAT: unknown argument"
  pure (id, ⟨← long.getObjValAs? String "generic_id", args⟩)

/-- A statement. -/
def stmtOfJson (j : Json) : Except String SStmt := do
  if let .ok r := j.getObjVal? "Return" then
    certFields j "Sierra return" ["Return"]
    return .ret (← (← r.getArr?).toList.mapM idOf)
  certFields j "Sierra statement" ["Invocation"]
  let inv ← j.getObjVal? "Invocation"
  let lf ← idOf (← inv.getObjVal? "libfunc_id")
  let args ← (← getList inv "args").mapM idOf
  let branches ← (← getList inv "branches").mapM fun b => do
    let t ← b.getObjVal? "target"
    let target ← match t.getStr? with
      | .ok "Fallthrough" => pure none
      | _ => do
        certFields t "branch target" ["Statement"]
        pure (some (← t.getObjValAs? Nat "Statement"))
    pure (⟨target, ← (← getList b "results").mapM idOf⟩ : SBranch)
  return .invoke lf args branches

/-- A function. -/
def funcOfJson (j : Json) : Except String SFunc := do
  let id ← idOf (← j.getObjVal? "id")
  let entry ← j.getObjValAs? Nat "entry_point"
  let params ← (← getList j "params").mapM fun p => do
    pure (← idOf (← p.getObjVal? "id"), ← idOf (← p.getObjVal? "ty"))
  let signature ← j.getObjVal? "signature"
  let types ← (← getList signature "param_types").mapM idOf
  unless types == params.map (·.2) do throw s!"function {id}: signature and parameter types differ"
  let rets ← (← getList signature "ret_types").mapM idOf
  pure ⟨id, entry, params, rets⟩

private def integerRange : String → Option (Int × Int)
  | "u8" => some (0, 2 ^ 8)
  | "u16" => some (0, 2 ^ 16)
  | "u32" => some (0, 2 ^ 32)
  | "u64" => some (0, 2 ^ 64)
  | "u128" => some (0, 2 ^ 128)
  | "i8" => some (-(2 ^ 7), 2 ^ 7)
  | "i16" => some (-(2 ^ 15), 2 ^ 15)
  | "i32" => some (-(2 ^ 31), 2 ^ 31)
  | "i64" => some (-(2 ^ 63), 2 ^ 63)
  | "i128" => some (-(2 ^ 127), 2 ^ 127)
  | _ => none

-- Bounds on raw literals do not turn nominal addresses into integer types.
private def literalRange (g : String) : Option (Int × Int) :=
  match g with
  | "ClassHash" | "ContractAddress" | "class_hash" | "contract_address" => some (0, 2 ^ 251)
  | "bytes31" => some (0, 2 ^ 248)
  | _ => integerRange g

private def validLiteral (g : String) (args : List Json) : Bool :=
  match literalRange g with
  | none => true
  | some (lo, hi) =>
    match args.mapM valueArg with
    | some [v] => lo ≤ v && v < hi
    | _ => false

private def validScalarNZ (types : List (Nat × Decl)) (ty : Nat) (args : List Json) : Bool :=
  (do
    let [c] := args | none
    let ⟨"Const", [a, b]⟩ ← types.lookup (← typeArg c) | none
    return (← typeArg a) == ty && Felt.ofInt (← valueArg b) != 0 : Option Bool).getD false

private def checkConstants (types funcs : List (Nat × Decl)) : Except String Unit := do
  let bad := fun g => "OBL-SIERRA-CONST: " ++ (if (integerRange g).isSome then "integer " else "")
    ++ "constant outside type range"
  for (_, d) in types do
    let ⟨"Const", a :: args⟩ := d | continue
    let some t := typeArg a >>= fun id => types.lookup id | continue
    unless validLiteral t.generic args do throw (bad t.generic)
    if let ⟨"NonZero", [inner]⟩ := t then
      let some id := typeArg inner | continue
      if let some ⟨"felt252", []⟩ := types.lookup id then
        unless validScalarNZ types id args do throw "OBL-SIERRA-CONST: invalid NonZero felt252 constant"
  for (_, d) in funcs do
    if d.generic.endsWith "_const" then
      let g := (d.generic.dropEnd "_const".length).toString
      unless validLiteral g d.args do throw (bad g)
    if d.generic == "felt252_div_const" then
      let some [v] := d.args.mapM valueArg | throw "OBL-SIERRA-CONST: expected a divisor"
      if Felt.ofInt v == 0 then throw "OBL-SIERRA-CONST: division by the zero constant"

/-- Parses a `VersionedProgram` (version 1). -/
def Sierra.parse (j : Json) : Except String Sierra := do
  let j := (j.getObjVal? "sierra_program").toOption.getD j
  let types ← (← getList j "type_declarations").mapM declOfJson
  let libfuncs ← (← getList j "libfunc_declarations").mapM declOfJson
  checkConstants types libfuncs
  pure {
    types
    libfuncs
    stmts := (← (← getList j "statements").mapM stmtOfJson).toArray
    funcs := ← (← getList j "funcs").mapM funcOfJson
    sizes := typeSizes (types.map fun (id, d) => ⟨id, d.generic, d.args.map typeArgOf⟩) }

/-- The size of a type in cells; `none` where upstream gives it none. -/
def Sierra.typeSize (p : Sierra) (ty : Nat) : Option Nat := p.sizes.size? ty

/-- The variant sizes of an enum type. -/
def Sierra.enumVariants (p : Sierra) (ty : Nat) : Option (List Nat) := do
  let d ← p.types.lookup ty
  guard (d.generic == "Enum")
  (d.args.drop 1).mapM fun a => typeArg a >>= p.typeSize

/-- Sierra 1.10 permits exactly one optional Box around one optional Snapshot.
Both snapshots and the original fields have the same sizes. -/
def Sierra.matchV2Sizes (p : Sierra) (d : Decl) : Option (Bool × List Nat) := do
  let [ty] ← d.args.mapM typeArg | none
  let arg ← p.types.lookup ty
  let boxed := arg.generic == "Box"
  let body ← if boxed then do
      let [inner] ← arg.args.mapM typeArg | none
      p.types.lookup inner
    else pure arg
  let decl ← if body.generic == "Snapshot" then do
      let [inner] ← body.args.mapM typeArg | none
      p.types.lookup inner
    else pure body
  guard (decl.generic == "Enum")
  let user :: fields := decl.args | none
  guard (user.getObjVal? "UserType").isOk
  let sizes ← fields.mapM fun a => typeArg a >>= p.typeSize
  guard (sizes.length < 2 ^ 30)
  return (boxed, sizes)

/-- The value range `[lo, hi)` of an integer type: signed and unsigned integers and `BoundedInt<lo, hi - 1>`
(upstream `Range::from_type_info`, `cairo-lang-sierra-2.19.6/src/extensions/modules/utils.rs`);
`none` for any other type. -/
def Sierra.rangeOf (p : Sierra) (ty : Nat) : Option (Int × Int) := do
  let d ← p.types.lookup ty
  match d.generic, d.args with
  | g, [] => integerRange g
  | "BoundedInt", [lo, hi] => do pure (← valueArg lo, (← valueArg hi) + 1)
  | _, _ => none

/-- The value of a constant type of one cell: `Const<T, c>`, or `Const<NonZero<T>, Const<T, c>>`
(upstream `const_type.rs`: a `NonZero` constant wraps the constant of its inner type). Returns the
constant's type and value. -/
def Sierra.constValue (p : Sierra) : Nat → Nat → Option (Nat × Int)
  | 0, _ => none
  | fuel + 1, c => do
    let cd ← p.types.lookup c
    guard (cd.generic == "Const")
    let ty ← cd.args.head? >>= typeArg
    match cd.args.drop 1 with
    | [a] =>
      match valueArg a, typeArg a with
      | some v, _ => do
        let td ← p.types.lookup ty
        guard (td.generic != "NonZero" && validLiteral td.generic [a])
        pure (ty, v)
      | none, some inner =>
        let td ← p.types.lookup ty
        guard (td.generic == "NonZero")
        let (actual, v) ← p.constValue fuel inner
        guard (td.args.head?.bind typeArg == some actual && Felt.ofInt v != 0)
        pure (ty, v)
      | none, none => none
    | _ => none

/-- The cells of a constant type, as upstream lays them out (`extract_const_value` in
`cairo-lang-sierra-to-casm-2.19.6/src/invocations/const_type.rs`): `Const<T, c>` for `T` of one
cell is `[c]`; `Const<NonZero<T>, C>` is `C`'s cells; `Const<S, C₀, .., Cₖ>` for a struct `S` is
the members' cells in order. Enum payloads are right-aligned after a selector and zero
padding. The cells must add up to the type's size. -/
def Sierra.constCells (p : Sierra) : Nat → Nat → Option (List Int)
  | 0, _ => none
  | fuel + 1, c => do
    let cd ← p.types.lookup c
    guard (cd.generic == "Const")
    let ty ← cd.args.head? >>= typeArg
    let td ← p.types.lookup ty
    let cells ← match td.generic, cd.args.drop 1 with
      | "NonZero", [a] => do
        let c' ← typeArg a
        let inner ← p.types.lookup c'
        let expected ← td.args.head? >>= typeArg
        guard (inner.args.head?.bind typeArg == some expected)
        let value ← p.constCells fuel c'
        guard (value.any fun n => Felt.ofInt n != 0)
        pure value
      | "EcPoint", [a, b] => do
        let x ← valueArg a
        let y ← valueArg b
        let q := Int.ofNat PRIME
        guard (0 ≤ x && x < q && 0 ≤ y && y < q)
        guard ((x == 0 && y == 0) ||
          (y*y - x*x*x - x - HairyCairoSpec.Sierra.Curve.beta) % q == 0)
        pure [x, y]
      | "Enum", [index, payload] => do
        let sizes ← p.enumVariants ty
        let i ← valueArg index
        guard (0 ≤ i && sizes.length ≤ 127)
        let size ← sizes[i.toNat]?
        let value ← typeArg payload >>= p.constCells fuel
        guard (size == value.length)
        let selector := if sizes.length ≤ 2 then i else HairyCairoSpec.Sierra.longSelector sizes.length i.toNat
        pure (selector :: (List.replicate (sizes.foldl max 0 - size) 0 ++ value))
      | "Struct", args => do
        let parts ← args.mapM fun a => typeArg a >>= p.constCells fuel
        pure parts.flatten
      | _, [a] => do
        let v ← valueArg a
        guard (p.typeSize ty == some 1 && validLiteral td.generic [a])
        pure [v]
      | _, _ => none
    guard (p.typeSize ty == some cells.length)
    pure cells

/-- Cells in a single constant segment and offsets in reverse declaration
order. The last copy of a repeated type determines its offset. -/
structure ConstSegment where
  /-- Payload after the segment's RET. -/
  cells : List Int := []
  /-- Offsets indexed by constant type id. -/
  positions : List (Nat × Nat) := []
  deriving Inhabited

/-- Construct segments from Sierra declarations in their original order.
New segments must be numbered consecutively, starting at zero. -/
def Sierra.constSegments (p : Sierra) : Option (Array ConstSegment) := do
  let mut table := #[]
  for (_, d) in p.libfuncs do
    if d.generic == "const_as_box" then
      let [a, b] := d.args | none
      let ty ← typeArg a
      let id ← valueArg b
      guard (0 ≤ id && id.toNat ≤ table.size)
      let cells ← p.constCells 8 ty
      if id.toNat == table.size then table := table.push {}
      let segment : ConstSegment := table[id.toNat]!
      table := table.set! id.toNat
        ⟨segment.cells ++ cells, (ty, segment.cells.length) :: segment.positions⟩
  pure table

/-- Every segment starts with a return instruction. -/
def ConstSegment.words (s : ConstSegment) : List Int := retInstr.words ++ s.cells

/-- Recognize gate declarations by concrete argument kinds and arity. -/
def Sierra.gate (p : Sierra) (id : Nat) : Option HairyCairoSpec.Sierra.Circuit.Gate := do
  let d ← p.types.lookup id
  match d.generic, d.args with
  | "CircuitInput", [a] =>
    let i ← valueArg a
    guard (0 ≤ i)
    return .input i.toNat
  | "AddModGate", [a, b] => return .add (← typeArg a) (← typeArg b)
  | "SubModGate", [a, b] => return .sub (← typeArg a) (← typeArg b)
  | "MulModGate", [a, b] => return .mul (← typeArg a) (← typeArg b)
  | "InverseGate", [a] => return .inv (← typeArg a)
  | _, _ => none

/-- Reconstruct the graph starting from the actual Tuple user type.
Debug names have no role in specialization. -/
def Sierra.circuitLayout (p : Sierra) (ty : Nat) : Option HairyCairoSpec.Sierra.Circuit.Layout := do
  let d ← p.types.lookup ty
  guard (d.generic == "Circuit")
  let [a] := d.args | none
  let outputs ← p.types.lookup (← typeArg a)
  guard (outputs.generic == "Struct")
  let tag :: gates := outputs.args | none
  let user ← (tag.getObjVal? "UserType").toOption
  let id ← (user.getObjValAs? (List Nat) "id").toOption
  guard (id == [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723])
  HairyCairoSpec.Sierra.Circuit.layout p.gate p.types.length (← gates.mapM typeArg)

/-- Circuit offset tables follow all ordinary constant segments,
in descriptor libfunc declaration order. -/
def Sierra.circuitSegments (p : Sierra) : Option (List (Nat × ConstSegment)) := do
  let mut segments := []
  for (_, d) in p.libfuncs do
    if d.generic == "get_circuit_descriptor" then
      let [arg] := d.args | none
      let id ← typeArg arg
      let l ← p.circuitLayout id
      segments := (id, ⟨l.words, []⟩) :: segments
  return segments.reverse

/-- For repeated types upstream selects the last segment. -/
def Sierra.descriptorOffset (p : Sierra) (ty : Nat) : Option Nat := do
  let mut off := ((← p.constSegments).toList.flatMap ConstSegment.words).length
  let mut start := none
  for (id, seg) in ← p.circuitSegments do
    if id == ty then start := some off
    off := off + seg.words.length
  start

/-! ## Which registry implementation a libfunc has -/

/-- How a generic libfunc maps to the registry, before its generic arguments are read. -/
inductive Family where
  /-- Fixed: the implementation does not depend on the arguments. -/
  | fixed (i : Impl)
  /-- `uN_overflowing_add` (`u128` has its own implementation) with this limit. -/
  | smallAdd (limit : Nat)
  /-- `uN_overflowing_sub` with this limit. -/
  | sub (limit : Nat)
  /-- `felt252_const<c>`. -/
  | feltConst
  /-- `const_as_immediate<Const<T, c>>`. -/
  | constAsImmediate
  /-- `branch_align`: the amount comes from the certificate, pinned by byte equality. -/
  | branchAlign
  /-- `enum_init<E, i>`. -/
  | enumInit
  /-- `enum_match<E>`. -/
  | enumMatch
  /-- Sierra 1.10, optional box and snapshot around the enum. -/
  | enumMatchV2
  /-- `struct_deconstruct<S>`, `struct_snapshot_deconstruct<S>`: member sizes from `S`. -/
  | structDeconstruct (boxed : Bool)
  /-- `alloc_local<T>`: size from `T`, slot from the certificate's output reference. -/
  | allocLocal
  /-- `finalize_locals`: the amount from the code (`ap += k`). -/
  | finalizeLocals
  /-- `redeposit_gas`: the amount from verifier metadata. -/
  | redepositGas
  /-- `withdraw_gas`: the amount from verifier metadata. -/
  | withdrawGas
  /-- `downcast<From, To>`: the ranges from the two types. -/
  | downcast
  /-- `bounded_int_trim_max<T>` (`max = true`) or `_min<T>`: the trimmed value from `T`'s range. -/
  | trim (max : Bool)
  /-- A libfunc on `T` (the first generic argument) whose implementation needs `T`'s size:
  `unbox`, `array_pop_front`, `array_pop_front_consume`, `array_snapshot_pop_front`. -/
  | elemSize (mk : Nat → Impl)
  /-- Four canonical M31 digits, least significant first. -/
  | qmConst
  /-- Binary field operation specialized at a constant right operand. -/
  | feltOpConst (op : CellOp)
  /-- Unspent gas reads the amount from verifier metadata. -/
  | unspentGas
  /-- Nonnegative inputs and a divisor below 2^120. -/
  | boundedDiv
  /-- A guarantee for the inclusive interval [0, 2^32 - 1]. -/
  | verifyU32
  /-- An ABI with no generic parameters. -/
  | noArgs (i : Impl)
  /-- An enum of up to 127 data-free variants. -/
  | indexEnum
  /-- The input type and signed split boundary of a bounded integer. -/
  | constrainInt
  /-- Signed addition and subtraction. The destination affects layout only. -/
  | signedOverflow (minus : Bool) (half : Int)
  /-- An explicit runtime table and verifier prices. -/
  | withdrawGasAll
  /-- The pointer in the runtime trailer. -/
  | getBuiltinCosts
  /-- Frame-relative box. -/
  | localBox
  /-- Boxed constant in a segment after the code. -/
  | staticBox
  /-- Variant sizes from Sierra. Long jump destinations checked against each exit. -/
  | boxedEnum
  /-- Trace with exactly one immediate flag. -/
  | traceFlag
  /-- Test-only host operation with one immediate selector. -/
  | cheatcodeSelector
  /-- A v1 step has two to four pairs. The strict v2 verifier takes one to four. -/
  | limbCount (strict : Bool)
  /-- Reconstruct sizes and offsets from the declared circuit type. -/
  | circuit
  /-- Element width from the first type argument, excluding zero-sized elements. -/
  | positiveSize (f : Nat → Impl)
  /-- An arena or dictionary operation on a one-cell payload. -/
  | unitElem (i : Impl)

/-- The registry's families, by generic libfunc id (`docs/spec/04-certificates.md` §4.2.1). -/
def families : List (String × Family) :=
  [("felt252_add", .fixed (.feltBinOp .add)), ("felt252_sub", .fixed (.feltBinOp .sub)),
   ("felt252_mul", .fixed (.feltBinOp .mul)), ("felt252_const", .feltConst),
   ("const_as_immediate", .constAsImmediate), ("rename", .fixed .rename), ("dup", .fixed .dup),
   ("drop", .fixed .drop), ("store_temp", .fixed .storeTemp), ("jump", .fixed .jump),
   ("branch_align", .branchAlign), ("felt252_is_zero", .fixed .feltIsZero),
   ("u128_overflowing_add", .fixed .u128Add),
   ("u8_overflowing_add", .smallAdd (2 ^ 8)), ("u16_overflowing_add", .smallAdd (2 ^ 16)),
   ("u32_overflowing_add", .smallAdd (2 ^ 32)), ("u64_overflowing_add", .smallAdd (2 ^ 64)),
   ("u8_overflowing_sub", .sub (2 ^ 8)), ("u16_overflowing_sub", .sub (2 ^ 16)),
   ("u32_overflowing_sub", .sub (2 ^ 32)), ("u64_overflowing_sub", .sub (2 ^ 64)),
   ("u128_overflowing_sub", .sub (2 ^ 128)),
   ("u8_eq", .fixed .eq), ("u16_eq", .fixed .eq), ("u32_eq", .fixed .eq), ("u64_eq", .fixed .eq),
   ("u128_eq", .fixed .eq), ("enum_init", .enumInit), ("enum_match", .enumMatch),
   ("enum_match_v2", .enumMatchV2),
   -- `build_identity` and `build_update_ap_tracking`: no code, outputs = inputs.
   ("upcast", .fixed .passthrough), ("unwrap_non_zero", .fixed .passthrough),
   ("bounded_int_wrap_non_zero", .fixed .passthrough),
   ("u8_to_felt252", .fixed .passthrough), ("u16_to_felt252", .fixed .passthrough),
   ("u32_to_felt252", .fixed .passthrough), ("u64_to_felt252", .fixed .passthrough),
   ("u128_to_felt252", .fixed .passthrough), ("i8_to_felt252", .fixed .passthrough),
   ("i16_to_felt252", .fixed .passthrough), ("i32_to_felt252", .fixed .passthrough),
   ("i64_to_felt252", .fixed .passthrough), ("i128_to_felt252", .fixed .passthrough),
   ("bool_to_felt252", .fixed .passthrough), ("bytes31_to_felt252", .fixed .passthrough),
   ("contract_address_to_felt252", .fixed .passthrough),
   ("class_hash_to_felt252", .fixed .passthrough),
   ("storage_address_to_felt252", .fixed .passthrough),
   ("storage_address_from_base", .fixed .passthrough),
   ("into_u96_guarantee", .fixed .passthrough), ("qm31_from_m31", .fixed .passthrough),
   ("box_forward_snapshot", .fixed .passthrough),
   ("nullable_forward_snapshot", .fixed .passthrough),
   ("nullable_from_box", .fixed .passthrough),
   ("squashed_felt252_dict_entries", .fixed .passthrough),
   ("sha256_state_handle_init", .fixed .passthrough),
   ("sha256_state_handle_digest", .fixed .passthrough),
   ("sha512_state_handle_init", .fixed .passthrough),
   ("sha512_state_handle_digest", .fixed .passthrough),
   ("disable_ap_tracking", .fixed .passthrough), ("enable_ap_tracking", .fixed .passthrough),
   ("revoke_ap_tracking", .fixed .revokeAp),
   -- `build_dup`.
   ("snapshot_take", .fixed .dup), ("get_available_gas", .fixed .dup),
   -- `build_is_zero`.
   ("u8_is_zero", .fixed .feltIsZero), ("u16_is_zero", .fixed .feltIsZero),
   ("u32_is_zero", .fixed .feltIsZero), ("u64_is_zero", .fixed .feltIsZero),
   ("u128_is_zero", .fixed .feltIsZero),
   -- Structs, locals, gas.
   ("struct_construct", .fixed .structConstruct), ("struct_deconstruct", .structDeconstruct false),
   ("struct_snapshot_deconstruct", .structDeconstruct false), ("alloc_local", .allocLocal),
   ("store_local", .fixed .storeLocal), ("finalize_locals", .finalizeLocals),
   ("redeposit_gas", .redepositGas), ("withdraw_gas", .withdrawGas),
   -- Arrays.
   ("array_new", .fixed .arrayNew), ("array_append", .fixed .arrayAppend),
   -- Division, wide multiplication, downcasts.
   ("felt252_div", .fixed .feltDiv),
   ("u8_wide_mul", .fixed (.wideMul (2 ^ 8))), ("u16_wide_mul", .fixed (.wideMul (2 ^ 16))),
   ("u32_wide_mul", .fixed (.wideMul (2 ^ 32))), ("u64_wide_mul", .fixed (.wideMul (2 ^ 64))),
   ("downcast", .downcast),
   -- `bounded.rs`: add, sub, mul are `build_felt252_op_with_var`; trims test one value.
   ("bounded_int_add", .fixed (.feltBinOp .add)), ("bounded_int_sub", .fixed (.feltBinOp .sub)),
   ("bounded_int_mul", .fixed (.feltBinOp .mul)),
   ("bounded_int_trim_min", .trim false), ("bounded_int_trim_max", .trim true),
   -- `bounded::build_div_rem`, `KnownSmallRhs` (`N ≤ 64`).
   ("u8_safe_divmod", .fixed (.divmod (2 ^ 8))), ("u16_safe_divmod", .fixed (.divmod (2 ^ 16))),
   ("u32_safe_divmod", .fixed (.divmod (2 ^ 32))), ("u64_safe_divmod", .fixed (.divmod (2 ^ 64))),
   -- Boxes and arrays (the heap, `Sierra.Heap`).
   ("unbox", .elemSize .unbox),
   ("array_pop_front", .elemSize fun n => .arrayPopFront n false),
   ("array_pop_front_consume", .elemSize fun n => .arrayPopFront n true),
   ("array_snapshot_pop_front", .elemSize fun n => .arrayPopFront n false),
   -- Single-cell constants and comparisons share the field representation.
   ("u8_const", .feltConst),
   ("u16_const", .feltConst),
   ("u32_const", .feltConst),
   ("u64_const", .feltConst),
   ("u128_const", .feltConst),
   ("i8_const", .feltConst),
   ("i16_const", .feltConst),
   ("i32_const", .feltConst),
   ("i64_const", .feltConst),
   ("i128_const", .feltConst),
   ("bytes31_const", .feltConst),
   ("class_hash_const", .feltConst),
   ("contract_address_const", .feltConst),
   ("storage_base_address_const", .feltConst),
   ("i8_eq", .fixed .eq),
   ("i16_eq", .fixed .eq),
   ("i32_eq", .fixed .eq),
   ("i64_eq", .fixed .eq),
   ("i128_eq", .fixed .eq),
   ("bounded_int_is_zero", .fixed .feltIsZero),
   ("qm31_is_zero", .fixed .feltIsZero),
   ("match_nullable", .fixed .feltIsZero),
   ("ec_point_zero", .fixed (.constCells [0, 0])),
   ("null", .fixed (.const 0)),
   ("enum_snapshot_match", .enumMatch),
   ("coupon_buy", .fixed (.constCells [])),
   ("coupon_refund", .fixed .drop),
   ("qm31_const", .qmConst),
   ("felt252_add_const", .feltOpConst .add),
   ("felt252_sub_const", .feltOpConst .sub),
   ("felt252_mul_const", .feltOpConst .mul),
   ("felt252_div_const", .feltOpConst .div),
   ("get_unspent_gas", .unspentGas),
   ("array_get", .elemSize .arrayGet),
   ("array_slice", .elemSize .arraySlice),
   ("span_from_tuple", .elemSize .spanFromTuple),
   ("tuple_from_span", .elemSize .tupleFromSpan),
   ("array_snapshot_pop_back", .elemSize .arrayPopBack),
   ("int_range_try_new", .fixed .intRangeTryNew),
   ("int_range_pop_front", .fixed .intRangePop),
   ("gas_reserve_create", .fixed .gasReserveCreate),
   ("ec_neg", .fixed .ecNeg),
   ("ec_neg_nz", .fixed .ecNeg),
   ("ec_point_is_zero", .fixed .ecIsZero),
   ("bool_not_impl", .fixed .boolNot),
   ("unsafe_panic", .fixed .unsafePanic),
   ("bool_and_impl", .fixed (.boolBinary .conj)),
   ("bool_or_impl", .fixed (.boolBinary .disj)),
   ("bool_xor_impl", .fixed (.boolBinary .xor)),
   ("i8_diff", .fixed (.intDiff (2 ^ 8))),
   ("i16_diff", .fixed (.intDiff (2 ^ 16))),
   ("i32_diff", .fixed (.intDiff (2 ^ 32))),
   ("i64_diff", .fixed (.intDiff (2 ^ 64))),
   ("i128_diff", .fixed (.intDiff (2 ^ 128))),
   ("i8_wide_mul", .fixed .intWideMul),
   ("i16_wide_mul", .fixed .intWideMul),
   ("i32_wide_mul", .fixed .intWideMul),
   ("i64_wide_mul", .fixed .intWideMul),
   ("gas_reserve_utilize", .fixed (.feltBinOp .add)),
   ("storage_address_from_base_and_offset", .fixed (.feltBinOp .add)),
   ("ec_point_unwrap", .fixed (.structDeconstruct [1, 1])),
   ("into_box", .elemSize .intoBox),
   ("bitwise", .fixed (.builtin .bitwise)),
   ("u8_bitwise", .fixed (.builtin .bitwise)),
   ("u16_bitwise", .fixed (.builtin .bitwise)),
   ("u32_bitwise", .fixed (.builtin .bitwise)),
   ("u64_bitwise", .fixed (.builtin .bitwise)),
   ("pedersen", .fixed (.builtin .pedersen)),
   ("hades_permutation", .fixed (.builtin .poseidon)),
   ("u8_sqrt", .fixed .uintSqrt),
   ("u16_sqrt", .fixed .uintSqrt),
   ("u32_sqrt", .fixed .uintSqrt),
   ("u64_sqrt", .fixed .uintSqrt),
   ("u128_sqrt", .fixed .uintSqrt),
   ("bounded_int_guarantee_verify", .verifyU32),
   ("bounded_int_div_rem", .boundedDiv),
   ("u128_safe_divmod", .fixed .uint128Divmod),
   ("u128s_from_felt252", .fixed .uint128sFromFelt),
   ("class_hash_try_from_felt252", .fixed (.wideInterval (2 ^ 251))),
   ("contract_address_try_from_felt252", .fixed (.wideInterval (2 ^ 251))),
   ("storage_address_try_from_felt252", .fixed (.wideInterval (2 ^ 251))),
   ("bytes31_try_from_felt252", .fixed (.wideInterval (2 ^ 248))),
   ("u8_try_from_felt252", .fixed (.narrowInterval 0 (2 ^ 8))),
   ("u16_try_from_felt252", .fixed (.narrowInterval 0 (2 ^ 16))),
   ("u32_try_from_felt252", .fixed (.narrowInterval 0 (2 ^ 32))),
   ("u64_try_from_felt252", .fixed (.narrowInterval 0 (2 ^ 64))),
   ("i8_try_from_felt252", .fixed (.narrowInterval (2 ^ 7) (2 ^ 8))),
   ("i16_try_from_felt252", .fixed (.narrowInterval (2 ^ 15) (2 ^ 16))),
   ("i32_try_from_felt252", .fixed (.narrowInterval (2 ^ 31) (2 ^ 32))),
   ("i64_try_from_felt252", .fixed (.narrowInterval (2 ^ 63) (2 ^ 64))),
   ("i128_try_from_felt252", .fixed (.narrowInterval (2 ^ 127) (2 ^ 128))),
   -- System records are proved against the ABI. Interpreting the handler requires SystemCall.Contract.
   ("call_contract_syscall", .noArgs (.syscallFrame ⟨"CallContract", [1, 1, 2], [2]⟩)),
   ("deploy_syscall", .noArgs (.syscallFrame ⟨"Deploy", [1, 1, 2, 1], [1, 2]⟩)),
   ("emit_event_syscall", .noArgs (.syscallFrame ⟨"EmitEvent", [2, 2], []⟩)),
   ("get_block_hash_syscall", .noArgs (.syscallFrame ⟨"GetBlockHash", [1], [1]⟩)),
   ("get_class_hash_at_syscall", .noArgs (.syscallFrame ⟨"GetClassHashAt", [1], [1]⟩)),
   ("get_execution_info_syscall", .noArgs (.syscallFrame ⟨"GetExecutionInfo", [], [1]⟩)),
   ("get_execution_info_v2_syscall", .noArgs (.syscallFrame ⟨"GetExecutionInfo", [], [1]⟩)),
   ("get_execution_info_v3_syscall", .noArgs (.syscallFrame ⟨"GetExecutionInfo", [], [1]⟩)),
   ("keccak_syscall", .noArgs (.syscallFrame ⟨"Keccak", [2], [2]⟩)),
   ("library_call_syscall", .noArgs (.syscallFrame ⟨"LibraryCall", [1, 1, 2], [2]⟩)),
   ("meta_tx_v0_syscall", .noArgs (.syscallFrame ⟨"MetaTxV0", [1, 1, 2, 2], [2]⟩)),
   ("replace_class_syscall", .noArgs (.syscallFrame ⟨"ReplaceClass", [1], []⟩)),
   ("secp256k1_add_syscall", .noArgs (.syscallFrame ⟨"Secp256k1Add", [1, 1], [1]⟩)),
   ("secp256k1_get_point_from_x_syscall", .noArgs (.syscallFrame ⟨"Secp256k1GetPointFromX", [2, 1], [2]⟩)),
   ("secp256k1_get_xy_syscall", .noArgs (.syscallFrame ⟨"Secp256k1GetXy", [1], [2, 2]⟩)),
   ("secp256k1_mul_syscall", .noArgs (.syscallFrame ⟨"Secp256k1Mul", [1, 2], [1]⟩)),
   ("secp256k1_new_syscall", .noArgs (.syscallFrame ⟨"Secp256k1New", [2, 2], [2]⟩)),
   ("secp256r1_add_syscall", .noArgs (.syscallFrame ⟨"Secp256r1Add", [1, 1], [1]⟩)),
   ("secp256r1_get_point_from_x_syscall", .noArgs (.syscallFrame ⟨"Secp256r1GetPointFromX", [2, 1], [2]⟩)),
   ("secp256r1_get_xy_syscall", .noArgs (.syscallFrame ⟨"Secp256r1GetXy", [1], [2, 2]⟩)),
   ("secp256r1_mul_syscall", .noArgs (.syscallFrame ⟨"Secp256r1Mul", [1, 2], [1]⟩)),
   ("secp256r1_new_syscall", .noArgs (.syscallFrame ⟨"Secp256r1New", [2, 2], [2]⟩)),
   ("send_message_to_l1_syscall", .noArgs (.syscallFrame ⟨"SendMessageToL1", [1, 2], []⟩)),
   ("sha256_process_block_syscall", .noArgs (.syscallFrame ⟨"Sha256ProcessBlock", [1, 1], [1]⟩)),
   ("sha512_process_block_syscall", .noArgs (.syscallFrame ⟨"Sha512ProcessBlock", [1, 1], [1]⟩)),
   ("storage_read_syscall", .noArgs (.syscallFrame ⟨"StorageRead", [1, 1], [1]⟩)),
   ("storage_write_syscall", .noArgs (.syscallFrame ⟨"StorageWrite", [1, 1, 1], []⟩)),
   ("u128_mul_guarantee_verify", .noArgs .verifyMul),
   ("u128_guarantee_mul", .noArgs .mulWitness),
   ("enum_from_bounded_int", .indexEnum),
   ("bounded_int_constrain", .constrainInt),
   ("struct_boxed_deconstruct", .structDeconstruct true),
   ("array_snapshot_multi_pop_front", .elemSize (.multiPop false)),
   ("array_snapshot_multi_pop_back", .elemSize (.multiPop true)),
   ("i8_overflowing_add_impl", .signedOverflow false (2 ^ 7)),
   ("i8_overflowing_sub_impl", .signedOverflow true (2 ^ 7)),
   ("i16_overflowing_add_impl", .signedOverflow false (2 ^ 15)),
   ("i16_overflowing_sub_impl", .signedOverflow true (2 ^ 15)),
   ("i32_overflowing_add_impl", .signedOverflow false (2 ^ 31)),
   ("i32_overflowing_sub_impl", .signedOverflow true (2 ^ 31)),
   ("i64_overflowing_add_impl", .signedOverflow false (2 ^ 63)),
   ("i64_overflowing_sub_impl", .signedOverflow true (2 ^ 63)),
   ("i128_overflowing_add_impl", .signedOverflow false (2 ^ 127)),
   ("i128_overflowing_sub_impl", .signedOverflow true (2 ^ 127)),
   ("withdraw_gas_all", .withdrawGasAll),
   ("get_builtin_costs", .getBuiltinCosts),
   ("local_into_box", .localBox),
   ("const_as_box", .staticBox),
   ("u256_is_zero", .noArgs .doubleIsZero),
   ("storage_base_address_from_felt252", .noArgs .storageBase),
   ("enum_boxed_match", .boxedEnum),
   ("u128_byte_reverse", .noArgs .byteReverse),
   ("u256_sqrt", .noArgs .doubleRoot),
   ("u128_to_u32_guarantees", .noArgs .wordWitness),
   ("u256_safe_divmod", .noArgs .doubleDiv),
   ("u512_safe_divmod_by_u256", .noArgs .quadDiv),
   ("felt252_dict_new", .unitElem .dictNew),
   ("felt252_dict_entry_get", .unitElem .dictGet),
   ("felt252_dict_entry_finalize", .unitElem .dictFinalize),
   ("print", .noArgs (.diagnostic .print)),
   ("trace", .traceFlag),
   ("cheatcode", .cheatcodeSelector),
   -- EC point and accumulator operations.
   ("ec_point_try_new_nz", .noArgs .ecTryNew),
   ("ec_state_init", .noArgs .ecInit),
   ("ec_state_add_mul", .noArgs .ecAddMul),
   ("ec_state_add", .noArgs .ecAdd),
   ("ec_state_try_finalize_nz", .noArgs .ecFinalize),
   ("ec_point_from_x_nz", .noArgs .ecFromX),
   -- Circuit comparison and 96-bit range-check obligations.
   ("u96_guarantee_verify", .noArgs .u96Verify),
   ("u96_single_limb_less_than_guarantee_verify", .noArgs .u96Single),
   ("u96_limbs_less_than_guarantee_verify", .limbCount false),
   ("u96_limbs_less_than_guarantee_verify_v2", .limbCount true),
   -- Arithmetic circuit data and descriptor access.
   ("try_into_circuit_modulus", .noArgs .circuitModulus),
   ("init_circuit_data", .circuit),
   ("add_circuit_input", .circuit),
   ("get_circuit_descriptor", .circuit),
   ("get_circuit_output", .circuit),
   ("eval_circuit", .circuit),
   ("circuit_failure_guarantee_verify", .noArgs .circuitFailure),
   ("u256_guarantee_inv_mod_n", .noArgs .inverse),
   ("m31_add", .noArgs (.qmBinary true .add)),
   ("m31_sub", .noArgs (.qmBinary true .sub)),
   ("m31_mul", .noArgs (.qmBinary true .mul)),
   ("m31_div", .noArgs (.qmBinary true .div)),
   ("qm31_add", .noArgs (.qmBinary false .add)),
   ("qm31_sub", .noArgs (.qmBinary false .sub)),
   ("qm31_mul", .noArgs (.qmBinary false .mul)),
   ("qm31_div", .noArgs (.qmBinary false .div)),
   ("qm31_pack", .noArgs .qmPack),
   ("qm31_unpack", .noArgs .qmUnpack),
   ("blake2s_compress", .noArgs (.blake false)),
   ("blake2s_compress_guarantees", .noArgs (.blake false)),
   ("blake2s_finalize", .noArgs (.blake true)),
   ("blake2s_finalize_guarantees", .noArgs (.blake true)),
   ("felt252_dict_squash", .unitElem .dictSquash),
   ("array_len", .positiveSize .arrayLen)]

/-- What an implementation may take from outside the declaration: amounts that only upstream's
metadata knows.

* `align`, `outs` and `code` come from the artifact under check. They fix *layout* only (an `ap`
  amount, a local's frame slot, the size of the locals frame): no `Impl.sem` depends on them
  (`implFor_sem`), so the artifact cannot choose what a statement means through them. Any value
  is sound for the per-statement proofs, and byte equality with the program, or equality with
  the builder's output references, pins it.
* `gas` and `tokens` determine the statement's *meaning* (`withdraw_gas k`,
  `redeposit_gas k`). It never comes from the artifact: it is upstream's gas metadata for the
  statement (`Meta`, an explicit input of the checker), and without it the gas libfuncs are not
  certifiable. -/
structure ImplCtx where
  /-- The certificate's `align` (`branch_align`'s and `finalize_locals`' `ap` amount). -/
  align : Nat
  /-- The certificate's output references, per branch. -/
  outs : List (List RefExpr)
  /-- The program's words from the statement's first word on. Delay the slice until a
  layout-sensitive implementation actually needs it. -/
  code : Unit → List Int
  /-- Upstream's constant gas amount for the statement (`Meta.gas`), when the checker has it. -/
  gas : Option Nat := none
  /-- A nonzero seven-element token usage vector or an empty list for no charge. -/
  tokens : List Nat := []
  /-- Position of the runtime RET relative to the statement. Layout only. -/
  delta : Nat := 0
  /-- Distance to the first constant segment. Layout only. -/
  bodyEnd : Nat := 0

/-- The registry implementation for a libfunc, re-derived from its declaration; amounts only the
metadata knows come from `ctx` (see `ImplCtx`). -/
def Sierra.implFor (p : Sierra) (d : Decl) (ctx : ImplCtx) : Option Impl := do
  let align := ctx.align
  match ← families.lookup d.generic with
  | .fixed i => pure i
  | .smallAdd L => pure (.smallAdd L)
  | .sub L => pure (.sub L)
  | .branchAlign => pure (.branchAlign align)
  | .feltConst =>
    let [v] ← d.args.mapM valueArg | none
    guard (validLiteral (d.generic.dropEnd "_const".length).toString d.args)
    pure (.const v)
  | .constAsImmediate =>
    let c ← d.args.head? >>= typeArg
    -- One cell (`Sierra.constValue`), else the cells of a struct constant (`Sierra.constCells`).
    (do
      let (ty, v) ← p.constValue 2 c
      guard (p.typeSize ty == some 1)
      pure (.const v)) <|>
    (.constCells <$> p.constCells 8 c)
  | .enumInit =>
    let ty ← d.args.head? >>= typeArg
    let idx ← d.args[1]? >>= valueArg
    let sizes ← p.enumVariants ty
    guard (sizes.length ≤ 127 && 0 ≤ idx)
    let size ← sizes[idx.toNat]?
    -- `get_variant_selector`: the index for up to two variants, else the jump into the table.
    let sel := if sizes.length ≤ 2 then idx else HairyCairoSpec.Sierra.longSelector sizes.length idx.toNat
    pure (.enumInit sel (sizes.foldl max 0 - size))
  | .enumMatchV2 =>
    let (boxed, sizes) ← p.matchV2Sizes d
    pure (.enumV2 boxed sizes (ctx.code ()).toArray)
  | .enumMatch =>
    let ty ← d.args.head? >>= typeArg
    match ← p.enumVariants ty with
    | [] =>
      guard (d.generic == "enum_match" && d.args.length == 1)
      let decl ← p.types.lookup ty
      let [user] := decl.args | none
      guard (user.getObjVal? "UserType").isOk
      pure .enumMatchZero
    | [n] => pure (.enumMatchOne n)
    | [s₀, s₁] => pure (.enumMatch (max s₀ s₁) s₀ s₁)
    | sizes =>
      guard (2 < sizes.length && sizes.length ≤ 127)
      -- The table's immediates, read from the code (entry `i` is words `1 + 2 i`, `2 + 2 i`).
      -- They are not trusted: the built code must equal the program's and every exit must reach
      -- its Sierra target (`OBL-GLUE-INSTANCE`, `Annot.ExitTo`).
      let words := ctx.code ()
      let tbl := (List.range (sizes.length - 1)).map fun i => words.getD (2 + 2 * i) 0
      pure (.enumMatchN (sizes.foldl max 0) sizes tbl)
  | .structDeconstruct boxed =>
    let ty ← d.args.head? >>= typeArg
    let sd ← p.types.lookup ty
    guard (sd.generic == "Struct")
    let sizes ← (sd.args.drop 1).mapM fun a => typeArg a >>= p.typeSize
    pure (if boxed then .boxedStruct sizes else .structDeconstruct sizes)
  | .allocLocal =>
    let ty ← d.args.head? >>= typeArg
    let n ← p.typeSize ty
    -- The slot is the first cell's `fp` offset in the certificate's output reference.
    let slot := match ctx.outs with
      | [[.deref ⟨.fp, o⟩ :: _]] => o.toNat
      | _ => 0
    pure (.allocLocal slot n)
  | .finalizeLocals => pure (.finalizeLocals (((ctx.code ())[1]?).getD 0).toNat)
  -- The amounts come from upstream's metadata only (`ImplCtx.gas`), never from the code or the
  -- certificate: the builder then emits the code and output references for that amount, and
  -- byte equality (or reference equality) rejects any other.
  | .redepositGas => do
    let k ← ctx.gas
    if ctx.tokens.isEmpty then pure (.redepositGas k)
    else pure (.pricedRefund false ctx.delta k ctx.tokens)
  | .withdrawGas => do
    let k ← ctx.gas
    if ctx.tokens.isEmpty then pure (.withdrawGas k)
    else pure (.pricedWithdrawal ctx.delta k ctx.tokens)
  | .downcast =>
    let src ← d.args[0]? >>= typeArg
    let dst ← d.args[1]? >>= typeArg
    let (tl, tu) ← p.rangeOf dst
    let fromDecl ← p.types.lookup src
    if fromDecl.generic == "felt252" && fromDecl.args.isEmpty then
      guard (d.args.length == 2 && tl < tu && (tu - tl).toNat < Refine.fieldCastLimit)
      return .fieldDowncast tl tu
    let (fl, fu) ← p.rangeOf src
    if -(2 ^ 128) ≤ fl && fl < tl && tl < tu && 0 < tu && tu < fu && fu ≤ 2 ^ 128 then
      return .downcastBoth tl tu
    if -(2 ^ 128) ≤ fl && fl < 0 && tl == 0 && 0 < fu && fu ≤ tu && tu ≤ 2 ^ 128 then
      return .downcastNonnegative tu
    if d.args.length == 2 && 0 < fl && fl == tl && tl < tu && tu < fu && fu ≤ 2 ^ 128 then
      return .positiveCast fl.toNat fu.toNat tu.toNat
    -- `casts.rs`: a zero-based source and nonpositive target lower bound, and an overflow above (`tu < fu`, or the
    -- same type, which upstream also lowers with the check); `F ≤ 2^128`, `T < 2^128`.
    guard (d.args.length == 2 && fl == 0 && tl ≤ 0 && 0 < tu && fu ≤ 2 ^ 128 && tu < 2 ^ 128 && (tu < fu || src == dst))
    pure (.downcast fu.toNat tu.toNat)
  | .trim max =>
    let ty ← d.args.head? >>= typeArg
    let (lo, hi) ← p.rangeOf ty
    pure (.trim (if max then hi - 1 else lo))
  | .elemSize f =>
    let ty ← d.args.head? >>= typeArg
    f <$> p.typeSize ty
  | .qmConst =>
    let [a, b, c, d] ← d.args.mapM valueArg | none
    guard ([a, b, c, d].all fun v => 0 ≤ v && v < 2 ^ 31 - 1)
    pure (.const (a + 2 ^ 36 * (b + 2 ^ 36 * (c + 2 ^ 36 * d))))
  | .feltOpConst op =>
    let [v] ← d.args.mapM valueArg | none
    guard (decide (op ≠ .div) || Felt.ofInt v != 0)
    pure (.feltOpConst op v)
  | .unspentGas => do
    let k ← ctx.gas
    if ctx.tokens.isEmpty then pure (.unspentGas k)
    else pure (.pricedRefund true ctx.delta k ctx.tokens)
  | .boundedDiv =>
    let [lhs, rhs] ← d.args.mapM typeArg | none
    let (lo, hi) ← p.rangeOf lhs
    let (l, u) ← p.rangeOf rhs
    guard (0 ≤ lo && lo < hi && hi ≤ (PRIME : Int) && 0 ≤ l && l < u && u ≤ 2 ^ 128 + 1)
    let N := hi.toNat
    let D := u.toNat
    let quotient := (N - 1) / max 1 l.toNat + 1
    guard (quotient ≤ 2 ^ 128)
    if p.compactDivisions && 0 < l && u == l + 1 && D ≤ factorLimit then
      return .constantDiv N l.toNat
    if D ≤ factorLimit then return .boundedDiv N D
    if quotient ≤ factorLimit then return .wideDiv N D false quotient
    -- For positive N, ceil(sqrt N) = floor(sqrt(N - 1)) + 1.
    let root := Nat.sqrt (N - 1) + 1
    guard (root ≤ factorLimit)
    pure (.wideDiv N D true root)
  | .verifyU32 =>
    let [lo, hi] ← d.args.mapM valueArg | none
    guard (lo == 0 && hi == 2 ^ 32 - 1)
    pure .verifyU32
  | .noArgs i =>
    guard d.args.isEmpty
    pure (if p.compactProducts && i == .verifyMul then .compactMul else i)
  | .indexEnum =>
    let [ty] ← d.args.mapM typeArg | none
    let sizes ← p.enumVariants ty
    guard (!sizes.isEmpty && sizes.length ≤ 127 && sizes.all (· == 0))
    pure (.indexEnum sizes.length)
  | .constrainInt =>
    let [ty, b] := d.args | none
    let arg ← typeArg ty
    let decl ← p.types.lookup arg
    let inner ← if decl.generic == "NonZero" then do
        let [inner] ← decl.args.mapM typeArg | none
        pure inner
      else pure arg
    let (lo, hi) ← p.rangeOf inner
    let bound ← valueArg b
    guard (-(2 ^ 128) ≤ lo && lo < bound && bound < hi && hi ≤ 2 ^ 128)
    pure (.constrainInt bound)
  | .signedOverflow minus half => do
    guard d.args.isEmpty
    -- The first jump uses T. Glue checks the second destination against
    -- the corresponding Sierra branch, including in partial certificates.
    pure (.signedOverflow minus half (13 + (ctx.code ()).getD 14 0))
  | .withdrawGasAll => do
    guard d.args.isEmpty
    let k ← ctx.gas
    pure (.withdrawGasAll k ctx.tokens)
  | .getBuiltinCosts => do
    guard d.args.isEmpty
    pure (.getBuiltinCosts ctx.delta)
  | .localBox => do
    let ty ← d.args.head? >>= typeArg
    let n ← p.typeSize ty
    guard (0 < n)
    pure (.localBox ctx.delta n)
  | .staticBox => do
    guard (d.args.length == 2)
    let ty ← d.args.head? >>= typeArg
    let id ← d.args[1]? >>= valueArg
    guard (0 ≤ id)
    let table ← p.constSegments
    let segment ← table[id.toNat]?
    let skip ← segment.positions.lookup ty
    let cells ← p.constCells 8 ty
    let offset := ((table.toList.take id.toNat).flatMap ConstSegment.words).length
    pure (.staticBox (ctx.bodyEnd + offset) skip cells)
  | .boxedEnum => do
    let ty ← d.args.head? >>= typeArg
    let sizes ← p.enumVariants ty
    guard (0 < sizes.length && sizes.length ≤ 127)
    let words := ctx.code ()
    let tbl := (List.range (sizes.length - 1)).map fun i => words.getD (3 + 2 * i) 0
    pure (.boxedEnum sizes tbl)
  | .traceFlag => do
    let [n] ← d.args.mapM valueArg | none
    pure (.diagnostic (.trace n))
  | .cheatcodeSelector => do
    let [n] ← d.args.mapM valueArg | none
    pure (.cheatcode n)
  | .limbCount strict => do
    let [n] ← d.args.mapM valueArg | none
    guard ((if strict then 1 else 2) ≤ n && n ≤ 4)
    pure (if strict then .u96All n.toNat else .u96Peel n.toNat)
  | .circuit => do
    let ts ← d.args.mapM typeArg
    let ty ← ts.head?
    let l ← p.circuitLayout ty
    match d.generic, ts with
    | "init_circuit_data", [_] => pure (.circuitInit l)
    | "add_circuit_input", [_] => pure .circuitInput
    | "eval_circuit", [_] => pure (.circuitEval l)
    | "get_circuit_descriptor", [_] =>
      let off ← p.descriptorOffset ty
      pure (.circuitDesc (ctx.bodyEnd + off) l)
    | "get_circuit_output", [_, gate] => pure (.circuitOutput (← l.offset gate))
    | _, _ => none
  | .positiveSize f => do
    let [ty] ← d.args.mapM typeArg | none
    let n ← p.typeSize ty
    guard (0 < n && n < PRIME)
    pure (f n)
  | .unitElem i =>
    let ty ← d.args.head? >>= typeArg
    guard (p.typeSize ty == some 1)
    pure i

/-- **The artifact cannot choose a statement's meaning.** Two contexts that agree on the gas
amount and builtin counts give implementations with the same semantics: `align`, `outs`,
`code` and `delta` only fix layout. -/
theorem Sierra.implFor_sem (p : Sierra) (d : Decl) {ctx ctx' : ImplCtx}
    (h : ctx.gas = ctx'.gas ∧ ctx.tokens = ctx'.tokens) :
    (p.implFor d ctx).map Impl.sem = (p.implFor d ctx').map Impl.sem := by
  unfold Sierra.implFor
  rw [h.1, h.2]
  rcases families.lookup d.generic with _ | fam
  · rfl
  · cases fam <;> first | rfl | simp [Impl.sem, Function.comp_def, Option.map_bind]
    all_goals try simp [apply_ite (Option.map Impl.sem), Impl.sem]
    case circuit =>
      congr 1; funext ts; congr 1; funext ty; congr 1; funext l
      split <;> simp [Impl.sem, Function.comp_def, Option.map_bind]
    -- `enum_match`: the table offsets come from the code, the relation does not use them.
    congr 1; funext x; congr 1; funext sizes
    split
    · rfl
    · simp [Impl.sem]
    · simp [Impl.sem]
    · by_cases hg : 2 < sizes.length ∧ sizes.length ≤ 127 <;> simp [hg, guard, Function.comp_def, Impl.sem]

end HairyCairoChecker.V1
