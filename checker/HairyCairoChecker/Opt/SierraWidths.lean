import HairyCairoChecker.Opt.SierraInline

/-! # Reconstruct width facts at calls in the original Sierra program

The input must independently pass Sierra typing and lowering. This analysis
validates the shapes and types used to derive facts. Other operations can
consume live variables, but their outputs start with no information. There
is no callee summary. Calls, returns, and all joins check live variables
and known type IDs. Only functions with exclusively forward edges qualify.

A witness is a particular execution of a dup, identified by its original
row. Along any path through one invocation of a forward-only function the
row executes at most once. Witnesses never cross a function boundary.
Retain a fact at a join only when it holds along every incoming path.

The result describes operands, not the meaning of the called function.
A separate check must justify any replacement, its bindings, and the
discharge of its arithmetic guarantees.
-/

namespace HairyCairoChecker.Opt.SierraWidths

open Lean (Json)
open HairyCairoChecker.Opt.SierraInline

private inductive Bound where
  | zero | one | two | bit | unknown
  deriving BEq

private def Bound.isBit : Bound → Bool
  | .zero | .one | .bit => true
  | _ => false

private def Bound.join (x y : Bound) : Bound :=
  if x == y then x else if x.isBit && y.isBit then .bit else .unknown

private structure Fact where
  ty : Option Nat := none
  low : Bound := .unknown
  high : Bound := .unknown
  witness : Option Nat := none

private def typed (ty : Nat) : Fact := { ty := some ty }

private def untyped : Fact := { ty := none }

private def same (x y : Fact) : Bool :=
  x.witness.isSome && x.witness == y.witness && x.ty.isSome && x.ty == y.ty

private abbrev Live := Std.HashMap Nat Fact
private abbrev Sites := Std.HashMap Nat (Bool × Bool × Bool)

private def merge (pc : Nat) (a b : Live) : Except String Live := do
  unless a.size == b.size do throw s!"sierra-widths: live set mismatch at {pc}"
  let mut out := b
  for (id, x) in a.toList do
    let some y := b[id]? | throw s!"sierra-widths: missing live variable at {pc}"
    if x.ty.isSome && y.ty.isSome && x.ty != y.ty then
      throw s!"sierra-widths: conflicting types at {pc}"
    -- Retain a known type only for subsequent consistency checks.
    -- An unmodeled incoming value still erases every bound and witness.
    let joined : Fact := {
      ty := if x.ty.isSome then x.ty else y.ty
      low := x.low.join y.low
      high := x.high.join y.high
      witness := if same x y then x.witness else none
    }
    out := out.insert id joined
  return out

private def consume (pc : Nat) (live : Live) (ids : Array Nat) :
    Except String (Live × Array Fact) := do
  let mut rest := live
  let mut args := #[]
  for id in ids do
    let some v := rest[id]? | throw s!"sierra-widths: missing or consumed argument at {pc}"
    rest := rest.erase id
    args := args.push v
  return (rest, args)

private def expect (args : Array Fact) (types : Array Nat) : Except String Unit := do
  unless args.size == types.size do throw "sierra-widths: wrong argument count"
  for v in args, t in types do
    if v.ty.isSome && v.ty != some t then throw "sierra-widths: wrong argument type"

private structure TypeDef where
  name : String
  args : Array Json

private structure Table where
  types : Std.HashMap Nat TypeDef
  generics : Std.HashMap Nat (Array Json)
  slots : IdMap
  nonzero : IdMap
  rc : Nat
  limb : Nat
  wide : Nat
  mul : Option Nat

private def typeId (j : Json) : Except String Nat := do
  fields j ["Type"]
  identifier (← j.getObjVal? "Type")

-- Upstream's numeric user type for core::integer::u256. A two-field
-- user structure or a matching debug name alone proves nothing.
private def isWide (d : TypeDef) (limb : Nat) : Bool := Id.run do
  if d.name != "Struct" then return false
  let #[u, lo, hi] := d.args | return false
  let .ok () := fields u ["UserType"] | return false
  let .ok id := u.getObjVal? "UserType" | return false
  let .ok () := fields id ["id"] ["debug_name"] | return false
  let .ok digits := id.getObjValAs? (List Nat) "id" | return false
  return digits == [1436093362, 3199161217, 137809529, 1090733744,
                    1992983881, 3635953396, 3091818690, 39726244] &&
    (typeId lo).toOption == some limb && (typeId hi).toOption == some limb

private def table (doc : Json) (p : Program) : Except String (Option Table) := do
  let mut types : Std.HashMap Nat TypeDef := {}
  let mut generics : Std.HashMap Nat (Array Json) := {}
  let mut slots : IdMap := {}
  let mut nonzero : IdMap := {}
  let mut primitives : Std.HashMap String Nat := {}
  let mut structs : Array Nat := #[]
  for decl in ← array doc "type_declarations" do
    let id ← identifier (← decl.getObjVal? "id")
    let long ← decl.getObjVal? "long_id"
    let name ← (← long.getObjVal? "generic_id").getStr?
    let args ← array long "generic_args"
    types := types.insert id ⟨name, args⟩
    if args.isEmpty && !primitives.contains name then primitives := primitives.insert name id
    if name == "Struct" then structs := structs.push id
    if name == "NonZero" || name == "Uninitialized" then
      let #[arg] := args | throw "sierra-widths: malformed type wrapper"
      let inner ← typeId arg
      if name == "NonZero" then
        nonzero := nonzero.insert inner id
      else
        slots := slots.insert inner id
  let some rc := primitives["RangeCheck"]? | return none
  let some limb := primitives["u128"]? | return none
  let some wide := structs.find? (fun id => types[id]?.any (fun d => isWide d limb))
    | return none
  for (_, fn) in p.funcs.toList do
    for ty in fn.types ++ fn.returns do
      unless types.contains ty do throw "sierra-widths: undeclared function type"
  for decl in ← array doc "libfunc_declarations" do
    let id ← identifier (← decl.getObjVal? "id")
    let args ← array (← decl.getObjVal? "long_id") "generic_args"
    generics := generics.insert id args
  return some ⟨types, generics, slots, nonzero, rc, limb, wide, primitives["U128MulGuarantee"]?⟩

private def single (t : Table) (args : Array Json) : Except String Nat := do
  let #[arg] := args | throw "sierra-widths: expected one type argument"
  let id ← typeId arg
  unless t.types.contains id do throw "sierra-widths: undeclared type"
  return id

-- Canonical num-bigint encoding [sign, little-endian u32 digits].
-- No truncation, modular reduction, or conversion via debug strings.
private def literal (j : Json) : Option Bound := do
  let _ ← (fields j ["Value"]).toOption
  let val ← (j.getObjVal? "Value").toOption
  let parts ← val.getArr?.toOption
  let #[sign, limbs] := parts | none
  let s ← sign.getNat?.toOption
  let digits ← limbs.getArr?.toOption
  if s == 0 && digits.isEmpty then return .zero
  guard (s == 1 && !digits.isEmpty && digits.size ≤ 4)
  let ds ← digits.mapM (fun d => d.getNat?.toOption)
  guard (ds.all (fun x => decide (x < 2 ^ 32)) && ds.back? != some 0)
  if ds == #[1] then return .one
  if ds == #[2] then return .two
  return .unknown

private def limbLiteral (t : Table) (id : Nat) : Option Bound := do
  let d ← t.types[id]?
  let #[ty, n] := d.args | none
  guard (d.name == "Const" && (typeId ty).toOption == some t.limb)
  literal n

-- A wide literal may have exactly one NonZero wrapper. Recheck the
-- target of each nested Const, including both little-endian limbs.
private def wideLiteral (t : Table) (id ty : Nat) : Option (Bound × Bound) := do
  let mut inner := id
  if ty != t.wide then
    guard (t.nonzero[t.wide]? == some ty)
    let d ← t.types[id]?
    let #[outer, child] := d.args | none
    guard (d.name == "Const" && (typeId outer).toOption == some ty)
    inner ← (typeId child).toOption
  let d ← t.types[inner]?
  let #[wide, lo, hi] := d.args | none
  guard (d.name == "Const" && (typeId wide).toOption == some t.wide)
  let low ← limbLiteral t (← (typeId lo).toOption)
  let high ← limbLiteral t (← (typeId hi).toOption)
  guard (ty == t.wide || low != .zero || high != .zero)
  return (low, high)

private def immediate (t : Table) (id : Nat) : Except String Fact := do
  let some d := t.types[id]? | throw "sierra-widths: missing constant"
  unless d.name == "Const" do throw "sierra-widths: expected constant type"
  let ty ← typeId (← SierraInline.get d.args 0)
  unless t.types.contains ty do throw "sierra-widths: undeclared constant type"
  if ty == t.limb then
    return { ty := some ty, low := (limbLiteral t id).getD .unknown }
  if let some (low, high) := wideLiteral t id ty then
    return { ty := some ty, low, high }
  return typed ty

private def candidate (p : Program) (t : Table) (op : Decl) : Bool :=
  op.call.any (fun id => p.funcs[id]?.any (fun f => f.types == #[t.rc, t.wide, t.wide]))

-- Mutate only the fallthrough successor. An unrelated copy of an
-- unknown input has no witness and must never acquire a zero bound.
private def testZero (t : Table) (ty : Nat) (row : Row) (edge : Nat)
    (args : Array Fact) (rest : Live) : Except String (Live × Array Fact) := do
  expect args #[ty]
  let #[⟨none, #[]⟩, ⟨some _, #[_]⟩] := row.edges
    | throw "sierra-widths: invalid zero-test branches"
  let some nz := t.nonzero[ty]? | throw "sierra-widths: missing nonzero result type"
  if edge != 0 then return (rest, #[typed nz])
  let tested ← SierraInline.get args 0
  let mut live := rest
  if tested.witness.isSome then
    for (id, v) in rest.toList do
      if same v tested then
        let high := if ty == t.wide then Bound.zero else v.high
        live := live.insert id { v with low := .zero, high }
  return (live, #[])

private def transfer (p : Program) (t : Table) (pc : Nat) (row : Row)
    (op : Decl) (generic : Array Json) (edge count : Nat) (args : Array Fact) (live : Live) :
    Except String (Live × Array Fact) := do
  if let some fid := op.call then
    let some f := p.funcs[fid]? | throw "sierra-widths: missing function"
    let _ ← fallthrough row
    expect args f.types
    return (live, f.returns.map typed)
  match op.name with
  | "store_temp" | "rename" | "store_local" | "dup" =>
    let _ ← fallthrough row
    let ty ← single t generic
    if op.name == "store_local" then
      let some slot := t.slots[ty]? | throw "sierra-widths: missing local slot type"
      expect args #[slot, ty]
    else
      expect args #[ty]
    let some x := args.back? | throw "sierra-widths: missing input"
    let v := { x with ty := some ty }
    if op.name == "dup" then
      let copy := { v with witness := some (v.witness.getD pc) }
      return (live, #[copy, copy])
    return (live, #[v])
  | "const_as_immediate" =>
    let _ ← fallthrough row
    expect args #[]
    let v ← immediate t (← single t generic)
    return (live, #[v])
  | "u128_const" =>
    let _ ← fallthrough row
    expect args #[]
    let #[n] := generic | throw "sierra-widths: expected one u128 constant"
    let some b := literal n | throw "sierra-widths: noncanonical u128 constant"
    return (live, #[{ ty := some t.limb, low := b }])
  | "struct_construct" | "struct_deconstruct" | "struct_snapshot_deconstruct" =>
    let ty ← single t generic
    if ty == t.wide then
      let _ ← fallthrough row
      if op.name == "struct_construct" then
        expect args #[t.limb, t.limb]
        let #[lo, hi] := args | throw "sierra-widths: missing u256 limbs"
        return (live, #[{ ty := some t.wide, low := lo.low, high := hi.low }])
      expect args #[t.wide]
      let #[v] := args | throw "sierra-widths: missing u256"
      return (live, #[{ ty := some t.limb, low := v.low }, { ty := some t.limb, low := v.high }])
    return (live, Array.replicate count untyped)
  | "u128_is_zero" | "u256_is_zero" =>
    unless generic.isEmpty do throw "sierra-widths: unexpected zero-test type arguments"
    let ty := if op.name == "u128_is_zero" then t.limb else t.wide
    testZero t ty row edge args live
  | "u256_safe_divmod" =>
    let _ ← fallthrough row
    unless generic.isEmpty do throw "sierra-widths: unexpected divmod type arguments"
    let some nz := t.nonzero[t.wide]? | throw "sierra-widths: missing nonzero u256"
    let some mul := t.mul | throw "sierra-widths: missing multiplication guarantee"
    expect args #[t.rc, t.wide, nz]
    let #[_, n, d] := args | throw "sierra-widths: missing divmod operands"
    -- For B = 2^128, n < 2*B implies floor(n/2) < B. The
    -- remainder and the guarantee acquire no information.
    let narrow := n.high.isBit && d.low == .two && d.high == .zero
    let q : Fact := { ty := some t.wide, high := if narrow then .zero else .unknown }
    return (live, #[typed t.rc, q, typed t.wide, typed mul])
  | _ => return (live, Array.replicate count untyped)

-- SierraInline.parse has already checked every branch destination,
-- including unreachable rows. A backward edge anywhere in a function
-- invalidates the once-per-path reasoning for its dup witnesses.
private def eligible (p : Program) (t : Table) (f : Fn) : Except String Bool := do
  let mut found := false
  for pc in [f.start:f.stop] do
    let row ← SierraInline.get p.rows pc
    if let some op := row.op then
      if candidate p t op then found := true
      if row.edges.any (fun e => decide (e.target.getD (pc+1) ≤ pc)) then return false
  return found

private def analyzeFunction (p : Program) (t : Table) (f : Fn) (sites : Sites) :
    Except String Sites := do
  unless (← eligible p t f) do return sites
  let mut results := sites
  let mut initial : Live := {}
  for id in f.params, ty in f.types do initial := initial.insert id (typed ty)
  let mut pending : Std.HashMap Nat Live := {}
  pending := pending.insert f.start initial
  for pc in [f.start:f.stop] do
    let some live := pending[pc]? | continue
    pending := pending.erase pc
    let row ← SierraInline.get p.rows pc
    let (rest, args) ← consume pc live row.args
    match row.op with
    | none =>
      expect args f.returns
      unless rest.isEmpty do throw s!"sierra-widths: values left live at return {pc}"
    | some op =>
      let raw ← SierraInline.get p.raw pc
      let inv ← raw.getObjVal? "Invocation"
      let lib ← identifier (← inv.getObjVal? "libfunc_id")
      let some generic := t.generics[lib]? | throw "sierra-widths: missing declaration"
      if op.call.isSome && row.edges.isEmpty then throw "sierra-widths: call with no successor"
      if candidate p t op then
        let #[_, x, y] := args | throw "sierra-widths: missing call arguments"
        expect args #[t.rc, t.wide, t.wide]
        results := results.insert pc (x.high == .zero, y.high == .zero, same x y)
      for k in [:row.edges.size] do
        let edge ← SierraInline.get row.edges k
        let (after, outs) ← transfer p t pc row op generic k edge.results.size args rest
        unless edge.results.size == outs.size do
          throw s!"sierra-widths: wrong result count at {pc}"
        let mut env := after
        for id in edge.results, v in outs do
          if env.contains id then throw s!"sierra-widths: live variable overwritten at {pc}"
          env := env.insert id v
        let dest := edge.target.getD (pc+1)
        if let some previous := pending[dest]? then
          env ← merge dest previous env
        pending := pending.insert dest env
  unless pending.isEmpty do throw "sierra-widths: incomplete forward analysis"
  return results

/-- For each reachable direct call with parameters (RangeCheck, u256, u256),
return (left high limb is zero, right high limb is zero, operands are equal).
A missing row or false flag provides no evidence. Inputs are the original
bare, independently type-checked Sierra program, never the producer's facts. -/
def analyze (doc : Json) : Except String (Std.HashMap Nat (Bool × Bool × Bool)) := do
  let p ← SierraInline.parse doc
  let maybeTable ← table doc p
  let some t := maybeTable | return {}
  let mut sites : Sites := {}
  for (_, f) in p.funcs.toList do
    sites ← analyzeFunction p t f sites
  return sites

end HairyCairoChecker.Opt.SierraWidths
