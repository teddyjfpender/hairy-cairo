import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoSpec.Core.Lir
import Std.Data.HashMap
import Std.Data.HashSet

/-! # The post-placement LIR and its concrete declaration table

Normalize type and operation arguments independently on the two sides.
Sierra uses signed little-endian u32 limbs, LIR uses decimal integers.
Every bound in the LIR is inclusive. Compare it against the half-open
interval computed from the actual Sierra type declaration. -/

namespace HairyCairoChecker.LirSierra

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec.Core

/-- Read an explicitly numbered field. -/
def number (j : Json) (k : String) : Except String Nat := do
  (← j.getObjVal? k).getNat?

/-- Read a sequence of numeric variable or type IDs. -/
def numbers (j : Json) (k : String) : Except String (List Nat) := do
  (← getList j k).mapM Json.getNat?

/-- Fail closed on an out-of-range table lookup. -/
def fetch {α : Type} (xs : Array α) (i : Nat) : Except String α := do
  let some x := xs[i]? | throw s!"LIR: invalid index {i}"
  return x

/-- A concrete argument of a type or operation. -/
inductive Arg where
  /-- Concrete type index. -/
  | ty (id : Nat)
  /-- Signed constant. -/
  | val (n : Int)
  /-- User type hash. -/
  | user (id : Nat)
  /-- Function index. -/
  | fn (id : Nat)
  deriving BEq, Hashable, Inhabited

/-- A concrete type or operation, independent of its declaration number. -/
structure Op where
  /-- Generic name. -/
  name : String
  /-- Arguments in source order. -/
  args : List Arg
  deriving BEq, Hashable, Inhabited

private def lirArg (j : Json) : Except String Arg := do
  let [tag,n] := (← j.getArr?).toList | throw "LIR: expected [kind, value]"
  match ← tag.getStr? with
  | "type" => return .ty (← n.getNat?)
  | "value" => return .val (← n.getInt?)
  | "user" => return .user (← n.getNat?)
  | "function" => return .fn (← n.getNat?)
  | k => throw s!"LIR: unsupported argument {k}"

/-- Decode a LIR long ID. The enclosing object is checked by its caller. -/
def operation (j : Json) : Except String Op := do
  return ⟨← j.getObjValAs? String "name", ← (← getList j "args").mapM lirArg⟩

private def idField (j : Json) : Except String Nat := do
  certFields j "Sierra identifier" ["id","debug_name"]
  let n ← number j "id"
  let label ← j.getObjVal? "debug_name"
  unless n < 2^64 && (label == .null || label.getStr?.isOk) do throw "LIR: invalid Sierra ID"
  return n

private def sierraArg (j : Json) : Except String Arg := do
  let [(tag,v)] := (← j.getObj?).toList | throw "LIR: ambiguous generic argument"
  match tag with
  | "Type" => return .ty (← idField v)
  | "UserFunc" => return .fn (← idField v)
  | "UserType" =>
    certFields v "Sierra user type" ["id","debug_name"]
    let _ ← v.getObjValAs? String "debug_name"
    return .user (← magnitudeOfJson (← v.getObjVal? "id"))
  | "Value" => return .val (← bigIntOfJson v)
  | _ => throw "LIR: unknown Sierra argument"

private def declaration (j : Json) (id typeCount functionCount : Nat) : Except String Op := do
  unless (← idField (← j.getObjVal? "id")) == id do throw "LIR: declaration order"
  let d ← j.getObjVal? "long_id"
  certFields d "Sierra long ID" ["generic_id","generic_args"]
  let name ← d.getObjValAs? String "generic_id"
  let args ← (← getList d "generic_args").mapM sierraArg
  for arg in args do
    match arg with
    | .ty t => unless t < typeCount do throw "LIR: unresolved type"
    | .fn f => unless f < functionCount do throw "LIR: unresolved function"
    | _ => pure ()
  return ⟨name,args⟩

-- Starknet-keccak("core::integer::u256") as encoded in both pinned profiles.
private def u256 : Nat :=
  1071017438933873571052977544980627024045949220019505706267713774331285277618

private def representation (p : Sierra) (i : Nat) (t : Op) (r : Json) :
    Except String Lir.Representation := do
  let kind ← r.getObjValAs? String "kind"
  if let some (lo,hi) := p.rangeOf i then
    certFields r "numeric representation" ["kind","lo","hi"]
    let k := if t.name == "BoundedInt" then "Bounded"
             else if t.name.startsWith "u" then "UInt" else "SInt"
    unless lo < hi && kind == k && (← (← r.getObjVal? "lo").getInt?) == lo &&
        (← (← r.getObjVal? "hi").getInt?) == hi - 1 do throw s!"LIR: invalid interval at type {i}"
    return .bounded ⟨lo,hi - 1⟩
  certFields r "representation" ["kind"]
  if t.name == "felt252" then
    unless t.args.isEmpty && kind == "Felt252" do throw "LIR: malformed field representation"
    return .felt
  if t.name == "Struct" && t.args.head? == some (.user u256) then
    let [.user _,.ty a,.ty b] := t.args | throw "LIR: malformed u256"
    unless a == b && ((p.types.lookup a).map (·.generic)) == some "u128" &&
        kind == "U256Limbs" do throw "LIR: incorrect u256 limbs"
    return .limbs
  unless kind == "Opaque" && !["BoundedInt","u8","u16","u32","u64","u128",
      "i8","i16","i32","i64","i128"].contains t.name do throw "LIR: invalid Opaque layout"
  return .opaqueValue

/-- Type properties used by the linearity and interval checks. -/
structure Concrete where
  /-- Resolved type constructor. -/
  op : Op
  /-- Checked numerical interpretation or opaque layout. -/
  repr : Lir.Representation
  /-- Concrete values of this type may be placed on the stack. -/
  storable : Bool
  /-- Sierra Drop permission. -/
  drop : Bool
  /-- Sierra Copy permission. -/
  copy : Bool
  /-- Sierra zero-sized property. -/
  zero : Bool
  deriving Inhabited

/-- Static declarations against which the lowered operations are resolved. -/
structure Table where
  /-- Concrete type by canonical index. -/
  types : Array Concrete
  /-- Inverse index for types, used e.g. to resolve snapshots. -/
  ids : Std.HashMap Op Nat
  /-- Concrete libfunc by its independently normalized operation. -/
  libs : Std.HashMap Op Nat
  /-- Function signatures. The checker also reconstructs and compares the full table. -/
  functions : Array SFunc

-- Preserve the distinction between the user's Drop/Copy traits and the
-- storage properties of an actual Sierra layout. Child references need
-- not be numerically earlier for fixed-sized wrappers such as Box.
private def layoutFlags (ts : Array Concrete) (d : Concrete) (i : Nat) :
    Except String (List Bool) := do
  let ordinary := [true,true,true,false]
  let linear := [true,false,false,false]
  let affine := [true,true,false,false]
  let phantom := [false,false,false,true]
  let invalid := s!"LIR: unsupported concrete layout {d.op.name} at {i}"
  let prior := fun id => do
    unless id < i do throw "LIR: layout refers to a later size dependency"
    fetch ts id
  match d.op.name,d.op.args with
  | "Struct", .user _ :: members | "Enum", .user _ :: members =>
    let fields ← members.mapM fun x => do
      let .ty id := x | throw invalid
      prior id
    let storable := fields.all (·.storable)
    unless storable || d.op.name == "Struct" do throw invalid
    return [storable,fields.all (·.drop),fields.all (·.copy),
      d.op.name == "Struct" && fields.all (·.zero)]
  | "Snapshot", [.ty u] =>
    let inner ← prior u
    unless inner.storable && !inner.copy do throw invalid
    return [true,true,true,inner.zero]
  | "Uninitialized", [.ty u] =>
    let inner ← prior u
    unless inner.storable do throw invalid
    return [false,true,false,inner.zero]
  | "NonZero", [.ty u] | "Nullable", [.ty u] | "Box", [.ty u] =>
    let inner ← if d.op.name == "NonZero" then prior u else fetch ts u
    unless inner.storable do throw invalid
    return [true,inner.drop,inner.copy,d.op.name == "NonZero" && inner.zero]
  | "Array", [.ty u] | "SquashedFelt252Dict", [.ty u] =>
    let inner ← fetch ts u
    unless inner.storable && !inner.zero do throw invalid
    return [true,inner.drop,false,false]
  | "Felt252Dict", [.ty u] | "Felt252DictEntry", [.ty u] =>
    -- A missing dictionary entry synthesizes a zero cell. Its type
    -- must support this value, and cannot be a linear builtin token.
    let inner ← fetch ts u
    unless inner.storable && inner.drop do throw invalid
    match inner.op.name,inner.op.args with
    | "Enum", [.user _,.ty left,.ty right] =>
      for arm in [left,right] do
        let ⟨"Struct",[.user _]⟩ := (← fetch ts arm).op | throw invalid
    | "Nullable", [.ty _] => pure ()
    | name, [] =>
      unless ["felt252","u8","u16","u32","u64","u128"].contains name do throw invalid
    | _, _ => throw invalid
    return linear
  | "Const", .ty _ :: _ => return [false,false,false,false]
  | "Coupon", [.fn _] => return [true,true,false,true]
  | "IntRange", [.ty u] =>
    let .bounded _ := (← fetch ts u).repr | throw invalid
    return ordinary
  | "BoundedInt", [.val _, .val _] => return ordinary
  | "BoundedIntGuarantee", [.val _, .val _] => return linear
  | "CircuitInput", [.val k] =>
    unless 0 ≤ k do throw invalid
    return phantom
  | "Circuit", [.ty _] | "InverseGate", [.ty _] | "AddModGate", [.ty _, .ty _]
  | "SubModGate", [.ty _, .ty _] | "MulModGate", [.ty _, .ty _] => return phantom
  | "CircuitDescriptor", [.ty u] | "CircuitOutputs", [.ty u]
  | "CircuitInputAccumulator", [.ty u] | "CircuitData", [.ty u]
  | "CircuitPartialOutputs", [.ty u] =>
    let ⟨"Circuit",[.ty _]⟩ := (← fetch ts u).op | throw invalid
    return if ["CircuitDescriptor","CircuitOutputs"].contains d.op.name then ordinary else affine
  | "U96LimbsLtGuarantee", [.val n] =>
    unless 1 ≤ n && n ≤ 4 do throw invalid
    return linear
  | "GasReserve", [] => return affine
  | name, [] =>
    if ["RangeCheck","RangeCheck96","Bitwise","GasBuiltin","System","Pedersen",
        "Poseidon","EcOp","SegmentArena","AddMod","MulMod","U128MulGuarantee",
        "U96Guarantee","CircuitFailureGuarantee"].contains name then return linear
    unless ["felt252","u8","u16","u32","u64","u128","i8","i16","i32","i64","i128",
        "bytes31","BuiltinCosts","EcPoint","EcState","qm31","CircuitModulus",
        "ContractAddress","ClassHash","StorageBaseAddress","StorageAddress",
        "Secp256k1Point","Secp256r1Point","Sha256StateHandle","Sha512StateHandle"].contains name do
      throw invalid
    return ordinary
  | _, _ => throw invalid

private def typeTable (p : Sierra) (source target : Json) :
    Except String (Array Concrete × Std.HashMap Op Nat) := do
  let ts ← getList source "types"
  let ds ← getList target "type_declarations"
  unless ts.length == ds.length do throw "LIR: type declaration count"
  let mut types := #[]
  let mut ids : Std.HashMap Op Nat := {}
  for row in ts, decl in ds, i in [0:ts.length] do
    certFields row "LIR type" ["id","name","args","repr","properties"]
    certFields decl "Sierra type" ["id","long_id","declared_type_info"]
    let op ← declaration decl i ts.length p.funcs.length
    unless (← number row "id") == i && op == (← operation row) && !ids.contains op do
      throw s!"LIR: mismatched or duplicate type {i}"
    let props ← decl.getObjVal? "declared_type_info"
    let keys := ["storable","droppable","duplicatable","zero_sized"]
    certFields props "Sierra type properties" keys
    let flags ← keys.mapM fun k => props.getObjValAs? Bool k
    let [st,dr,cp,z] := flags | throw "LIR: missing type property"
    unless (← (← getList row "properties").mapM Json.getBool?) == flags do
      throw s!"LIR: type properties disagree at {i}"
    let repr ← representation p i op (← row.getObjVal? "repr")
    types := types.push (⟨op,repr,st,dr,cp,z⟩ : Concrete)
    ids := ids.insert op i
  for d in types, i in [0:types.size] do
    unless (← layoutFlags types d i) == [d.storable,d.drop,d.copy,d.zero] do
      throw s!"LIR: invalid concrete properties for {d.op.name} at {i}"
  return (types,ids)

private def checkVar (native : Bool) (j : Json) : Except String Unit := do
  let _ ← idField j
  if native && j.getObjValD "debug_name" != .null then throw "LIR: unexpected variable label"

private def rowShape (j : Json) (native := true) : Except String Unit := do
  if let .ok vs := j.getObjVal? "Return" then
    certFields j "Sierra return" ["Return"]
    for v in ← vs.getArr? do checkVar native v
  else
    certFields j "Sierra statement" ["Invocation"]
    let inv ← j.getObjVal? "Invocation"
    certFields inv "invocation" ["libfunc_id","args","branches"]
    let _ ← idField (← inv.getObjVal? "libfunc_id")
    for v in ← getList inv "args" do checkVar native v
    for b in ← getList inv "branches" do
      certFields b "branch" ["target","results"]
      for v in ← getList b "results" do checkVar native v
      let t ← b.getObjVal? "target"
      unless t == .str "Fallthrough" do
        certFields t "branch target" ["Statement"]
        let _ ← number t "Statement"

private def functionShape (f : Json) (native := true) : Except String Unit := do
  certFields f "Sierra function" ["id","signature","params","entry_point"]
  let _ ← idField (← f.getObjVal? "id")
  let sig ← f.getObjVal? "signature"
  certFields sig "signature" ["param_types","ret_types"]
  for param in ← getList f "params" do
    certFields param "parameter" ["id","ty"]
    checkVar native (← param.getObjVal? "id")
    let _ ← idField (← param.getObjVal? "ty")
  for ty in (← getList sig "param_types") ++ (← getList sig "ret_types") do
    let _ ← idField ty

/-- Shared preflight for both compiler families. Sparse identifiers and variable
labels are allowed. This validates the wire format independently of type inference. -/
def typedShape (target : Json) : Except String Unit := do
  for kind in ["type_declarations", "libfunc_declarations"] do
    for d in ← getList target kind do
      if kind == "type_declarations" then
        certFields d "Sierra type" ["id","long_id","declared_type_info"]
        let flags ← d.getObjVal? "declared_type_info"
        if flags != .null then
          let keys := ["storable","droppable","duplicatable","zero_sized"]
          certFields flags "Sierra type properties" keys
          let _ ← keys.mapM fun k => flags.getObjValAs? Bool k
      else certFields d "Sierra libfunc" ["id","long_id"]
      let _ ← idField (← d.getObjVal? "id")
      let op ← d.getObjVal? "long_id"
      certFields op "Sierra long ID" ["generic_id","generic_args"]
      for a in ← getList op "generic_args" do
        if let .ok l := a.getObjVal? "Libfunc" then
          certFields a "libfunc argument" ["Libfunc"]
          let _ ← idField l
        else
          let _ ← sierraArg a
  for row in ← getList target "statements" do rowShape row false
  for f in ← getList target "funcs" do functionShape f false

/-- Check exact native shapes as well as the ordinary v1 decoder.
In particular, reject ambiguous sums before semantic comparison. -/
def declarations (p : Sierra) (source target : Json) (profile : Upstream) : Except String Table := do
  certFields target "Sierra program" ["version","type_declarations","libfunc_declarations","funcs","statements"]
  unless (← number target "version") == 1 do throw "LIR: expected Sierra version 1"
  let (types,ids) ← typeTable p source target
  let mut libs : Std.HashMap Op Nat := {}
  for d in ← getList target "libfunc_declarations" do
    certFields d "Sierra libfunc" ["id","long_id"]
    let op ← declaration d libs.size types.size p.funcs.length
    if libs.contains op then throw "LIR: duplicate libfunc"
    if profile == .cairo219 && op.name == "enum_match_v2" then throw "LIR: Sierra 1.10 required"
    libs := libs.insert op libs.size
  for row in ← getList target "statements" do rowShape row
  for f in ← getList target "funcs" do functionShape f
  return ⟨types,ids,libs,p.funcs.toArray⟩

/-- Require a registry interpretation after checking concrete types and
literal arguments. Only existence is tested. Layout placeholders are
discarded and actual charges are inputs to the downstream proof. -/
def verifyRegistry (p : Sierra) : Except String Unit := do
  for (_,decl) in p.libfuncs do
    if decl.calls then
      unless (calleeOf p decl).isSome do throw s!"LIR: unresolved call {decl.generic}"
    else
      let sample : ImplCtx := {align := 0, outs := [], code := fun _ => [], gas := some 0}
      unless (p.implFor decl sample).isSome do throw s!"LIR: no registry instance for {decl.generic}"

end HairyCairoChecker.LirSierra
