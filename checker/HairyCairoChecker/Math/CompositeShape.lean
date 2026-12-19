import HairyCairoSpec.Refine.MathComposite
import HairyCairoChecker.Math.Structural

/-! # Checked nominal layout for packet transport

Reject incomplete and ambiguous declarations. Recompute widths and
permissions for the whole dependency tree. This is a physical signature
for transport only. It does not extend the automatic value domains.
-/

namespace HairyCairoChecker.Math.Composite

open HairyCairoSpec HairyCairoSpec.Math.Composite HairyCairoSpec.Refine V1

/-- Presentation names are ignored, but constructor tags are not. -/
inductive Arg where
  /-- Nominal type argument. -/
  | ty (id : Nat)
  /-- User type identity. -/
  | user (tag : Nat)
  /-- Exact signed integer. -/
  | value (z : Int)
  /-- Callee identity. -/
  | fn (id : Nat)
  deriving DecidableEq, BEq

/-- Reject extra discriminants, redundant high limbs and invalid signs. -/
def argument (j : Lean.Json) : Option Arg := do
  let [(tag,v)] := (← j.getObj?.toOption).toList | none
  if tag == "Value" then return .value (← valueArg j)
  guard ((certFields v "identifier" ["id"] ["debug_name"]).isOk)
  match tag with
  | "Type" => return .ty (← (idOf v).toOption)
  | "UserFunc" => return .fn (← (idOf v).toOption)
  | "UserType" =>
    let n ← (magnitudeOfJson (← (v.getObjVal? "id").toOption)).toOption
    guard (n < 2^256)
    return .user n
  | _ => none

/-- Concrete name and canonical generic arguments, independent of debug names. -/
def key (d : V1.Decl) : Option (String × List Arg) := do
  return (d.generic, ← d.args.mapM argument)

/-- Reject two concrete declarations of the same nominal entity. -/
def unique (table : List (Nat × V1.Decl)) (name : String) (args : List Arg) : Option Nat := do
  let [(n,_)] := table.filter fun (_,d) =>
    d.generic == name && d.args.mapM argument == some args | none
  guard (n < 2^64)
  return n

/-- Width, permissions and ordered immediate children of a storable, droppable type. -/
structure Shape where
  /-- Nominal identity and cell count. -/
  slot : Slot
  /-- Type constructor. -/
  kind : String
  /-- Whether a raw duplicate is allowed. -/
  copy : Bool
  /-- Ordered type IDs and widths, including zero widths. -/
  fields : List Slot
  deriving DecidableEq

private def children (kind : String) (args : List Arg) : Option (List Nat) := do
  match kind,args with
  | "Struct",.user _ :: members | "Enum",.user _ :: members =>
    members.mapM fun a => match a with | .ty n => some n | _ => none
  | "Box",[.ty n] | "Array",[.ty n] | "Snapshot",[.ty n] | "NonZero",[.ty n] => return [n]
  | "BoundedInt",[.value lo,.value hi] =>
    guard (-(PRIME : Int) < lo && lo ≤ hi && hi < PRIME && hi-lo < PRIME)
    return []
  | k,[] =>
    guard (["felt252","bytes31","ContractAddress","ClassHash","u8","u16","u32","u64","u128",
      "i8","i16","i32","i64","i128"].contains k)
    return []
  | _,_ => none

private def summarize (kind : String) (fields : List Shape) : Option (Nat × Bool) := do
  let widths := fields.map (·.slot.2)
  match kind,fields with
  | "Struct",_ => return (widths.sum,fields.all (·.copy))
  | "Enum",_ =>
    guard (0 < fields.length && fields.length ≤ 127)
    return (1 + widths.foldl max 0, fields.all (·.copy))
  | "NonZero",[a] =>
    guard (["felt252","u8","u16","u32","u64","u128"].contains a.kind)
    return (1,true)
  | "Box",[a] =>
    guard (0 < a.slot.2)
    return (1,a.copy)
  | "Array",[a] =>
    guard (0 < a.slot.2)
    return (2,false)
  | "Snapshot",[a] =>
    guard (!a.copy)
    return (a.slot.2,true)
  | _,[] => return (1,true)
  | _,_ => none

/-- Independent tree calculation, cross-checked with both the size table
and explicit properties at every node. Cyclic or over-budget trees fail. -/
def tree (p : V1.Sierra) : Nat → Nat → Nat → Option Shape
  | 0,_,_ => none
  | depth+1,budget,n => do
    let (kind,args) ← (p.types.lookup n).bind key
    guard (unique p.types kind args == some n)
    let ids ← children kind args
    guard (0 < budget && ids.length ≤ budget)
    let fields ← ids.mapM (tree p depth (budget / ids.length))
    let (width,copy) ← summarize kind fields
    guard (width ≤ Sierra.maxTypeSize && p.sizes.lookup n == some ⟨width,true⟩)
    guard (p.declared.lookup n == some [true,true,copy,width == 0])
    return ⟨(n,width),kind,copy,fields.map Shape.slot⟩

/-- Recomputed physical shape. Check table uniqueness separately once per invocation. -/
def shape (p : V1.Sierra) (id : Nat) := tree p 64 4096 id

/-- A proved transport never uses width, drop or copy flags independent
of the concrete declaration. The empty flag agrees with the exact width. -/
theorem flags {p : V1.Sierra} {id : Nat} {s : Shape} (found : shape p id = some s) :
    s.slot.1 = id ∧ p.sizes.lookup id = some ⟨s.slot.2,true⟩ ∧
    p.declared.lookup id = some [true,true,s.copy,s.slot.2 == 0] := by
  rw [shape,show 64 = Nat.succ 63 from rfl,tree] at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨⟨_,_⟩,_,h⟩ := found
  obtain ⟨_,_,_,_,_,_,_,_,⟨width,copy⟩,_,h⟩ := h
  obtain ⟨_,size,_,decl,h⟩ := h
  simp only [guard] at size decl
  split at size <;> try contradiction
  next valid =>
    split at decl <;> try contradiction
    next properties =>
      cases h
      exact ⟨rfl,eq_of_beq (Bool.and_eq_true_iff.mp valid).2,eq_of_beq properties⟩

/-- An ordinary copy is its own snapshot. A linear value must have the
explicit checked snapshot declaration. -/
def view (p : V1.Sierra) (s : Shape) : Option Nat := do
  if s.copy then return s.slot.1
  let n ← unique p.types "Snapshot" [.ty s.slot.1]
  let wrapper ← shape p n
  guard (wrapper.slot == (n,s.slot.2) && wrapper.copy && wrapper.fields == [s.slot])
  return n

/-- All permitted operations, with canonical Sierra generic names and arguments. -/
def name : Rule → String
  | .store _ => "store_temp"
  | .move k _ => Structural.name k
  | .snapshot .. => "snapshot_take"
  | .record .pack _ => "struct_construct"
  | .record .unpack _ => "struct_deconstruct"
  | .record .snapshot _ => "struct_snapshot_deconstruct"
  | .inject _ => "enum_init"

/-- Nominal parameters, including the exact signed variant argument. -/
def args (p : V1.Sierra) : Rule → List Arg
  | .store s | .move _ s | .snapshot s _ => [.ty s.1]
  | .record .snapshot l =>
    match (p.types.lookup l.id).bind key with
    | some ("Snapshot",[.ty base]) => [.ty base]
    | _ => [.ty l.id]
  | .record _ l => [.ty l.id]
  | .inject v => [.ty v.id,.value v.index]

/-- Exact ordinary registry implementation. -/
def impl : Rule → Impl
  | .store _ => .storeTemp
  | .move k _ => Structural.impl k
  | .snapshot .. => .dup
  | .record .pack _ => .structConstruct
  | .record _ l => .structDeconstruct (l.fields.map Prod.snd)
  | .inject v => .enumInit (selector v.count v.index) v.padding

/-- Invert a specialization against all its resolved members and permissions. -/
def specialize (p : V1.Sierra) (d : V1.Decl) : Option Rule := do
  let .ty id :: rest ← d.args.mapM argument | none
  let s ← shape p id
  match d.generic,rest with
  | "store_temp",[] => return .store s.slot
  | "rename",[] => return .move .rename s.slot
  | "drop",[] => return .move .drop s.slot
  | "dup",[] =>
    guard s.copy
    return .move .dup s.slot
  | "snapshot_take",[] => return .snapshot s.slot (← view p s)
  | "struct_construct",[] | "struct_deconstruct",[] | "struct_snapshot_deconstruct",[] =>
    guard (s.kind == "Struct")
    let op := if d.generic == "struct_construct" then Math.Struct.Op.pack
      else if d.generic == "struct_deconstruct" then .unpack else .snapshot
    if op = .snapshot then
      let whole ← view p s
      let views ← s.fields.mapM fun (n,width) => do
        let field ← shape p n
        return (← view p field,width)
      return .record op ⟨whole,views,true⟩
    return .record op ⟨id,s.fields,s.copy⟩
  | "enum_init",[.value i] =>
    guard (s.kind == "Enum" && 0 ≤ i)
    let field ← s.fields[i.toNat]?
    return .inject ⟨id,s.fields.length,i.toNat,s.slot.2-1,field⟩
  | _,_ => none

/-- Require the same normalized declaration and actual implementation at
this exact statement. No ordinary typing or alias assumption is supplied. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (lf : Nat) (r : Rule) : Prop :=
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    (p.sizes.map Prod.fst).Nodup ∧ (p.libfuncs.map Prod.fst).Nodup ∧
    key d = some (name r,args p r) ∧ (p.libfuncs.lookup lf).bind key = some (name r,args p r) ∧
    unique p.libfuncs (name r) (args p r) = some lf ∧ specialize p d = some r ∧
    r.Fits ∧ p.implFor d ctx = some (impl r)

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (lf : Nat) (r : Rule) :
    Decidable (Declared p d ctx lf r) := by
  unfold Declared
  infer_instance

/-- The raw Sierra relation is precisely the one used by the proof. -/
theorem sem_eq (r : Rule) (R : Sierra.RunContext) : (impl r).sem R = MathComposite.sem r := by
  cases r with
  | move op _ | record op _ => cases op <;> rfl
  | _ => rfl

/-- Every implementation uses the actual proved builder, for every relocation. -/
theorem build_eq (r : Rule) (T : Int) : (impl r).build T = MathComposite.build r := by
  cases r with
  | move op _ | record op _ => cases op <;> rfl
  | _ => rfl

end HairyCairoChecker.Math.Composite
