import HairyCairoSpec.Refine.MathComposite
import HairyCairoSpec.Sierra.TypeInfo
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

/-! ## Layout domain

The exact tree above decomposes every node and requires every node to be
storable and droppable. Packet laws are parametric in the cells, so the
layout domain decomposes only `Struct` and `Enum` nodes, the only nodes
whose members `record` and `inject` read. Every other declared type is an
opaque leaf: its width is the checker's own upstream size table entry and
its permissions are recomputed from the type declarations with upstream's
type rules (`HairyCairoSpec.Sierra.declInfo`). The producer's
`declared_type_info` is only cross-checked: any disagreement, or a type
whose permissions cannot be recomputed, is refused. A decomposed node
recomputes its width and all three permissions from its members and must
agree with both tables. Each operation then checks its own permission at
the root. -/

/-- The type rules read user types, functions and libfuncs alike as `other`.
Upstream needs a user type first in a product or sum and one function in a
coupon, and no such argument anywhere else. -/
def wellKinded (g : String) (args : List Arg) : Bool :=
  let plain := fun a : Arg => match a with | .ty _ | .value _ => true | _ => false
  match g,args with
  | "Struct",.user _ :: rest | "Enum",.user _ :: rest => rest.all plain
  | "Struct",_ | "Enum",_ => false
  | "Coupon",[.fn _] => true
  | "Coupon",_ => false
  | _,args => args.all plain

/-- The declaration of a concrete type, as the type rules read it. A
declaration with a misplaced argument kind has none. -/
def declOf (p : V1.Sierra) (n : Nat) : Option HairyCairoSpec.Sierra.TypeDecl := do
  let d ← p.types.lookup n
  guard (wellKinded d.generic (← d.args.mapM argument))
  return ⟨n, d.generic, d.args.map typeArgOf⟩

/-- Upstream's permissions, recomputed from the declarations alone. Cyclic or
over-budget declarations fail. -/
def infoTree (p : V1.Sierra) : Nat → Nat → Nat → Option HairyCairoSpec.Sierra.TypeInfo
  | 0,_,_ => none
  | depth+1,budget,n => do
    let d ← declOf p n
    guard (0 < budget && d.typeArgs.length ≤ budget)
    let cs ← d.typeArgs.mapM (infoTree p depth (budget / d.typeArgs.length))
    HairyCairoSpec.Sierra.declInfo (declOf p) d cs

/-- Recomputed permissions of one type. -/
def recompute (p : V1.Sierra) (n : Nat) : Option HairyCairoSpec.Sierra.TypeInfo := infoTree p 64 4096 n

private theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ys.length = xs.length ∧ ∀ (k : Nat) (x : α) (y : β), xs[k]? = some x → ys[k]? = some y → f x = some y
  | [],ys,h => by
    simp only [List.mapM_nil] at h
    cases h
    exact ⟨rfl,fun _ _ _ hx => by simp at hx⟩
  | x :: xs,ys,h => by
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y,hy,zs,hzs,rfl⟩ := h
    obtain ⟨len,at_⟩ := mapM_some hzs
    refine ⟨by simp [len],fun k a b ha hb => ?_⟩
    cases k with
    | zero => simp_all
    | succ k => exact at_ k a b (by simpa using ha) (by simpa using hb)

/-- Every recomputed permission set is upstream's, derived from the declarations. -/
theorem infoTree_sound {p : V1.Sierra} :
    ∀ {depth budget n : Nat} {i : HairyCairoSpec.Sierra.TypeInfo}, infoTree p depth budget n = some i →
      HairyCairoSpec.Sierra.HasInfo (declOf p) n i
  | 0,_,_,_,h => by simp [infoTree] at h
  | depth+1,budget,n,i,h => by
    simp only [infoTree,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨d,hd,_,_,cs,hcs,step⟩ := h
    obtain ⟨len,at_⟩ := mapM_some hcs
    exact ⟨hd,len,fun k t c ht hc => infoTree_sound (at_ k t c ht hc),step⟩

/-- Declared flags: storable, droppable, duplicatable, zero-sized. Present only
when they equal the permissions recomputed from the declarations. -/
def permissions (p : V1.Sierra) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  match p.declared.lookup n with
  | some [store,drop,copy,empty] =>
    if recompute p n == some ⟨store,drop,copy,empty⟩ then some (store,drop,copy,empty) else none
  | _ => none

/-- The permissions the layout domain uses are upstream's type info for the
concrete declaration, and the producer declared exactly those. -/
theorem permissions_upstream {p : V1.Sierra} {n : Nat} {store drop copy empty : Bool}
    (h : permissions p n = some (store,drop,copy,empty)) :
    p.declared.lookup n = some [store,drop,copy,empty] ∧
      HairyCairoSpec.Sierra.HasInfo (declOf p) n ⟨store,drop,copy,empty⟩ := by
  unfold permissions at h
  split at h
  next found =>
    split at h
    next same =>
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ⟨found,infoTree_sound (eq_of_beq same)⟩
    next => contradiction
  next => contradiction

/-- Every member grants the selected permission. -/
private def members (p : V1.Sierra) (pick : Bool × Bool × Bool × Bool → Bool) (fields : List Shape) : Bool :=
  fields.all fun f => (permissions p f.slot.1).map pick == some true

/-- Decompose only products and sums. Cyclic or over-budget trees fail. -/
def opaqueTree (p : V1.Sierra) : Nat → Nat → Nat → Option Shape
  | 0,_,_ => none
  | depth+1,budget,n => do
    let (kind,args) ← (p.types.lookup n).bind key
    guard (unique p.types kind args == some n)
    let (_,_,copy,empty) ← permissions p n
    match kind,args with
    | "Struct",.user _ :: fs | "Enum",.user _ :: fs =>
      let ids ← fs.mapM fun a => match a with | .ty n => some n | _ => none
      guard (0 < budget && ids.length ≤ budget)
      let fields ← ids.mapM (opaqueTree p depth (budget / ids.length))
      let (width,joint) ← summarize kind fields
      guard (width ≤ Sierra.maxTypeSize && p.sizes.lookup n == some ⟨width,true⟩)
      guard (permissions p n == some (members p (·.1) fields,members p (·.2.1) fields,joint,width == 0))
      return ⟨(n,width),kind,joint,fields.map Shape.slot⟩
    | _,_ =>
      let layout ← p.sizes.lookup n
      guard (layout.size ≤ Sierra.maxTypeSize && empty == (layout.size == 0))
      return ⟨(n,layout.size),kind,copy,[]⟩

/-- The layout-domain shape, which always names the requested declaration. -/
def opaqueShape (p : V1.Sierra) (id : Nat) : Option Shape :=
  (opaqueTree p 64 4096 id).filter fun s => s.slot.1 == id

theorem opaqueShape_slot {p : V1.Sierra} {id : Nat} {s : Shape} (h : opaqueShape p id = some s) :
    s.slot.1 = id := by
  simp only [opaqueShape,Option.filter_eq_some_iff,beq_iff_eq] at h
  exact h.2

/-- A duplicatable value is its own snapshot. Otherwise the unique declared
snapshot is an opaque duplicatable leaf of the same width. -/
def opaqueView (p : V1.Sierra) (s : Shape) : Option Nat := do
  if s.copy then return s.slot.1
  let n ← unique p.types "Snapshot" [.ty s.slot.1]
  let wrapper ← opaqueShape p n
  guard (wrapper.slot == (n,s.slot.2) && wrapper.copy)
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
def exact (p : V1.Sierra) (d : V1.Decl) : Option Rule := do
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

/-- One operation of the layout domain at a resolved root, with the root's
own declared store, drop and copy permissions. -/
def layoutOp (id : Nat) (s : Shape) (store drop copy : Bool) (view : Option Nat) :
    String → List Arg → Option Rule
  | "store_temp",[] => if store then some (.store s.slot) else none
  | "rename",[] => some (.move .rename s.slot)
  | "drop",[] => if drop then some (.move .drop s.slot) else none
  | "dup",[] => if copy && s.copy then some (.move .dup s.slot) else none
  | "snapshot_take",[] => view.map (.snapshot s.slot)
  | "struct_construct",[] =>
    if s.kind == "Struct" then some (.record .pack ⟨id,s.fields,s.copy⟩) else none
  | "struct_deconstruct",[] =>
    if s.kind == "Struct" then some (.record .unpack ⟨id,s.fields,s.copy⟩) else none
  | "enum_init",[.value i] =>
    if s.kind == "Enum" && 0 ≤ i then
      s.fields[i.toNat]?.map fun field => .inject ⟨id,s.fields.length,i.toNat,s.slot.2-1,field⟩
    else none
  | _,_ => none

/-- The operand type and the remaining generic arguments. -/
def root : List Arg → Option (Nat × List Arg)
  | .ty id :: rest => some (id,rest)
  | _ => none

/-- The layout-domain specialization. Members are opaque except at
products and sums. -/
def layoutRule (p : V1.Sierra) (d : V1.Decl) : Option Rule := do
  let (id,rest) ← root (← d.args.mapM argument)
  let s ← opaqueShape p id
  let (store,drop,copy,_) ← permissions p id
  layoutOp id s store drop copy (if s.copy then none else opaqueView p s) d.generic rest

theorem layoutOp_store {id : Nat} {s : Shape} {store drop copy : Bool} {view : Option Nat}
    {g : String} {rest : List Arg} {t : Slot}
    (h : layoutOp id s store drop copy view g rest = some (.store t)) : store = true ∧ t = s.slot := by
  unfold layoutOp at h
  split at h <;> (try split at h) <;> simp_all

theorem layoutOp_drop {id : Nat} {s : Shape} {store drop copy : Bool} {view : Option Nat}
    {g : String} {rest : List Arg} {t : Slot}
    (h : layoutOp id s store drop copy view g rest = some (.move .drop t)) : drop = true ∧ t = s.slot := by
  unfold layoutOp at h
  split at h <;> (try split at h) <;> simp_all

theorem layoutOp_dup {id : Nat} {s : Shape} {store drop copy : Bool} {view : Option Nat}
    {g : String} {rest : List Arg} {t : Slot}
    (h : layoutOp id s store drop copy view g rest = some (.move .dup t)) : copy = true ∧ t = s.slot := by
  unfold layoutOp at h
  split at h <;> (try split at h) <;> simp_all

/-- The layout domain grants no permission by default. A store, a drop
or a copy is admitted only when the root declaration itself grants it. -/
theorem layoutRule_permitted {p : V1.Sierra} {d : V1.Decl} {r : Rule} (h : layoutRule p d = some r) :
    (∀ s, r = .store s → ∃ x y z, permissions p s.1 = some (true,x,y,z)) ∧
    (∀ s, r = .move .drop s → ∃ x y z, permissions p s.1 = some (x,true,y,z)) ∧
    (∀ s, r = .move .dup s → ∃ x y z, permissions p s.1 = some (x,y,true,z)) := by
  simp only [layoutRule,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨id,rest⟩,_,sh,hs,⟨st,dr,cp,em⟩,hp,h⟩ := h
  have slot := opaqueShape_slot hs
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩ <;> subst ht
  · obtain ⟨rfl,rfl⟩ := layoutOp_store h
    exact ⟨dr,cp,em,by rw [slot]; exact hp⟩
  · obtain ⟨rfl,rfl⟩ := layoutOp_drop h
    exact ⟨st,cp,em,by rw [slot]; exact hp⟩
  · obtain ⟨rfl,rfl⟩ := layoutOp_dup h
    exact ⟨st,dr,em,by rw [slot]; exact hp⟩

/-- Every store, drop or copy the layout domain admits is granted by
upstream's type info, recomputed from the concrete declarations, and not
merely by the producer's declared flags. -/
theorem layoutRule_upstream {p : V1.Sierra} {d : V1.Decl} {r : Rule} (h : layoutRule p d = some r) :
    (∀ s, r = .store s → ∃ i, HairyCairoSpec.Sierra.HasInfo (declOf p) s.1 i ∧ i.storable = true) ∧
    (∀ s, r = .move .drop s → ∃ i, HairyCairoSpec.Sierra.HasInfo (declOf p) s.1 i ∧ i.droppable = true) ∧
    (∀ s, r = .move .dup s → ∃ i, HairyCairoSpec.Sierra.HasInfo (declOf p) s.1 i ∧ i.duplicatable = true) := by
  obtain ⟨st,dr,cp⟩ := layoutRule_permitted h
  refine ⟨fun s hs => ?_,fun s hs => ?_,fun s hs => ?_⟩
  · obtain ⟨x,y,z,hp⟩ := st s hs
    exact ⟨_,(permissions_upstream hp).2,rfl⟩
  · obtain ⟨x,y,z,hp⟩ := dr s hs
    exact ⟨_,(permissions_upstream hp).2,rfl⟩
  · obtain ⟨x,y,z,hp⟩ := cp s hs
    exact ⟨_,(permissions_upstream hp).2,rfl⟩

/-- The exact tree first, then the layout domain. -/
def specialize (p : V1.Sierra) (d : V1.Decl) : Option Rule := exact p d <|> layoutRule p d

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
