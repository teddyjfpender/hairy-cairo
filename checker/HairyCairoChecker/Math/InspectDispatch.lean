import HairyCairoSpec.Refine.MathInspect
import HairyCairoChecker.Math.CompositeShape

/-! # Resolving an unboxed match, including exact snapshot results -/

namespace HairyCairoChecker.Math.Inspect

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Math.Inspect
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.MathInspect V1

/-- Resolve the snapshot input and every nominal output independently.
A copyable variant keeps its type, even within a snapshot of a linear enum. -/
private def snapshot (p : V1.Sierra) (s : Composite.Shape) (modern : Bool) : Option Layout := do
  guard (s.kind == "Enum")
  let arms ← s.fields.mapM fun (id,size) => do
    let member ← Composite.shape p id
    let result ← Composite.view p member
    return (result,size)
  return ⟨← Composite.view p s,arms,modern⟩

/-- Restrict to the precisely named unboxed nominal declarations.
The modern spelling names its optional Snapshot directly. An unboxed sum
outside the exact tree uses the layout domain: its arms are opaque slots
with checked widths, and a snapshot input still needs the exact tree. -/
def specialize (p : V1.Sierra) (d : V1.Decl) : Option Layout := do
  let (name,[.ty id]) ← Composite.key d | none
  let s ← Composite.shape p id <|> Composite.opaqueShape p id
  if name == "enum_snapshot_match" then return ← snapshot p s false
  let modern := name == "enum_match_v2"
  guard (modern || name == "enum_match")
  if modern && s.kind == "Snapshot" then
    let [(inner,_)] := s.fields | none
    let l ← snapshot p (← Composite.shape p inner) true
    guard (l.id == id)
    return l
  guard (s.kind == "Enum")
  return ⟨id,s.fields,modern⟩

/-- Actual multi-way table coordinates, before validating every relocation. -/
def choose (ctx : ImplCtx) (modern : Bool) (ws : List Nat) : Impl :=
  if modern then .enumV2 false ws (ctx.code ()).toArray
  else match ws with
    | [] => .enumMatchZero
    | [a] => .enumMatchOne a
    | [a,b] => .enumMatch (max a b) a b
    | sizes =>
      let offsets := (List.range (sizes.length-1)).map fun i => (ctx.code ()).getD (2+2*i) 0
      .enumMatchN (sizes.foldl max 0) sizes offsets

/-- Release and relocation context are checked at the use site. -/
def impl (ctx : ImplCtx) (l : Layout) := choose ctx l.modern l.widths

/-- Unambiguous keys at every table used by the nominal and physical checks. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (lf : Nat) (l : Layout) : Prop :=
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    (p.sizes.map Prod.fst).Nodup ∧ (p.libfuncs.map Prod.fst).Nodup ∧
    (p.libfuncs.lookup lf).bind Composite.key = Composite.key d ∧
    (Composite.key d).bind (fun (n,args) => Composite.unique p.libfuncs n args) = some lf ∧
    specialize p d = some l ∧ Fits l ∧ p.implFor d ctx = some (impl ctx l)

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (lf : Nat) (l : Layout) :
    Decidable (Declared p d ctx lf l) := by unfold Declared; infer_instance

private theorem ordinary (ctx : ImplCtx) (modern : Bool) (ws : List Nat)
    (h : 0 < ws.length) (R : RunContext) :
    let i := choose ctx modern ws
    i.helper = none ∧ i.account = none ∧ i.sem R = relation ws := by
  match ws with
  | [] => contradiction
  | [a] | [a,b] | _::_::_::_ => cases modern <;> exact ⟨rfl,rfl,rfl⟩

variable {l : Layout} {k : Nat} {body : Value}

/-- The selected registry entry uses the same direct relation in all heaps. -/
theorem sem_eq (ctx : ImplCtx) (fit : Fits l) (R : RunContext) :
    (impl ctx l).sem R = relation l.widths := by
  apply (ordinary ctx l.modern l.widths _ R).2.2
  simpa [Layout.widths,Layout.count] using fit.1

/-- Applies to both the actual certified references and the local canonical frame. -/
theorem sound {ctx : ImplCtx} {T : Int} {ins : List RefExpr} {c : Compiled}
    (fit : Fits l) (h : (impl ctx l).build T ins = some c) :
    c.Implements (relation l.widths) ins := by
  have pos : 0 < l.widths.length := by simpa [Layout.widths,Layout.count] using fit.1
  have dir := ordinary ctx l.modern l.widths pos ⟨fun _ => none,0⟩
  have proof := Impl.direct_sound dir.1 dir.2.1 h 0
  change c.ImplementsH (fun H => (impl ctx l).sem ⟨H,0⟩) ins at proof
  simp only [sem_eq ctx fit] at proof
  exact proof

private theorem selected {n : Nat} (many : 2 < n) (bound : n ≤ 127) (hk : k < n) :
    ((List.range n).find? fun j => tag n k == Felt.ofInt (longSelector n j)) = some k := by
  cases h : (List.range n).find? _ with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h) k (List.mem_range.mpr hk)
      (by simp [many_tag many hk]))
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have selected := List.find?_some h
    have eq : tag n k = tag n j := (eq_of_beq selected).trans (many_tag many hj).symm
    have e := congrArg Fin.val eq
    have small : 254 ≤ PRIME := by decide
    rw [tag,tag,Felt.val_ofNat',Felt.val_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Math.Composite.bounded bound hk) small),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Math.Composite.bounded bound hj) small)] at e
    exact congrArg some ((Math.Composite.distinct hk hj).mp e).symm

private theorem many_run (R : RunContext) (fresh : Felt) (ws : List Nat) (tbl : List Int)
    (many : 2 < ws.length) (bound : ws.length ≤ 127) (hk : k < ws.length)
    (size : body.length = ws.foldl max 0) :
    Executable.run R fresh (.enumMatchN (ws.foldl max 0) ws tbl) [tag ws.length k :: body] =
      some (k,[payload ws k body]) := by
  let n := ws.foldl max 0
  let x := tag ws.length k
  have code : Executable.step R fresh (.enumMatchN n ws tbl) [x :: body] =
      (do
        let j ← (List.range ws.length).find? fun j => x == Felt.ofInt (longSelector ws.length j)
        if h : body.length = n ∧ j < ws.length ∧ x = Felt.ofInt (longSelector ws.length j) then
          some ⟨j,[body.drop (n - ws.getD j 0)],
            ⟨x,body,rfl,h.1,j,h.2⟩,⟨x,body,rfl,h.2.1,h.2.2,rfl⟩⟩
        else none) := rfl
  unfold x at code
  rw [Executable.run,code,selected many bound hk]
  simp [n,size,hk,many_tag many hk,payload]

private theorem direct_run (ctx : ImplCtx) (R : RunContext) (fresh : Felt) (modern : Bool)
    (ws : List Nat) (bound : ws.length ≤ 127) (hk : k < ws.length)
    (size : body.length = ws.foldl max 0) :
    Executable.run R fresh (choose ctx modern ws) [tag ws.length k :: body] =
      some (k,[payload ws k body]) := by
  match ws with
  | [] => contradiction
  | [a] =>
    obtain rfl : k = 0 := by simpa using hk
    have len : body.length = a := by simpa using size
    have code : Executable.step R fresh (.enumMatchOne a) [0 :: body] =
        if h : (0 : Felt) = 0 ∧ body.length = a then
          some ⟨0,[body],⟨body,rfl,h.2⟩,⟨rfl,body,rfl,h.2,rfl⟩⟩ else none := rfl
    have one : Executable.run R fresh (.enumMatchOne a) [0 :: body] =
        some (0,[payload [a] 0 body]) := by
      rw [Executable.run,code]
      simp [len,payload]
    cases modern <;> exact one
  | [a,b] =>
    let n := max a b
    let x := tag [a,b].length k
    have len : body.length = n := size.trans (width_two a b)
    have code : Executable.step R fresh (.enumMatch n a b) [x :: body] =
        if h : body.length = n ∧ x = 0 then
          some ⟨0,[body.drop (n-a)],⟨x,body,rfl,h.1,.inl h.2⟩,⟨x,body,rfl,.inl ⟨rfl,h.2,rfl⟩⟩⟩
        else if h : body.length = n ∧ x = 1 then
          some ⟨1,[body.drop (n-b)],⟨x,body,rfl,h.1,.inr h.2⟩,⟨x,body,rfl,.inr ⟨rfl,h.2,rfl⟩⟩⟩
        else none := rfl
    have two : Executable.run R fresh (.enumMatch n a b) [x :: body] =
        some (k,[payload [a,b] k body]) := by
      rw [Executable.run,code]
      have either : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases either with rfl|rfl
      · have e : x = 0 := rfl
        simp [payload,len,e,n]
      · have e : x = 1 := rfl
        simp [payload,len,e,n,show PRIME ≠ 1 by decide]
    cases modern <;> exact two
  | a::b::c::rest =>
    cases modern <;> exact many_run R fresh _ [] (by simp) bound hk size

/-- The actual evaluator returns the mathematical payload on every arm. -/
theorem evaluator (ctx : ImplCtx) (fit : Fits l) (hk : k < l.count)
    (size : body.length = l.capacity) (R : RunContext) (fresh : Felt) :
    Executable.run R fresh (impl ctx l) (input l k body) = some (k,[(answer l k body).output.2]) := by
  have n : l.widths.length = l.count := List.length_map _
  have raw := direct_run ctx R fresh l.modern l.widths (by rw [n]; exact fit.2.1)
    (k := k) (by rw [n]; exact hk) (body := body) size
  rw [n,payload,(member hk).2.1] at raw
  exact raw

end HairyCairoChecker.Math.Inspect
