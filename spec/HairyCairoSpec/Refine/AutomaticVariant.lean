import HairyCairoSpec.Refine.AutomaticRules

/-! # Three-way enum with payloads word, word pair, and unit

Both the legacy jump table and the unboxed v2 operation expose the same
Sierra relation. Every admitted open input is in the image of exactly one
constructor, including its selector and all leading padding cells.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- Characterize the entire ABI domain, independent of any instruction layout. -/
theorem variant_iff {id bits : Nat} {v : Value} : (Ty.variant id bits).Valid v ↔
    (∃ x : Felt, x.val < 2^bits ∧ v = [5,0,x]) ∨
    (∃ x y : Felt, x.val < 2^bits ∧ y.val < 2^bits ∧ v = [3,x,y]) ∨ v = [1,0,0] := by
  constructor
  · rintro ⟨h, ok⟩
    cases h with | @cons _ _ s _ _ h =>
    cases h with | @cons _ _ x _ hx h =>
    cases h with | @cons _ _ y _ hy h =>
    cases h
    change VariantOK s x y at ok
    rcases ok with ⟨rfl,rfl⟩ | rfl | ⟨rfl,rfl,rfl⟩
    · exact .inl ⟨y,hy,rfl⟩
    · exact .inr (.inl ⟨x,y,hx,hy,rfl⟩)
    · exact .inr (.inr rfl)
  · have z : Cell.ok (.word bits) 0 := Nat.two_pow_pos _
    rintro (⟨x,hx,rfl⟩ | ⟨x,y,hx,hy,rfl⟩ | rfl)
    · exact ⟨.cons (by decide) (.cons z (.cons hx .nil)), .inl ⟨rfl,rfl⟩⟩
    · exact ⟨.cons (by decide) (.cons hx (.cons hy .nil)), .inr (.inl rfl)⟩
    · exact ⟨.cons (by decide) (.cons z (.cons z .nil)), .inr (.inr ⟨rfl,rfl,rfl⟩)⟩

/-- Nominal identities are retained on both sides of every operation. -/
structure Variant where
  /-- Declared enum id. -/
  id : Nat
  /-- Declared tuple of two words. -/
  pair : Nat
  /-- Declared unit tuple. -/
  unit : Nat
  /-- Width of each unsigned word. -/
  bits : Nat

namespace Variant

/-- The relational enum domain. -/
def ty (v : Variant) := Ty.variant v.id v.bits

private def pairTy (v : Variant) := Ty.mk (some v.pair) [.word v.bits, .word v.bits]
private def unitTy (v : Variant) := Ty.mk (some v.unit) []

private def first (v : Variant) : Rule (fun _ => enumInit 5 1) :=
  single _ [scalar (.word v.bits)] [v.ty] (fun vs => [5 :: 0 :: vs.headD []])
    (enumInit_det _ _) fun _ h => by
      obtain ⟨x, _, rfl, hx, ht⟩ := takeCell h
      cases ht
      exact ⟨.cons (variant_iff.mpr (.inl ⟨x,hx,rfl⟩)) .nil, ⟨[x],rfl⟩, rfl, [x], rfl, rfl⟩

private def second (v : Variant) : Rule (fun _ => enumInit 3 0) :=
  single _ [v.pairTy] [v.ty] (fun vs => [3 :: vs.headD []]) (enumInit_det _ _)
    fun _ h => by
      obtain ⟨_, rfl, hv⟩ := one h
      cases hv with | @cons _ _ x _ hx ht =>
      cases ht with | @cons _ _ y _ hy ht =>
      cases ht
      exact ⟨.cons (variant_iff.mpr (.inr (.inl ⟨x,y,hx,hy,rfl⟩))) .nil,
        ⟨[x,y],rfl⟩, rfl, [x,y], rfl, rfl⟩

private def third (v : Variant) : Rule (fun _ => enumInit 1 2) :=
  single _ [v.unitTy] [v.ty] (fun _ => [[1,0,0]]) (enumInit_det _ _) fun _ h => by
    obtain ⟨_, rfl, hv⟩ := one h
    cases hv
    exact ⟨.cons (variant_iff.mpr (.inr (.inr rfl))) .nil, ⟨[],rfl⟩, rfl, [], rfl, rfl⟩

/-- Check the declaration index separately from its long selector and padding. -/
def initRule (v : Variant) : Int → (k : Int) → (pad : Nat) →
    Option (Rule (fun _ => enumInit k pad))
  | 0, 5, 1 => some v.first
  | 1, 3, 0 => some v.second
  | 2, 1, 2 => some v.third
  | _, _, _ => none

/-- Exhaustive elimination returns exactly the selected payload type and cells. -/
def choose (v : Variant) : Rule (fun _ => enumMatchN 2 [1,2,0]) where
  inputs := [v.ty]
  outputs := [[scalar (.word v.bits)], [v.pairTy], [v.unitTy]]
  eval vs :=
    let arg := vs.headD []
    if part arg 0 = 5 then (0, [[part arg 2]])
    else if part arg 0 = 3 then (1, [[part arg 1, part arg 2]])
    else (2, [[]])
  valid := by
    intro _ h
    obtain ⟨_, rfl, hv⟩ := oneValid h
    rcases variant_iff.mp hv with ⟨x,hx,rfl⟩ | ⟨x,y,hx,hy,rfl⟩ | rfl
    · exact ⟨[scalar (.word v.bits)], rfl, .cons (.cons hx .nil) .nil, fun _ =>
        ⟨⟨5,[0,x],rfl,rfl,0,by decide,rfl⟩, enumMatchN_det _ _ (by decide),
          5,[0,x],rfl,show 0 < 3 by decide,rfl,rfl⟩⟩
    · exact ⟨[v.pairTy], rfl, .cons (.cons hx (.cons hy .nil)) .nil, fun _ =>
        ⟨⟨3,[x,y],rfl,rfl,1,by decide,rfl⟩, enumMatchN_det _ _ (by decide),
          3,[x,y],rfl,show 1 < 3 by decide,rfl,rfl⟩⟩
    · exact ⟨[v.unitTy], rfl, .cons .nil .nil, fun _ =>
        ⟨⟨1,[0,0],rfl,rfl,2,by decide,rfl⟩, enumMatchN_det _ _ (by decide),
          1,[0,0],rfl,by decide,rfl,rfl⟩⟩

end Variant

end HairyCairoSpec.Refine.TypedFlow
