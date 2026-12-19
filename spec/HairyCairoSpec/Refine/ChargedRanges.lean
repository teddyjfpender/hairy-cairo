import HairyCairoSpec.Refine.AutomaticRules

/-! # Typed half-open Sierra ranges

A raw field residue does not determine ordering by its natural-number
representation. Interpret both endpoints as mathematical integers.
Popping a nonempty range advances the lower endpoint by exactly one,
including the transition from the field's minus one to zero.
-/

namespace HairyCairoSpec.Refine.TypedFlow.RangeKind

open Sierra

variable (k : RangeKind) {x y : Felt} {id : Nat} {v : Value}

/-- Lower bound on either endpoint. -/
def lower : RangeKind → Int
  | .signed16 => -(2^15)
  | .unsigned32 => 0

/-- Exclusive upper bound on either endpoint. -/
def upper : RangeKind → Int
  | .signed16 => 2^15
  | .unsigned32 => 2^32

/-- The complete mathematical domain of a scalar, independent of field order. -/
theorem endpoint (x : Felt) : k.cell.ok x ↔ k.lower ≤ asInt x ∧ asInt x < k.upper := by
  cases k with
  | signed16 => rfl
  | unsigned32 =>
    change x.val < 2 ^ 32 ↔ 0 ≤ asInt x ∧ asInt x < 2^32
    have h := x.isLt
    unfold asInt
    split <;> omega

theorem ordered_iff : (Ty.orderedRange id k).Valid v ↔
    ∃ a b, v = [a,b] ∧ k.lower ≤ asInt a ∧ asInt a ≤ asInt b ∧ asInt b < k.upper := by
  constructor
  · rintro ⟨good,order⟩
    cases good with | @cons _ _ a _ ha rest =>
    cases rest with | @cons _ _ b _ hb stop =>
    cases stop
    exact ⟨a,b,rfl,((k.endpoint a).mp ha).1,order,((k.endpoint b).mp hb).2⟩
  · rintro ⟨a,b,rfl,low,order,high⟩
    exact ⟨.cons ((k.endpoint a).mpr ⟨low,by omega⟩)
      (.cons ((k.endpoint b).mpr ⟨by omega,high⟩) .nil),order⟩

/-- A nonempty well-formed range advances without escaping either endpoint
bound. Signed increment here is an exact integer equation. -/
theorem advance (lo : k.lower ≤ asInt x) (order : asInt x ≤ asInt y)
    (hi : asInt y < k.upper) (ne : x ≠ y) :
    asInt (x+1) = asInt x + 1 ∧ (Ty.orderedRange id k).Valid [x+1,y] := by
  have diff : asInt x ≠ asInt y := fun h => ne (by rw [← ofInt_asInt x,h,ofInt_asInt])
  have bound : -(2^128) ≤ asInt x + 1 ∧ asInt x + 1 < 2^128 := by
    cases k <;> simp only [lower,upper] at * <;> omega
  have step := asInt_ofInt bound.1 bound.2
  rw [Felt.ofInt_succ,ofInt_asInt] at step
  exact ⟨step,(k.ordered_iff).mpr ⟨_,_,rfl,by omega,by omega,hi⟩⟩

/-- Try either order of two independent inputs. Reversed endpoints
produce the empty range at the upper endpoint on the second arm. -/
def create (id : Nat) : Rule (fun _ => intRangeTryNew) where
  inputs := [scalar .rc,scalar k.cell,scalar k.cell]
  outputs := List.replicate 2 [scalar .rc,.orderedRange id k]
  eval vs :=
    let p := part (vs.headD []) 0
    let x := part (vs[1]?.getD []) 0
    let y := part (vs[2]?.getD []) 0
    if asInt x ≤ asInt y then (0,[[p+1],[x,y]]) else (1,[[p+1],[y,y]])
  valid := by
    intro vs typed
    obtain ⟨p,_,rfl,_,rest⟩ := takeCell typed
    obtain ⟨x,_,rfl,hx,rest⟩ := takeCell rest
    obtain ⟨y,_,rfl,hy,rest⟩ := takeCell rest
    cases rest
    obtain ⟨xl,xh⟩ := (k.endpoint x).mp hx
    obtain ⟨yl,yh⟩ := (k.endpoint y).mp hy
    have pre : intRangeTryNew.pre [[p],[x],[y]] := by
      refine ⟨p,x,y,rfl,?_⟩
      cases k <;> simp only [Near,lower,upper] at * <;> omega
    dsimp only [part,List.headD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    split
    · rename_i ok
      exact ⟨[scalar .rc,.orderedRange id k],rfl,.cons (.cons trivial .nil)
        (.cons ((k.ordered_iff).mpr ⟨x,y,rfl,xl,ok,yh⟩) .nil),
        fun _ => ⟨pre,intRangeTryNew_det,p,x,y,rfl,.inl ⟨rfl,ok,rfl⟩⟩⟩
    · rename_i bad
      exact ⟨[scalar .rc,.orderedRange id k],rfl,.cons (.cons trivial .nil)
        (.cons ((k.ordered_iff).mpr ⟨y,y,rfl,yl,Int.le_refl _,yh⟩) .nil),
        fun _ => ⟨pre,intRangeTryNew_det,p,x,y,rfl,.inr ⟨rfl,by omega,rfl⟩⟩⟩

private theorem pop_det : intRangePop.Deterministic := by
  rintro _ _ _ _ _ _ ⟨x,y,rfl,left⟩ ⟨a,b,eq,right⟩
  simp only [List.cons.injEq,and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rcases left with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;>
    rcases right with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- The empty arm has no result variables. Otherwise return the exact
predecessor as the exposed element and a valid strictly shorter range. -/
def pop (id : Nat) : Rule (fun _ => intRangePop) where
  inputs := [.orderedRange id k]
  outputs := [[],[.orderedRange id k,scalar k.cell]]
  eval vs :=
    let x := part (vs.headD []) 0
    let y := part (vs.headD []) 1
    if x = y then (0,[]) else (1,[[x+1,y],[x]])
  valid := by
    intro vs typed
    obtain ⟨v,rfl,ok⟩ := oneValid typed
    obtain ⟨x,y,rfl,low,order,high⟩ := (k.ordered_iff).mp ok
    have pre : intRangePop.pre [[x,y]] := ⟨x,y,rfl⟩
    dsimp only [part,List.headD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    split
    · rename_i eq
      exact ⟨[],rfl,.nil,fun _ => ⟨pre,pop_det,x,y,rfl,.inl ⟨rfl,eq,rfl⟩⟩⟩
    · rename_i ne
      have next := (k.advance (id := id) low order high ne).2
      exact ⟨[.orderedRange id k,scalar k.cell],rfl,.cons next
        (.cons (.cons ((k.endpoint x).mpr ⟨low,by omega⟩) .nil) .nil),
        fun _ => ⟨pre,pop_det,x,y,rfl,.inr ⟨rfl,ne,rfl⟩⟩⟩

end HairyCairoSpec.Refine.TypedFlow.RangeKind
