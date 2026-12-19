import HairyCairoSpec.Refine.AutomaticRules
import HairyCairoSpec.Refine.MathSigned

/-! # Executable typing rules for signed words

A wrapped difference produces an unsigned distance. A wrapped arithmetic
result stays signed. All branches keep their own range-check advance.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open Sierra MathUnsigned

private def checkedPair (bits : Nat) (out : Cell) (sem : LibfuncSem)
    (f : Felt → Felt → Felt → Answer)
    (law : ∀ p x y, (Cell.signed bits).ok x → (Cell.signed bits).ok y →
      Exact sem [[p], [x], [y]] (f p x y) ∧
      ∃ q z, (f p x y).outputs = [[q], [z]] ∧ out.ok z) : Rule (fun _ => sem) where
  inputs := [scalar .rc, scalar (.signed bits), scalar (.signed bits)]
  outputs := List.replicate sem.branches [scalar .rc, scalar out]
  eval vs := fromAnswer (f ((vs[0]?.getD []).headD 0)
    ((vs[1]?.getD []).headD 0) ((vs[2]?.getD []).headD 0))
  valid := by
    intro _ h
    obtain ⟨p, _, rfl, _, ht⟩ := takeCell h
    obtain ⟨x, _, rfl, hx, ht⟩ := takeCell ht
    obtain ⟨y, _, rfl, hy, he⟩ := takeCell ht
    cases he
    obtain ⟨r, q, z, values, hz⟩ := law p x y hx hy
    refine ⟨[scalar .rc, scalar out], ?_, ?_, fun _ => ⟨r.typed, r.det, r.valid⟩⟩
    · change (List.replicate sem.branches _)[(f p x y).branch]? = _
      rw [List.getElem?_replicate, ite_eq_left r.declared]
    · change Typed _ (f p x y).outputs
      rw [values]
      exact .cons (.cons trivial .nil) (.cons (.cons hz .nil) .nil)

/-- Normal, negative overflow and positive overflow all return a signed word. -/
def signedArith (bits : Nat) (minus : Bool) (fit : signedBound bits ≤ 2 ^ 128) :
    Rule (fun _ => signedOverflow minus (signedBound bits)) :=
  checkedPair bits (.signed bits) _ (MathSigned.overflow minus (signedBound bits))
    fun _ _ _ hx hy => ⟨MathSigned.overflow_exact minus hx hy,
      MathSigned.overflow_bounds minus fit hx hy⟩

/-- Comparisons return the nonnegative residue modulo twice the signed bound. -/
def signedDifference (bits : Nat) (twice : ((2 ^ bits : Nat) : Int) = 2 * signedBound bits) :
    Rule (fun _ => intDiff (2 ^ bits)) :=
  checkedPair bits (.word bits) _ (MathSigned.diff (2 ^ bits))
    fun _ _ _ hx hy => ⟨MathSigned.diff_exact twice hx hy, MathSigned.diff_bounds twice hx hy⟩

/-- The product fits strictly inside the double-width signed interval. -/
def signedWide (bits : Nat) (fit : signedBound bits * signedBound bits < signedBound (bits + bits) ∧
    signedBound (bits + bits) ≤ 2 ^ 128) : Rule (fun _ => intWideMul) where
  inputs := [scalar (.signed bits), scalar (.signed bits)]
  outputs := [[scalar (.signed (bits + bits))]]
  eval vs := fromAnswer (MathSigned.wide ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0))
  valid := by
    intro _ h
    obtain ⟨x, _, rfl, hx, ht⟩ := takeCell h
    obtain ⟨y, _, rfl, hy, he⟩ := takeCell ht
    cases he
    have r := MathSigned.wide_exact (x := x) (y := y)
    obtain ⟨z, values, hz⟩ := MathSigned.wide_bounds fit.1 fit.2 hx hy
    refine ⟨_, rfl, ?_, fun _ => ⟨r.typed, r.det, r.valid⟩⟩
    change Typed _ (MathSigned.wide x y).outputs
    rw [values]
    exact .cons (.cons hz .nil) .nil

/-- A failed conversion returns the pointer alone, with no fabricated value. -/
def checkedSigned (bits cost : Nat) (bounds : 2 ^ bits = 2 * 2 ^ (bits - 1) ∧ 2 ^ bits ≤ 2 ^ 128) :
    Rule (fun _ => intoInterval (2 ^ (bits - 1)) (2 ^ bits) cost 3) :=
  checkedUnary .field [[scalar .rc, scalar (.signed bits)], [scalar .rc]] _
    (MathSigned.fromField (2 ^ (bits - 1)) cost)
    (fun _ _ _ => MathSigned.fromField_exact bounds.1 bounds.2) fun p x _ => by
      rcases MathSigned.fromField_bounds (shift := 2 ^ (bits - 1)) (cost := cost) (p := p) (x := x)
        with ⟨hb, q, z, hv, hz⟩ | ⟨hb, q, hv⟩
      · rw [hb, hv]
        exact ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons hz .nil) .nil)⟩
      · rw [hb, hv]
        exact ⟨_, rfl, .cons (.cons trivial .nil) .nil⟩

end HairyCairoSpec.Refine.TypedFlow
