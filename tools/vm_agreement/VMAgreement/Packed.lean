import HairyCairoSpec.Casm.Packed
import CairoVM.Execution.QM31

/-!
# Packed QM31 arithmetic

`Air.Step` takes the packed operations from `Casm`, so the step comparison in the main build does not test
them. cairo-vm-lean has its own tower. The two hold for the same field elements.
-/

namespace VMAgreement.Packed

open HairyCairoSpec.Casm

/-- A coordinate pair of cairo-vm-lean. -/
def pair (c : Packed.C) : CairoVM.Execution.QM31.Complex := ⟨c.a, c.b⟩

/-- An element of cairo-vm-lean. -/
def element (q : Packed.Q) : CairoVM.Execution.QM31.Element := ⟨pair q.x, pair q.y⟩

theorem element_surjective (e : CairoVM.Execution.QM31.Element) : ∃ q, element q = e :=
  ⟨⟨⟨e.lo.re, e.lo.im⟩, ⟨e.hi.re, e.hi.im⟩⟩, rfl⟩

/-- The same field element. -/
theorem pack_eq (q : Packed.Q) : q.pack = CairoVM.Execution.QM31.pack (element q) := by
  apply Fin.ext
  have small := CairoVM.Execution.QM31.number_lt (element q)
  have number : q.x.a.val + q.x.b.val * 2 ^ 36 + q.y.a.val * 2 ^ 72 + q.y.b.val * 2 ^ 108 =
      CairoVM.Execution.QM31.number (element q) := by
    change _ = q.x.a.val + 2 ^ 36 * (q.x.b.val + 2 ^ 36 * (q.y.a.val + 2 ^ 36 * q.y.b.val))
    omega
  unfold Packed.Q.pack
  rw [number, HairyCairoSpec.Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
  rfl

theorem add_eq (a b : Packed.Q) : element (a.add b) = (element a).add (element b) := rfl

theorem mul_eq (p q : Packed.Q) :
    element (p.mul q) = CairoVM.Execution.QM31.product (element p) (element q) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := q
  have h1 : ∀ a b c d e f g h : CairoVM.Execution.QM31.M31, a * e - b * f +
      ((c * g - d * h) + (c * g - d * h) - (c * h + d * g)) =
        a * e - b * f + 2 * (c * g - d * h) - (c * h + d * g) := by intros; ring
  have h2 : ∀ a b c d e f g h : CairoVM.Execution.QM31.M31, a * f + b * e +
      ((c * h + d * g) + (c * h + d * g) + (c * g - d * h)) =
        a * f + b * e + (c * g - d * h) + 2 * (c * h + d * g) := by intros; ring
  have h3 : ∀ a b c d e f g h : CairoVM.Execution.QM31.M31, a * g - b * h + (c * e - d * f) =
      a * g - b * h + c * e - d * f := by intros; ring
  have h4 : ∀ a b c d e f g h : CairoVM.Execution.QM31.M31, a * h + b * g + (c * f + d * e) =
      a * h + b * g + c * f + d * e := by intros; ring
  apply CairoVM.Execution.QM31.Element.ext <;> apply CairoVM.Execution.QM31.Complex.ext
  · exact h1 a b c d e f g h
  · exact h2 a b c d e f g h
  · exact h3 a b c d e f g h
  · exact h4 a b c d e f g h

/-- **A packed operation holds in both models or in neither.** -/
theorem packed_iff (x y z : HairyCairoSpec.Felt) (d : CairoVM.Value) :
    (Packed.Holds .add x y z ↔ CairoVM.Execution.QM31.Equation .add ⟨d, .felt x, .felt y⟩ (.felt z)) ∧
    (Packed.Holds .mul x y z ↔ CairoVM.Execution.QM31.Equation .mul ⟨d, .felt x, .felt y⟩ (.felt z)) := by
  have value (q : Packed.Q) : CairoVM.Value.felt q.pack = CairoVM.Execution.QM31.value (element q) :=
    congrArg CairoVM.Value.felt (pack_eq q)
  have sum (a b : Packed.Q) : CairoVM.Value.felt (a.add b).pack = CairoVM.Execution.QM31.value
      ((element a).add (element b)) := by rw [value, add_eq]
  have product (a b : Packed.Q) : CairoVM.Value.felt (a.mul b).pack = CairoVM.Execution.QM31.value
      (CairoVM.Execution.QM31.product (element a) (element b)) := by rw [value, mul_eq]
  constructor <;> constructor
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact ⟨_, _, value a, value b, sum a b⟩
  · rintro ⟨a, b, ha, hb, hz⟩
    obtain ⟨a, rfl⟩ := element_surjective a
    obtain ⟨b, rfl⟩ := element_surjective b
    exact ⟨a, b, CairoVM.Value.felt.inj (ha.trans (value a).symm),
      CairoVM.Value.felt.inj (hb.trans (value b).symm), CairoVM.Value.felt.inj (hz.trans (sum a b).symm)⟩
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact ⟨_, _, value a, value b, product a b⟩
  · rintro ⟨a, b, ha, hb, hz⟩
    obtain ⟨a, rfl⟩ := element_surjective a
    obtain ⟨b, rfl⟩ := element_surjective b
    exact ⟨a, b, CairoVM.Value.felt.inj (ha.trans (value a).symm),
      CairoVM.Value.felt.inj (hb.trans (value b).symm), CairoVM.Value.felt.inj (hz.trans (product a b).symm)⟩

/-- **They differ on addresses.** The operand here is an address there, and a small number once it is flat. A
small number is a packed element. -/
theorem packed_address : Packed.Holds .add 11 0 11 ∧ ∀ d y z : CairoVM.Value,
    ¬ CairoVM.Execution.QM31.Equation .add ⟨d, .relocatable ⟨1, 0⟩, y⟩ z :=
  ⟨⟨⟨⟨11, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, by decide, by decide, by decide⟩, fun _ _ _ ⟨_, _, eq, _⟩ => by cases eq⟩

end VMAgreement.Packed
