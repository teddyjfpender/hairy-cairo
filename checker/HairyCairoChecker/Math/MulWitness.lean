import HairyCairoChecker.Math.DirectRun

/-! # The raw u128 product witness, generic over its layout

`u128_guarantee_mul` reserves two cells for the high and low limbs and
returns them with a guarantee `(a, b, hi, lo)` that carries the same two
cells. Its relation does not fix `hi` or `lo`: they are hint-supplied and
only `u128_mul_guarantee_verify` (`hc-math/mul-guarantee/v1`) proves
`a * b = hi * 2^128 + lo`. This is a raw rule (`exact := false`), like the
word witness: the row grants no settlement, only the exact shape of the
outputs for operands below `2^128` at any references.
-/

namespace HairyCairoChecker.Math.MulWitness

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/mul-witness/v1"

/-- Only the ordinary producer. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Unit :=
  match p.implFor d ctx with
  | some .mulWitness => some ()
  | _ => none

/-- The guarantee carries both operands and the two returned limb cells. -/
def Law (_ : Unit) (xs : List Value) (br : Nat) (ys : List Value) : Prop :=
  br = 0 ∧ ∀ a b, xs = [[a], [b]] → ∃ hi lo, ys = [[hi], [lo], [a, b, hi, lo]]

private theorem run (R : RunContext) (fresh a b : Felt) (h : a.val < 2 ^ 128 ∧ b.val < 2 ^ 128) :
    (Executable.run R fresh .mulWitness [[a], [b]]).isSome := by
  have code : Executable.step R fresh .mulWitness [[a], [b]] =
      let hi := Felt.ofNat' (a.val * b.val / 2 ^ 128)
      let lo := Felt.ofNat' (a.val * b.val % 2 ^ 128)
      if h : a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 then
        some ⟨0, [[hi], [lo], [a, b, hi, lo]], ⟨a, b, rfl, h⟩, ⟨rfl, a, b, hi, lo, rfl, rfl⟩⟩
      else none := rfl
  rw [Executable.run, code]
  simp only [dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- The family record. -/
def rule : Direct.Rule where
  key := "mulWitness"
  names := ["u128_guarantee_mul"]
  version := version
  L := Unit
  deq := inferInstance
  specialize := specialize
  Nominal := fun _ d _ => d.generic = "u128_guarantee_mul" ∧ d.args = []
  nominal := fun _ _ _ => inferInstance
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := fun _ => .mulWitness
  sem := fun _ => mulWitness
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  exact := false
  det := fun _ _ e => absurd e (by decide)
  Dom := fun _ xs => ∃ a b, xs = [[a], [b]] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128
  dom := fun _ _ _ _ _ pre _ => pre
  inhabited := fun _ _ => ⟨[[0], [0]], 0, 0, rfl, by decide, by decide⟩
  total := fun _ _ R fresh _ ⟨a, b, e, ha, hb⟩ => by
    rw [e]
    exact run R fresh a b ⟨ha, hb⟩
  Law := Law
  law := fun _ _ xs br ys _ rel => by
    obtain ⟨rfl, a, b, hi, lo, rfl, rfl⟩ := rel
    refine ⟨rfl, fun a' b' e => ?_⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hi, lo, rfl⟩

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

private def code := [reserveInstr 2]

/-- Standalone execution for 3 * 5: the two reserved cells hold the hint limbs. -/
theorem witness : Direct.Realized rule () [[3], [5]] := by
  refine Direct.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩], [.deref ⟨.fp, 1⟩]])
    (s := ⟨1, 60, 50⟩) (t := ⟨3, 62, 50⟩) (n := 1)
    (mem := Direct.image code [(50, 3), (51, 5), (60, 0), (61, 15)])
    trivial rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨3, 5, rfl, by decide, by decide⟩,
      by simp [RcHyp], fun _ => rfl⟩ ?_ (by decide)
  derive_family code

end HairyCairoChecker.Math.MulWitness
