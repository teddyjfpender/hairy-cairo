import HairyCairoSpec.Refine.Fermat
import HairyCairoSpec.Refine.Field

/-! # Inversion and division in the Cairo field

Multiplication by a nonzero element permutes the nonzero residues. Take
the product on each side and cancel. The list is a mathematical witness
used only in proofs. The executable evaluator uses 252 binary steps.
-/

namespace HairyCairoSpec.Refine.CairoPrime

/-- Fermat's little theorem at the Cairo prime. -/
theorem fermat {x : Felt} (nz : x ≠ 0) : x.val ^ (PRIME - 1) % PRIME = 1 := by
  have eq := FiniteResidue.fermat prime.1 (fun nz h => mul_cancel nz h) nz
  rw [← Fin.val_pow, eq]
  rfl

theorem inverse_complete {b : Felt} (nz : b ≠ 0) : ∃ i, Felt.inverse? b = some i :=
  Felt.inverse?_complete_of_fermat (fermat nz)

/-- The single CASM multiplication equation has exactly the quotient
computed by the reference evaluator for all well-typed denominators. -/
theorem div_iff {x y q : Felt} (nz : y ≠ 0) :
    q * y = x ↔ Felt.div? x y = some q := by
  obtain ⟨i, hi⟩ := inverse_complete nz
  rw [Felt.div?,hi, Option.map_some, Option.some.injEq]
  constructor
  · rintro rfl
    rw [Fin.mul_assoc, Felt.inverse?_sound hi, Fin.mul_one]
  rintro rfl
  rw [Fin.mul_assoc, Fin.mul_comm i y, Felt.inverse?_sound hi, Fin.mul_one]

end HairyCairoSpec.Refine.CairoPrime
