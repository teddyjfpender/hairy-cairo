import HairyCairoSpec.Sierra.Libfunc

/-! # Zero test on a pair of limbs

See cairo-lang-sierra 2.22.0, extensions/modules/int/unsigned256.rs.
The zero branch consumes both limbs. The nonzero branch keeps the pair.
No bound on the limbs is needed for this test.
-/

namespace HairyCairoSpec.Sierra

/-- A zero test on the low and high limbs. -/
def doubleIsZero : LibfuncSem where
  branches := 2
  pre vs := ∃ x y, vs = [[x,y]]
  rel b vs ws := (b = 0 ∧ vs = [[0,0]] ∧ ws = []) ∨
    (b = 1 ∧ vs ≠ [[0,0]] ∧ ws = vs)

theorem doubleIsZero_det : doubleIsZero.Deterministic := by
  intro vs b c ws zs _ left right
  rcases left with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ <;>
    rcases right with ⟨rfl, h', rfl⟩ | ⟨rfl, h', rfl⟩ <;>
    first | exact ⟨rfl, rfl⟩ | contradiction

end HairyCairoSpec.Sierra
