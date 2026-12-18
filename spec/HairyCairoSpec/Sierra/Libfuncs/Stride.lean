import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # The length of an array of fixed-width values -/

namespace HairyCairoSpec.Sierra

/-- The length counts elements. For one-cell elements the difference
itself is the result. For wider elements the two addresses determine
the result by an exact field equation. -/
def arrayLength (n : Nat) : LibfuncSem :=
  if n = 1 then arrayLen else
  { branches := 1
    pre := fun ins => ∃ a b, ins = [[a, b]]
    rel := fun br ins outs => br = 0 ∧ ∃ a b q, ins = [[a, b]] ∧ outs = [[q]] ∧
      q * Felt.ofNat' n = b - a }

end HairyCairoSpec.Sierra
