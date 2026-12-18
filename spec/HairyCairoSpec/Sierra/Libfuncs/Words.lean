import HairyCairoSpec.Sierra.Libfunc

/-! # Splitting one u128 into four bounded-integer guarantees -/

namespace HairyCairoSpec.Sierra

/-- The three equations actually checked by the producing statement. -/
def wordWitness : LibfuncSem where
  branches := 1
  pre ins := ∃ x, ins = [[x]] ∧ x.val < 2 ^ 128
  rel b ins outs := b = 0 ∧ ∃ x a b c d,
    ins = [[x]] ∧ outs = [[a], [b], [c], [d]] ∧
    let k := Felt.ofInt (2 ^ 32)
    x = ((d * k + c) * k + b) * k + a

/-- After verification all four limbs are canonical natural numbers. -/
def guaranteedWords : LibfuncSem where
  branches := 1
  pre := wordWitness.pre
  rel b ins outs := b = 0 ∧ ∃ x a b c d,
    ins = [[x]] ∧ outs = [[a], [b], [c], [d]] ∧
    a.val < 2 ^ 32 ∧ b.val < 2 ^ 32 ∧ c.val < 2 ^ 32 ∧ d.val < 2 ^ 32 ∧
    x.val = ((d.val * 2 ^ 32 + c.val) * 2 ^ 32 + b.val) * 2 ^ 32 + a.val

theorem guaranteedWords_det : guaranteedWords.Deterministic := by
  rintro vs i j xs ys - ⟨rfl, x, a, b, c, d, rfl, rfl, ha, hb, hc, hd, eq⟩
    ⟨rfl, _, a', b', c', d', same, rfl, ha', hb', hc', hd', eq'⟩
  cases same
  have ea : a = a' := Fin.ext (by omega)
  have eb : b = b' := Fin.ext (by omega)
  have ec : c = c' := Fin.ext (by omega)
  have ed : d = d' := Fin.ext (by omega)
  simp [ea, eb, ec, ed]

end HairyCairoSpec.Sierra
