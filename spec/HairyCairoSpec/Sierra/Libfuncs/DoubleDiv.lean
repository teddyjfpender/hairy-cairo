import HairyCairoSpec.Sierra.Libfuncs.DoubleRoot
import HairyCairoSpec.Sierra.Libfuncs.Guarantee

/-! # Unsigned division of a 256-bit dividend by a 256-bit divisor -/

namespace HairyCairoSpec.Sierra

/-- Two digits below the radix are determined by their value. -/
theorem wideValue_inj {a b c d : Felt} (ha : a.val < 2 ^ 128) (hc : c.val < 2 ^ 128)
    (h : wideValue a b = wideValue c d) : a = c ∧ b = d := by
  simp only [wideValue] at h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Natural division and remainder with bounded output limbs. -/
def DoubleDivResult (x y d e q t r s : Felt) : Prop :=
  q.val < 2 ^ 128 ∧ t.val < 2 ^ 128 ∧ r.val < 2 ^ 128 ∧ s.val < 2 ^ 128 ∧
  wideValue q t = wideValue x y / wideValue d e ∧
  wideValue r s = wideValue x y % wideValue d e

/-- The producer verifies its carries, ranges, and all arithmetic except
the low-limb product. The returned token must prove that product. -/
def doubleDivWitness : LibfuncSem where
  branches := 1
  pre ins := ∃ p x y d e, ins = [[p], [x, y], [d, e]] ∧
    x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ d.val < 2 ^ 128 ∧ e.val < 2 ^ 128 ∧
    0 < wideValue d e
  rel b ins outs := b = 0 ∧ ∃ p x y d e q t r s hi lo,
    ins = [[p], [x, y], [d, e]] ∧
    outs = [[p + Felt.ofNat' 6], [q, t], [r, s], [q, d, hi, lo]] ∧
    q.val < 2 ^ 128 ∧ (MulOK q d hi lo → DoubleDivResult x y d e q t r s)

/-- The final relation, once the exact product token is consumed. -/
def guaranteedDoubleDiv : LibfuncSem where
  branches := 1
  pre := doubleDivWitness.pre
  rel b ins outs := b = 0 ∧ ∃ p x y d e q t r s hi lo,
    ins = [[p], [x, y], [d, e]] ∧
    outs = [[p + Felt.ofNat' 6], [q, t], [r, s], [q, d, hi, lo]] ∧
    MulOK q d hi lo ∧ DoubleDivResult x y d e q t r s

theorem guaranteedDoubleDiv_det : guaranteedDoubleDiv.Deterministic := by
  rintro ins i j ws zs -
    ⟨rfl, p, x, y, d, e, q, t, r, s, hi, lo, rfl, rfl, ok, result⟩
    ⟨rfl, _, _, _, _, _, q', t', r', s', hi', lo', same, rfl, ok', result'⟩
  cases same
  obtain ⟨hq, -, hr, -, quot, rem⟩ := result
  obtain ⟨hq', -, hr', -, quot', rem'⟩ := result'
  obtain ⟨rfl, rfl⟩ := wideValue_inj hq hq' (quot.trans quot'.symm)
  obtain ⟨rfl, rfl⟩ := wideValue_inj hr hr' (rem.trans rem'.symm)
  obtain ⟨rfl, rfl⟩ := ok.unique ok'
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
