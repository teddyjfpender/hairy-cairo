import HairyCairoSpec.Sierra.Libfuncs.DoubleDiv

/-! # Unsigned division of a 512-bit dividend by a 256-bit divisor -/

namespace HairyCairoSpec.Sierra

/-- Four unsigned limbs in little-endian order. -/
def quadValue (a b c d : Felt) :=
  let k := 2 ^ 128
  a.val + b.val * k + c.val * (k * k) + d.val * (k * k * k)

theorem quadValue_eq (a b c d : Felt) :
    quadValue a b c d = wideValue a b + wideValue c d * 2 ^ 256 := by
  simp only [quadValue, wideValue]
  omega

/-- Four digits below the radix are determined by their value. -/
theorem quadValue_inj {a b c d a' b' c' d' : Felt} (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128)
    (hc : c.val < 2 ^ 128) (ha' : a'.val < 2 ^ 128) (hb' : b'.val < 2 ^ 128) (hc' : c'.val < 2 ^ 128)
    (h : quadValue a b c d = quadValue a' b' c' d') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [quadValue_eq, quadValue_eq] at h
  have low : wideValue a b < 2 ^ 256 := by simp only [wideValue]; omega
  have low' : wideValue a' b' < 2 ^ 256 := by simp only [wideValue]; omega
  obtain ⟨rfl, rfl⟩ := wideValue_inj (b := b) (d := b') ha ha' (by omega)
  exact ⟨rfl, rfl, wideValue_inj hc hc' (by omega)⟩

/-- The five products used by 512-bit division in hint order. -/
def FiveProducts (q t u d e h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄ : Felt) : Prop :=
  MulOK q d h₀ l₀ ∧ MulOK t d h₁ l₁ ∧ MulOK q e h₂ l₂ ∧
  MulOK t e h₃ l₃ ∧ MulOK u d h₄ l₄

/-- Natural quotient and remainder, with every limb in range. -/
def QuadDivResult (x y z w d e q t u v r s : Felt) : Prop :=
  q.val < 2 ^ 128 ∧ t.val < 2 ^ 128 ∧ u.val < 2 ^ 128 ∧ v.val < 2 ^ 128 ∧
  r.val < 2 ^ 128 ∧ s.val < 2 ^ 128 ∧
  quadValue q t u v = quadValue x y z w / wideValue d e ∧
  wideValue r s = quadValue x y z w % wideValue d e

/-- The first statements bind the five products in a different order
from the hints. The quotient bounds suffice to type every consumer. -/
def quadDivWitness : LibfuncSem where
  branches := 1
  pre ins := ∃ p x y z w d e, ins = [[p], [x, y, z, w], [d, e]] ∧
    x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ z.val < 2 ^ 128 ∧ w.val < 2 ^ 128 ∧
    d.val < 2 ^ 128 ∧ e.val < 2 ^ 128 ∧ 0 < wideValue d e
  rel b ins outs := b = 0 ∧ ∃ p x y z w d e q t u v r s h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄,
    ins = [[p], [x, y, z, w], [d, e]] ∧
    outs = [[p + Felt.ofNat' 12], [q, t, u, v], [r, s], [q, d, h₀, l₀],
      [q, e, h₂, l₂], [t, d, h₁, l₁], [t, e, h₃, l₃], [u, d, h₄, l₄]] ∧
    q.val < 2 ^ 128 ∧ t.val < 2 ^ 128 ∧ u.val < 2 ^ 128 ∧
    (FiveProducts q t u d e h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄ →
      QuadDivResult x y z w d e q t u v r s)

/-- After the five consumers all outputs are uniquely determined. -/
def guaranteedQuadDiv : LibfuncSem where
  branches := 1
  pre := quadDivWitness.pre
  rel b ins outs := b = 0 ∧ ∃ p x y z w d e q t u v r s h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄,
    ins = [[p], [x, y, z, w], [d, e]] ∧
    outs = [[p + Felt.ofNat' 12], [q, t, u, v], [r, s], [q, d, h₀, l₀],
      [q, e, h₂, l₂], [t, d, h₁, l₁], [t, e, h₃, l₃], [u, d, h₄, l₄]] ∧
    FiveProducts q t u d e h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄ ∧
    QuadDivResult x y z w d e q t u v r s

theorem guaranteedQuadDiv_det : guaranteedQuadDiv.Deterministic := by
  rintro ins i j ws zs - ⟨hi, p, x, y, z, w, d, e, left⟩ ⟨hj, _, _, _, _, _, _, _, right⟩
  obtain ⟨q, t, u, v, r, s, h₀, l₀, h₁, l₁, h₂, l₂, h₃, l₃, h₄, l₄, eq, out, ⟨a, b, c, f, g⟩, result⟩ := left
  obtain ⟨q', t', u', v', r', s', _, _, _, _, _, _, _, _, _, _, eq', out', ⟨a', b', c', f', g'⟩, result'⟩ := right
  cases eq.symm.trans eq'
  obtain ⟨hq, ht, hu, -, hr, -, quot, rem⟩ := result
  obtain ⟨hq', ht', hu', -, hr', -, quot', rem'⟩ := result'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := quadValue_inj hq ht hu hq' ht' hu' (quot.trans quot'.symm)
  obtain ⟨rfl, rfl⟩ := wideValue_inj hr hr' (rem.trans rem'.symm)
  obtain ⟨rfl, rfl⟩ := a.unique a'
  obtain ⟨rfl, rfl⟩ := b.unique b'
  obtain ⟨rfl, rfl⟩ := c.unique c'
  obtain ⟨rfl, rfl⟩ := f.unique f'
  obtain ⟨rfl, rfl⟩ := g.unique g'
  exact ⟨hi.trans hj.symm, out.trans out'.symm⟩

end HairyCairoSpec.Sierra
