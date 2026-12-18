import HairyCairoSpec.Sierra.Libfuncs.DoubleDiv

/-! # Unsigned division of a 512-bit dividend by a 256-bit divisor -/

namespace HairyCairoSpec.Sierra

/-- Four unsigned limbs in little-endian order. -/
def quadValue (a b c d : Felt) :=
  let k := 2 ^ 128
  a.val + b.val * k + c.val * (k * k) + d.val * (k * k * k)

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

set_option maxHeartbeats 600000 in
theorem guaranteedQuadDiv_det : guaranteedQuadDiv.Deterministic := by
  rintro ins i j ws zs -
    ⟨rfl, p, x, y, z, w, d, e, q, t, u, v, r, s, h₀, l₀, h₁, l₁, h₂, l₂, h₃, l₃, h₄, l₄,
      rfl, rfl, ⟨a, b, c, f, g⟩, result⟩
    ⟨rfl, _, _, _, _, _, _, _, q', t', u', v', r', s', _, _, _, _, _, _, _, _, _, _,
      same, rfl, ⟨a', b', c', f', g'⟩, result'⟩
  cases same
  simp only [QuadDivResult, quadValue, wideValue] at result result'
  have eq : q = q' := Fin.ext (by omega)
  have et : t = t' := Fin.ext (by omega)
  have eu : u = u' := Fin.ext (by omega)
  have ev : v = v' := Fin.ext (by omega)
  have er : r = r' := Fin.ext (by omega)
  have es : s = s' := Fin.ext (by omega)
  subst q'; subst t'; subst u'
  obtain ⟨rfl, rfl⟩ := a.unique a'
  obtain ⟨rfl, rfl⟩ := b.unique b'
  obtain ⟨rfl, rfl⟩ := c.unique c'
  obtain ⟨rfl, rfl⟩ := f.unique f'
  obtain ⟨rfl, rfl⟩ := g.unique g'
  simp [ev, er, es]

end HairyCairoSpec.Sierra
