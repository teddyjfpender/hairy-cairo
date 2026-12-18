import HairyCairoSpec.Sierra.Libfunc

/-! # Decomposing and narrowing felt252 -/

namespace HairyCairoSpec.Sierra

/-- Return either one u128 or the high and low limbs, in that order. -/
def uint128sFromFelt : LibfuncSem where
  branches := 2
  pre vs := ∃ rc x, vs = [[rc], [x]]
  rel br vs ws := ∃ rc x, vs = [[rc], [x]] ∧
    ((br = 0 ∧ ws = [[rc + Felt.ofNat' 1], [x]] ∧ x.val < 2 ^ 128) ∨
     (br = 1 ∧ ∃ hi lo, ws = [[rc + Felt.ofNat' 3], [hi], [lo]] ∧
       hi.val ≠ 0 ∧ lo.val < 2 ^ 128 ∧ x.val = hi.val * 2 ^ 128 + lo.val))

theorem uint128sFromFelt_det : uint128sFromFelt.Deterministic := by
  rintro vs b b' ws ws' - ⟨rc, x, rfl, h⟩ ⟨rc', y, he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, a, b, rfl, _, _, _⟩ <;>
    rcases h' with ⟨rfl, rfl, _⟩ | ⟨rfl, c, d, rfl, _, _, _⟩
  · exact ⟨rfl, rfl⟩
  · omega
  · omega
  · have ha : a = c := Fin.ext (by omega)
    have hb : b = d := Fin.ext (by omega)
    subst c d
    exact ⟨rfl, rfl⟩

/-- A shifted interval of a field. Signed casts use shift 2^(width-1).
The success branch preserves the original field encoding. -/
def intoInterval (shift len s f : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ rc x, vs = [[rc], [x]]
  rel br vs ws := ∃ rc x, vs = [[rc], [x]] ∧
    ((br = 0 ∧ ws = [[rc + Felt.ofNat' s], [x]] ∧ (x + Felt.ofInt shift).val < len) ∨
     (br = 1 ∧ ws = [[rc + Felt.ofNat' f]] ∧ len ≤ (x + Felt.ofInt shift).val))

theorem intoInterval_det (shift len s f : Nat) : (intoInterval shift len s f).Deterministic := by
  rintro vs b b' ws ws' - ⟨rc, x, rfl, h⟩ ⟨rc', y, he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
    rcases h' with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact ⟨rfl, rfl⟩
  · omega
  · omega
  · exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
