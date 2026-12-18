import HairyCairoSpec.Sierra.Libfuncs.FromFelt

/-! # Downcast from the entire field

A value belongs to a Sierra interval if some integer in the half-open
range represents it modulo the Cairo prime. This covers negative lower
bounds, intervals crossing zero and intervals far from zero.
-/

namespace HairyCairoSpec.Sierra

/-- The interval is interpreted in the field, preserving its encoding on success. -/
def represents (x : Felt) (lo hi : Int) : Prop :=
  ∃ i : Int, lo ≤ i ∧ i < hi ∧ x = Felt.ofInt i

theorem represents_iff {lo hi : Int} {x : Felt} (size : hi - lo ≤ PRIME) :
    represents x lo hi ↔ (x + Felt.ofInt (-lo)).val < (hi - lo).toNat := by
  have hx := x.isLt
  rw [Felt.val_add, Felt.val_ofInt]
  constructor
  · rintro ⟨i, l, h, rfl⟩
    rw [Felt.val_ofInt]
    simp only [PRIME_eq] at size ⊢
    omega
  intro lt
  let n := (x.val + (-lo % (PRIME : Int)).toNat) % PRIME
  change n < (hi - lo).toNat at lt
  refine ⟨lo + n, by omega, by omega, Fin.ext ?_⟩
  rw [Felt.val_ofInt]
  unfold n
  simp only [PRIME_eq] at hx ⊢
  omega

/-- Both success checks and all three complement checks consume range-check cells. -/
def fieldDowncast (lo hi : Int) : LibfuncSem where
  branches := 2
  pre vs := ∃ rc x, vs = [[rc], [x]]
  rel br vs ws := ∃ rc x, vs = [[rc], [x]] ∧
    ((br = 0 ∧ ws = [[rc + Felt.ofNat' 2], [x]] ∧ represents x lo hi) ∨
     (br = 1 ∧ ws = [[rc + Felt.ofNat' 3]] ∧ ¬represents x lo hi))

theorem fieldDowncast_det (lo hi : Int) : (fieldDowncast lo hi).Deterministic := by
  rintro vs b b' ws ws' - ⟨rc, x, rfl, h⟩ ⟨rc', y, he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases h with ⟨rfl, rfl, ok⟩ | ⟨rfl, rfl, fail⟩ <;>
    rcases h' with ⟨rfl, rfl, ok'⟩ | ⟨rfl, rfl, fail'⟩
  · exact ⟨rfl, rfl⟩
  · exact False.elim (fail' ok)
  · exact False.elim (fail ok')
  · exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
