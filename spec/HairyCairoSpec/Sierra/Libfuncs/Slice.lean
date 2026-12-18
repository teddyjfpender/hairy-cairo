import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # Slicing an array and moving between tuples and spans

An array is a half-open interval of cell addresses. The two tests for
array_slice use the end offset in cells. For well-sized arrays the success
condition is precisely end offset ≤ array length. Even outside these bounds
the two tests cannot both succeed. Neither the relation nor its determinism
proof assumes a value for the comparison hint.
-/

namespace HairyCairoSpec.Sierra

/-- Take len elements starting at i. The index and count are u32 values. -/
def arraySlice (n : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ rc a b i len, vs = [[rc], [a, b], [i], [len]] ∧
    i.val < 2 ^ 32 ∧ len.val < 2 ^ 32
  rel br vs ws := ∃ rc a b i len, vs = [[rc], [a, b], [i], [len]] ∧
    let start := i * Felt.ofNat' n
    let stop := (i + len) * Felt.ofNat' n
    ((br = 0 ∧ (b - a - stop).val < 2 ^ 128 ∧ ws = [[rc + 1], [a + start, a + stop]]) ∨
     (br = 1 ∧ (stop - (b - a + 1)).val < 2 ^ 128 ∧ ws = [[rc + 1]]))

theorem arraySlice_det (n : Nat) : (arraySlice n).Deterministic := by
  rintro vs b b' ws ws' - ⟨p, a, e, i, l, rfl, h⟩ ⟨q, a', e', i', l', he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := he
  have k := sub_add_sub_add_one ((i + l) * Felt.ofNat' n) (e - a)
  rcases h with ⟨rfl, h₀, rfl⟩ | ⟨rfl, h₁, rfl⟩ <;>
    rcases h' with ⟨rfl, h₂, rfl⟩ | ⟨rfl, h₃, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (not_both_small _ _ k h₃ h₀).elim
  · exact (not_both_small _ _ k h₁ h₂).elim
  · exact ⟨rfl, rfl⟩

theorem arraySlice_inRange_iff (l stop : Felt) (hl : l.val < 2 ^ 128)
    (hs : stop.val < 2 ^ 128) : (l - stop).val < 2 ^ 128 ↔ stop.val ≤ l.val := by
  rw [Felt.val_sub]
  simp only [PRIME_eq]
  omega

/-- Nonempty snapshots yield the last element's address and shorten the interval. -/
def arrayPopBack (n : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ a b, vs = [[a, b]]
  rel br vs ws := ∃ a b, vs = [[a, b]] ∧
    ((br = 0 ∧ a ≠ b ∧ ws = [[a, b - Felt.ofNat' n], [b - Felt.ofNat' n]]) ∨
     (br = 1 ∧ a = b ∧ ws = [[a, b]]))

/-- A boxed tuple of n cells occupies the interval [a, a+n). -/
def spanFromTuple (n : Nat) : LibfuncSem where
  branches := 1
  pre vs := ∃ a, vs = [[a]]
  rel br vs ws := br = 0 ∧ ∃ a, vs = [[a]] ∧ ws = [[a, a + Felt.ofNat' n]]

/-- The address of the first element is a boxed tuple exactly for the right size. -/
def tupleFromSpan (n : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ a b, vs = [[a, b]]
  rel br vs ws := ∃ a b, vs = [[a, b]] ∧
    ((br = 0 ∧ b - a = Felt.ofNat' n ∧ ws = [[a]]) ∨
     (br = 1 ∧ b - a ≠ Felt.ofNat' n ∧ ws = []))

end HairyCairoSpec.Sierra
