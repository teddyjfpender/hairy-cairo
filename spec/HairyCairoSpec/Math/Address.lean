/-! # The two 251-bit Starknet scalar domains

A successful checked conversion preserves the integer. Failure discards
it and checks the complementary interval. The three range-check cells
are constrained by an ordinary integer split, which need not be unique.
-/

namespace HairyCairoSpec.Math.Address

/-- Independent checked address conversion rules. -/
def version := "hc-math/address/v1"

/-- The exclusive bound for both ClassHash and ContractAddress. -/
def limit : Nat := 2^251

/-- The projection into the field is identity on the admitted natural,
with no reduction or reinterpretation outside the address domain. -/
def embed (x : Nat) : Option Nat := if x < limit then some x else none

theorem embed_iff {x y : Nat} : embed x = some y ↔ x < limit ∧ y = x := by
  unfold embed
  split <;> simp_all [eq_comm] <;> omega

/-- Maximum possible value in a 128-bit range-check cell. -/
def top : Nat := 2^128 - 1

/-- The high coefficient, low residue and shifted low residue, in order.
The low residue is bounded by the terminal block size, which may be
larger than the ordinary block size. -/
abbrev Split (bound v a b c : Nat) :=
  a ≤ top ∧ b < bound % top ∧ v = a * (bound / top) + b ∧
    c = b + (2^128 - bound % top) ∧ c < 2^128

/-- Which integer the selected arm is required to reconstruct. -/
def accepts (prime x arm : Nat) (cells : List Nat) : Bool :=
  match cells with
  | [a,b,c] => decide (x < prime ∧
      ((arm = 0 ∧ Split limit x a b c) ∨
       (arm = 1 ∧ limit ≤ x ∧ Split (prime-limit) (x-limit) a b c)))
  | _ => false

theorem bounded {bound v a b c : Nat} (h : Split bound v a b c) : v < bound := by
  obtain ⟨hi, lo, eq, _⟩ := h
  rw [eq]
  have lt := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (bound / top) hi) lo
  rwa [Nat.div_add_mod] at lt

theorem determined {prime x arm : Nat} {cells : List Nat} (h : accepts prime x arm cells) :
    arm = if x < limit then 0 else 1 := by
  unfold accepts at h
  split at h <;> try contradiction
  obtain ⟨_, eligible⟩ := of_decide_eq_true h
  rcases eligible with ⟨rfl, inside⟩ | ⟨rfl, outside, _⟩
  · exact (ite_eq_left (bounded inside)).symm
  · exact (ite_eq_right (Nat.not_lt_of_le outside)).symm

/-- A canonical construction saturates the high part at the last block.
It supplies one legal split even when the alternative split also fits. -/
theorem exists_split {bound v : Nat} (inside : v < bound)
    (room : 0 < bound / top ∧ bound / top ≤ bound % top) :
    ∃ a b c, Split bound v a b c := by
  obtain ⟨a,b,ha,hb,eq⟩ : ∃ a b, a ≤ top ∧ b < bound % top ∧ v = a * (bound / top) + b := by
    by_cases tail : top * (bound / top) ≤ v
    · have := Nat.div_add_mod bound top
      exact ⟨top, v - top * (bound / top), Nat.le_refl _, by omega, by omega⟩
    · refine ⟨v / (bound / top), v % (bound / top),
        Nat.le_of_lt ((Nat.div_lt_iff_lt_mul room.1).mpr (Nat.lt_of_not_ge tail)),
        Nat.lt_of_lt_of_le (Nat.mod_lt _ room.1) room.2, ?_⟩
      rw [Nat.mul_comm, Nat.div_add_mod]
  have lt := Nat.mod_lt bound (show 0 < top by decide)
  have max : top < 2^128 := by decide
  exact ⟨a,b,_,ha,hb,eq,rfl,by omega⟩

end HairyCairoSpec.Math.Address
