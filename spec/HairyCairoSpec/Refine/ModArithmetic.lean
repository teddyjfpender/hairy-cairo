import HairyCairoSpec.Refine.Libfuncs.DoubleDiv
import HairyCairoSpec.Sierra.Libfuncs.ModInverse

/-! # Two-limb modular inversion

On success, reconstruct n * k + 1 = r * b over the naturals. The two
signed middle carries are biased by 2^15 before lifting to naturals.
On failure, each possible product is small enough to lift because
one factor or a sum of two nonnegative factors fits in 65 bits.
-/

namespace HairyCairoSpec.Refine.Inverse

open HairyCairoSpec.Sierra

/-- A biased signed 16-bit integer is in the interval [0, 65536). -/
def biased (x : Felt) := x + Felt.ofInt 32768

theorem biased_small {c : Felt}
    (lo : (c - Felt.ofInt (-32768)).val < 2 ^ 128)
    (hi : (c + Felt.ofInt (2 ^ 128 - 32768)).val < 2 ^ 128) :
    (biased c).val < 65536 := by
  have e : c - Felt.ofInt (-32768) = biased c := by
    rw [show Felt.ofInt (-32768) = 0 - Felt.ofInt 32768 by decide, biased]
    grind
  have f : c + Felt.ofInt (2 ^ 128 - 32768) =
      biased c + Felt.ofInt (2 ^ 128 - ((65536 : Nat) : Int)) := by
    unfold biased
    rw [show ∀ a b c : Felt, a + b + c = a + (b + c) by intros; grind]
    congr 1
  rw [e] at lo
  rw [f] at hi
  exact shifted_bound (by decide) lo hi

/-- Collect the positive and negative terms and eliminate both signs. -/
private theorem collect (a b c d e f u v r k : Felt)
    (eq : a + u + b + c - d - e - f = v * r) :
    a + (u + k) + b + c + k * r = d + e + f + (v + k) * r + k := by
  grind

/-- The largest sum after biasing is below 2^146, so equality in the
field gives the same equation over ordinary natural numbers. -/
theorem column {a b c d e f u v : Felt}
    (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128) (hc : c.val < 2 ^ 128)
    (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128) (hf : f.val < 2 ^ 128)
    (hu : (biased u).val < 65536) (hv : (biased v).val < 65536)
    (eq : a + u + b + c - d - e - f = v * Felt.ofInt (2 ^ 128)) :
    a.val + (biased u).val + b.val + c.val + 32768 * 2 ^ 128 =
      d.val + e.val + f.val + (biased v).val * 2 ^ 128 + 32768 := by
  have n := congrArg Fin.val (collect a b c d e f u v _ (Felt.ofInt 32768) eq)
  unfold biased at hu hv ⊢
  simp only [Felt.val_add, exact_scale128 (x := v + Felt.ofInt 32768) (by omega),
    exact_scale128 (x := Felt.ofInt 32768) (by decide), show (Felt.ofInt 32768).val = 32768 by decide,
    PRIME_eq] at n hu hv ⊢
  omega

theorem bit_bias {u : Felt} (h : u.val < 2) : (biased u).val = u.val + 32768 := by
  rw [biased, Felt.val_add, show (Felt.ofInt 32768).val = 32768 by decide,
    Nat.mod_eq_of_lt (by have := two_pow_251_lt_PRIME; omega)]

theorem top {a b c : Felt} (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128)
    (hc : (biased c).val < 65536) (eq : a = b + c) :
    a.val + 32768 = b.val + (biased c).val := by
  have identity : a + Felt.ofInt 32768 = b + biased c := by unfold biased; grind
  have n := congrArg Fin.val identity
  rw [Felt.val_add, Felt.val_add, show (Felt.ofInt 32768).val = 32768 by decide,
    Nat.mod_eq_of_lt (by have := two_pow_251_lt_PRIME; omega), Nat.mod_eq_of_lt (by have := two_pow_251_lt_PRIME; omega)] at n
  exact n

theorem expand (a b c d k : Nat) :
    (a + b * k) * (c + d * k) = a * c + a * d * k + b * c * k + b * d * (k * k) := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

theorem inverse_of_identity {x y d e r s u v : Felt}
    (hr : r.val < 2 ^ 128) (hs : s.val < 2 ^ 128)
    (lt : wideValue r s < wideValue d e)
    (eq : wideValue r s * wideValue x y = 1 + wideValue d e * wideValue u v) :
    ModInverse.Success x y d e r s := by
  have pos : 0 < wideValue r s := by
    apply Nat.pos_of_ne_zero
    intro bad
    rw [show wideValue r s = 0 by omega, Nat.zero_mul] at eq
    omega
  refine ⟨hr, hs, pos, lt, ?_⟩
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 480000 in
/-- All eight products participate, even when some arguments are zero. -/
theorem inverse {x y d e r s u v c₀ c₁ c₂ : Felt}
    {h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄ h₅ l₅ h₆ l₆ h₇ l₇ : Felt}
    (hr : r.val < 2 ^ 128) (hs : s.val < 2 ^ 128)
    (lt : wideValue r s < wideValue d e)
    (lo : l₄ + Felt.ofInt 1 - l₀ = c₀ * Felt.ofInt (2 ^ 128))
    (bit : c₀ = c₀ * c₀)
    (mid₁ : h₄ + c₀ + l₅ + l₆ - h₀ - l₁ - l₂ = c₁ * Felt.ofInt (2 ^ 128))
    (hc₁ : (biased c₁).val < 65536)
    (mid₂ : h₅ + c₁ + h₆ + l₇ - h₂ - h₁ - l₃ = c₂ * Felt.ofInt (2 ^ 128))
    (hc₂ : (biased c₂).val < 65536)
    (hi : h₃ = h₇ + c₂)
    (p₀ : MulOK r x h₀ l₀) (p₁ : MulOK r y h₁ l₁)
    (p₂ : MulOK s x h₂ l₂) (p₃ : MulOK s y h₃ l₃)
    (p₄ : MulOK d u h₄ l₄) (p₅ : MulOK d v h₅ l₅)
    (p₆ : MulOK e u h₆ l₆) (p₇ : MulOK e v h₇ l₇) :
    ModInverse.Success x y d e r s := by
  have small := WideDiv.idempotent bit
  have low := WideDiv.lower p₀.2.1 p₄.2.1 (by decide) small lo
  rw [show (Felt.ofInt 1).val = 1 by decide] at low
  have bias := bit_bias small
  have m₁ := column p₄.1 p₅.2.1 p₆.2.1 p₀.1 p₁.2.1 p₂.2.1 (by omega) hc₁ mid₁
  have m₂ := column p₅.1 p₆.1 p₇.2.1 p₂.1 p₁.1 p₃.2.1 hc₁ hc₂ mid₂
  have high := top p₃.1 p₇.1 hc₂ hi
  apply inverse_of_identity (u := u) (v := v) hr hs lt
  unfold wideValue
  rw [expand, expand, p₀.2.2, p₁.2.2, p₂.2.2, p₃.2.2, p₄.2.2, p₅.2.2, p₆.2.2, p₇.2.2]
  clear lo hi bit mid₁ mid₂ p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ hc₁ hc₂ small lt hr hs
  omega

/-- The hint chooses which side to bound. The proof does not rely on
the hint's comparison being truthful. -/
def Small (g u v a : Felt) : Prop := a = g ∨ a = u + v

theorem small_pair {g u v a : Felt} (hg : g.val < 2 ^ 128)
    (hu : u.val < 2 ^ 128) (hv : v.val < 2 ^ 128)
    (pick : Small g u v a)
    (bound : (a + Felt.ofInt (2 ^ 128 - 2 ^ 65)).val < 2 ^ 128) :
    (u.val < 2 ^ 65 ∨ g.val < 2 ^ 65) ∧ (v.val < 2 ^ 65 ∨ g.val < 2 ^ 65) := by
  rcases pick with rfl | rfl
  · have := shifted_bound (limit := 2 ^ 65) (by decide) hg bound
    exact ⟨Or.inr this, Or.inr this⟩
  · rw [Felt.val_add, Felt.val_add, show (Felt.ofInt (2^128 - 2^65)).val =
      2^128 - 2^65 by decide] at bound
    simp only [PRIME_eq] at bound
    omega

/-- Each of two cross terms fits below 2^193. -/
theorem cross_product {x y : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (small : x.val < 2 ^ 65 ∨ y.val < 2 ^ 65) :
    (x * y).val = x.val * y.val ∧ (x * y).val < 2 ^ 193 := by
  have lt : x.val * y.val < 2 ^ 193 := by
    rcases small with h | h
    · exact (Nat.mul_lt_mul_of_lt_of_lt h hy : _ < 2 ^ 65 * 2 ^ 128)
    · exact (Nat.mul_lt_mul_of_lt_of_lt hx h : _ < 2 ^ 128 * 2 ^ 65)
  have := two_pow_251_lt_PRIME
  rw [Felt.val_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, lt⟩

/-- In the zero-high arm use x1 * g0, otherwise x1 is forced to zero
and the cross term is x0 * g1. -/
theorem divides {z w g h u v hi : Felt}
    (hg : g.val < 2 ^ 128) (hh : h.val < 2 ^ 128)
    (hu : u.val < 2 ^ 128) (hv : v.val < 2 ^ 128)
    (mul : MulOK g u hi z)
    (eq : (h = 0 ∧ w = v * g + hi ∧ (v.val < 2 ^ 65 ∨ g.val < 2 ^ 65)) ∨
      (v = 0 ∧ w = u * h + hi ∧ (u.val < 2 ^ 65 ∨ h.val < 2 ^ 65))) :
    wideValue g h ∣ wideValue z w := by
  refine ⟨wideValue u v, ?_⟩
  unfold wideValue
  rw [expand, mul.2.2]
  have := two_pow_251_lt_PRIME
  have high := mul.1
  rcases eq with ⟨rfl, rfl, small⟩ | ⟨rfl, rfl, small⟩
  · obtain ⟨eq, lt⟩ := cross_product hv hg small
    rw [Felt.val_add, Nat.mod_eq_of_lt (by omega), eq, Nat.mul_comm v.val]
    simp only [Fin.val_zero, Nat.zero_mul]
    omega
  · obtain ⟨eq, lt⟩ := cross_product hu hh small
    rw [Felt.val_add, Nat.mod_eq_of_lt (by omega), eq, Nat.mul_comm u.val]
    simp only [Fin.val_zero, Nat.mul_zero]
    omega

end HairyCairoSpec.Refine.Inverse
