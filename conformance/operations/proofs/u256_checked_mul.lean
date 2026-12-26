import HairyCairoSpec.Refine.Field

/-! ## The arithmetic of `u256_checked_mul`

`hc op` puts this behind the code and the goal that it writes. The file does not compile alone. -/

private theorem twice {high x : Nat} (h : high * 2 ^ 64 = x) : high * 2 ^ 128 = x * 2 ^ 64 := by
  rw [← h, Nat.mul_assoc]

private theorem negative {x y p k : Nat} (h : x + y = k + p) (hy : y ≤ p) : x = p - y + k := by
  omega

private theorem back_down {p a y low : Nat} (hy : y ≤ 2 ^ 128) (hl : low < 2 ^ 128)
    (room : 2 ^ 193 < p) (ha : a < 2 ^ 192) (h : a = (p - y + low) % p) : a + y = low := by
  by_cases again : low < y
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [show p - y + low = low - y + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- The carry between the two halves can be negative, down to `-2^64`. Its range check allows
nothing else. -/
private theorem carries {p a b high low carry : Nat}
    (hp : p = 3618502788666131213697322783095070105623107215331596699973092056135872020481)
    (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) (r₃ : low < 2 ^ 128) (r₄ : high < 2 ^ 128)
    (hc : carry < p) (h₁ : high * 2 ^ 64 = (carry + b) % p) (h₂ : (carry + 2 ^ 64) % p < 2 ^ 128)
    (h₃ : a = (carry * 2 ^ 64 % p + low) % p) :
    b * 2 ^ 64 + a = high * 2 ^ 128 + low := by
  by_cases wraps : carry + 2 ^ 64 < p
  · rw [Nat.mod_eq_of_lt wraps] at h₂
    rw [Nat.mod_eq_of_lt (by omega)] at h₁
    rw [Nat.mod_eq_of_lt (a := carry * 2 ^ 64) (by omega), Nat.mod_eq_of_lt (by omega)] at h₃
    rw [h₃, twice h₁, Nat.add_mul, Nat.add_left_comm, Nat.add_assoc]
  · obtain ⟨t, ht⟩ : ∃ t, carry + t = p := ⟨p - carry, by omega⟩
    have small : t ≤ 2 ^ 64 := by omega
    have moved : t * 2 ^ 64 ≤ 2 ^ 128 := Nat.mul_le_mul_right (2 ^ 64) small
    have shifted : carry * 2 ^ 64 % p = p - t * 2 ^ 64 := by
      have whole : carry * 2 ^ 64 + t * 2 ^ 64 = p * (2 ^ 64 - 1) + p := by
        rw [← Nat.add_mul, ht]; exact Nat.mul_succ p (2 ^ 64 - 1)
      rw [negative whole (Nat.le_trans moved (by omega)), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [shifted] at h₃
    have borrow : t ≤ b := by
      refine Nat.le_of_not_lt fun less => ?_
      rw [Nat.mod_eq_of_lt (by omega)] at h₁
      omega
    have h₁ : high * 2 ^ 64 = b - t := by
      rw [h₁, show carry + b = b - t + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h₃ : a + t * 2 ^ 64 = low := back_down moved r₃ (by omega) (by omega) h₃
    have h₄ := twice h₁
    have h₅ : b * 2 ^ 64 = (b - t) * 2 ^ 64 + t * 2 ^ 64 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel borrow]
    rw [h₄, h₅, ← h₃, Nat.add_assoc, Nat.add_comm a]

/-- The split of `s`, and the product with the low half. -/
private theorem low_product {s l0 s0 s1 small upper a b c carry biased d low high : Felt}
    (hs : s.val < 2 ^ 128) (hl : l0.val < 2 ^ 128)
    (e₁ : small = s0 + Felt.ofInt 340282366920938463444927863358058659840)
    (e₂ : upper = s1 * Felt.ofInt 18446744073709551616) (e₃ : s = upper + s0)
    (e₄ : a = s0 * l0) (e₅ : b = s1 * l0) (e₆ : c = high * Felt.ofInt 18446744073709551616)
    (e₇ : c = carry + b) (e₈ : biased = carry + Felt.ofInt 18446744073709551616)
    (e₉ : d = carry * Felt.ofInt 18446744073709551616) (e₁₀ : a = d + low)
    (r₀ : s0.val < 2 ^ 128) (r₁ : s1.val < 2 ^ 128) (r₂ : small.val < 2 ^ 128)
    (r₃ : low.val < 2 ^ 128) (r₄ : high.val < 2 ^ 128) (r₅ : biased.val < 2 ^ 128) :
    s0.val < 2 ^ 64 ∧ s1.val < 2 ^ 64 ∧ s.val = s1.val * 2 ^ 64 + s0.val ∧
      s.val * l0.val = high.val * 2 ^ 128 + low.val := by
  have two : (Felt.ofInt 18446744073709551616).val = 2 ^ 64 := by decide
  have gap : (Felt.ofInt 340282366920938463444927863358058659840).val = 2 ^ 128 - 2 ^ 64 := by
    decide
  have prime := PRIME_eq
  have h₀ : s0.val < 2 ^ 64 := by
    rw [e₁, Felt.val_add, gap] at r₂; simp only [PRIME_eq] at r₂; omega
  have v₂ : upper.val = s1.val * 2 ^ 64 := by
    rw [e₂, mul_val r₁ (n := 2 ^ 64 + 1) (by omega) (by decide), two]
  have v₃ : s.val = s1.val * 2 ^ 64 + s0.val := by
    rw [e₃, Felt.val_add_of_lt (by omega), v₂]
  have h₁ : s1.val < 2 ^ 64 := by omega
  have v₄ : a.val = s0.val * l0.val := by rw [e₄, mul_val h₀ hl (by decide)]
  have v₅ : b.val = s1.val * l0.val := by rw [e₅, mul_val h₁ hl (by decide)]
  have v₆ : c.val = high.val * 2 ^ 64 := by
    rw [e₆, mul_val r₄ (n := 2 ^ 64 + 1) (by omega) (by decide), two]
  have v₇ : c.val = (carry.val + b.val) % PRIME := by rw [e₇, Felt.val_add]
  have v₈ : biased.val = (carry.val + 2 ^ 64) % PRIME := by rw [e₈, Felt.val_add, two]
  have v₉ : d.val = carry.val * 2 ^ 64 % PRIME := by rw [e₉, Felt.val_mul, two]
  have v₁₀ : a.val = (d.val + low.val) % PRIME := by rw [e₁₀, Felt.val_add]
  have ba : s0.val * l0.val < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul'' h₀ hl
  have bb : s1.val * l0.val < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul'' h₁ hl
  refine ⟨h₀, h₁, v₃, ?_⟩
  have split : s.val * l0.val = s1.val * l0.val * 2 ^ 64 + s0.val * l0.val := by
    rw [v₃, Nat.add_mul, Nat.mul_right_comm]
  rw [split, ← v₄, ← v₅]
  exact carries prime (by omega) (by omega) r₃ r₄ carry.isLt (v₆ ▸ v₇) (v₈ ▸ r₅) (v₉ ▸ v₁₀)

/-- The sum `s * l1 + high`, as `2^64 * e + g`. -/
private theorem high_product {s l1 s0 s1 high e f g : Felt} (hl : l1.val < 2 ^ 128)
    (h₀ : s0.val < 2 ^ 64) (h₁ : s1.val < 2 ^ 64) (r₄ : high.val < 2 ^ 128)
    (split : s.val = s1.val * 2 ^ 64 + s0.val)
    (e₁ : e = s1 * l1) (e₂ : f = s0 * l1) (e₃ : g = f + high) :
    e.val < 2 ^ 192 ∧ g.val < 2 ^ 193 ∧ s.val * l1.val + high.val = e.val * 2 ^ 64 + g.val := by
  have prime := PRIME_eq
  have v₁ : e.val = s1.val * l1.val := by rw [e₁, mul_val h₁ hl (by decide)]
  have v₂ : f.val = s0.val * l1.val := by rw [e₂, mul_val h₀ hl (by decide)]
  have b₁ : s1.val * l1.val < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul'' h₁ hl
  have b₂ : s0.val * l1.val < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul'' h₀ hl
  have v₃ : g.val = f.val + high.val := by rw [e₃, Felt.val_add_of_lt (by omega)]
  rw [split, Nat.add_mul, Nat.mul_right_comm, ← v₁, ← v₂]
  omega

/-- The branch without overflow. -/
private theorem fits {e g n top : Felt} (he : e.val < 2 ^ 128) (hg : g.val < 2 ^ 193)
    (e₁ : n = e * Felt.ofInt 18446744073709551616) (e₂ : top = n + g) :
    top.val = e.val * 2 ^ 64 + g.val := by
  have two : (Felt.ofInt 18446744073709551616).val = 2 ^ 64 := by decide
  have prime := PRIME_eq
  have v₁ : n.val = e.val * 2 ^ 64 := by
    rw [e₁, mul_val he (n := 2 ^ 64 + 1) (by omega) (by decide), two]
  rw [e₂, Felt.val_add_of_lt (by omega), v₁]

/-- The branch with overflow. -/
private theorem overflows {e g q1 t1 i j q2 t2 m less : Felt} (he : e.val < 2 ^ 192)
    (r₁ : q1.val < 2 ^ 128) (r₂ : t1.val < 2 ^ 128)
    (r₃ : t2.val < 2 ^ 128) (r₄ : less.val < 2 ^ 128)
    (e₁ : i = q1 * Felt.ofInt 18446744073709551616) (e₂ : g = i + t1) (e₃ : j = e + q1)
    (e₄ : m = q2 * Felt.ofInt 18446744073709551616) (e₅ : j = m + t2)
    (e₆ : q2 = less + Felt.ofInt 1) : 2 ^ 128 ≤ e.val * 2 ^ 64 + g.val := by
  have two : (Felt.ofInt 18446744073709551616).val = 2 ^ 64 := by decide
  have one : (Felt.ofInt 1).val = 1 := by decide
  have prime := PRIME_eq
  have v₁ : i.val = q1.val * 2 ^ 64 := by
    rw [e₁, mul_val r₁ (n := 2 ^ 64 + 1) (by omega) (by decide), two]
  have v₂ : g.val = i.val + t1.val := by rw [e₂, Felt.val_add_of_lt (by omega)]
  have v₃ : j.val = e.val + q1.val := by rw [e₃, Felt.val_add_of_lt (by omega)]
  have v₆ : q2.val = less.val + 1 := by rw [e₆, Felt.val_add_of_lt (by omega), one]
  have v₄ : m.val = q2.val * 2 ^ 64 := by
    rw [e₄, mul_val (m := 2 ^ 128 + 1) (by omega) (n := 2 ^ 64 + 1) (by omega) (by decide), two]
  have v₅ : j.val = m.val + t2.val := by rw [e₅, Felt.val_add_of_lt (by omega)]
  omega

/-- The product from its parts, on integers. -/
private theorem parts {s l0 l1 low high top : Nat}
    (h₀ : s * l0 = high * 2 ^ 128 + low) (h₁ : s * l1 + high = top) :
    s * (l0 + l1 * 2 ^ 128) = top * 2 ^ 128 + low := by
  rw [Nat.mul_add, ← Nat.mul_assoc, h₀, ← h₁]; omega

/-- Both results of the product, for `s` times `l0 + l1 * 2^128`. The assertions are those of the
code in its order. -/
private theorem word {s l0 l1 s0 s1 small upper a b c carry biased d low high e f g : Felt}
    (hs : s.val < 2 ^ 128) (h₀ : l0.val < 2 ^ 128) (h₁ : l1.val < 2 ^ 128)
    (r₀ : s0.val < 2 ^ 128) (r₁ : s1.val < 2 ^ 128) (r₂ : small.val < 2 ^ 128)
    (r₃ : low.val < 2 ^ 128) (r₄ : high.val < 2 ^ 128) (r₅ : biased.val < 2 ^ 128)
    (e₁ : small = s0 + Felt.ofInt 340282366920938463444927863358058659840)
    (e₂ : upper = s1 * Felt.ofInt 18446744073709551616) (e₃ : s = upper + s0)
    (e₄ : a = s0 * l0) (e₅ : b = s1 * l0) (e₆ : c = high * Felt.ofInt 18446744073709551616)
    (e₇ : c = carry + b) (e₈ : biased = carry + Felt.ofInt 18446744073709551616)
    (e₉ : d = carry * Felt.ofInt 18446744073709551616) (e₁₀ : a = d + low)
    (e₁₁ : e = s1 * l1) (e₁₂ : f = s0 * l1) (e₁₃ : g = f + high) :
    e.val < 2 ^ 192 ∧ g.val < 2 ^ 193 ∧
      s.val * (l0.val + l1.val * 2 ^ 128) = (e.val * 2 ^ 64 + g.val) * 2 ^ 128 + low.val := by
  obtain ⟨a₀, a₁, split, first⟩ :=
    low_product hs h₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ r₀ r₁ r₂ r₃ r₄ r₅
  obtain ⟨b₀, b₁, second⟩ := high_product h₁ a₀ a₁ r₄ split e₁₁ e₁₂ e₁₃
  exact ⟨b₀, b₁, parts first second⟩

/-- An input below `2^128` as a field element. -/
private theorem word_val {x : Int} (h : 0 ≤ x ∧ x < 340282366920938463463374607431768211456) :
    ((Felt.ofInt x).val : Int) = x := by
  rw [Felt.val_ofInt_of_nonneg h.1 (by rw [PRIME_eq]; omega)]; omega

/-- What the branches claim, from the product on natural numbers. -/
private theorem results {r : Int} {low top : Felt} {n : Nat} (hl : low.val < 2 ^ 128)
    (h : r = ((n * 2 ^ 128 + low.val : Nat) : Int)) :
    (2 ^ 128 ≤ n → ¬r < 2 ^ 256) ∧
    (top.val = n → n < 2 ^ 128 → (r < 2 ^ 256 ∧ low = Felt.ofInt (r % 2 ^ 128) ∧
      top = Felt.ofInt (r / 2 ^ 128)) ∧
      (low.val : Int) < 2 ^ 128 ∧ (top.val : Int) < 2 ^ 128) := by
  have prime := PRIME_eq
  refine ⟨by omega, fun ht hn => ⟨⟨by omega, Fin.ext ?_, Fin.ext ?_⟩, by omega, by omega⟩⟩
  · rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; omega
  · rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; omega

private theorem input_small {x : Int}
    (h : 0 ≤ x ∧ x < 340282366920938463463374607431768211456) :
    (Felt.ofInt x).val < 2 ^ 128 := by
  have := word_val h; omega

private theorem zero_input {x : Int}
    (h : 0 ≤ x ∧ x < 340282366920938463463374607431768211456) (z : Felt.ofInt x = 0) :
    x = 0 := by
  rw [← word_val h, z]; rfl

/-- Two inputs of at least `2^128` have a product of at least `2^256`. -/
private theorem both_wide {a0 a1 b0 b1 : Int} (g₀ : 0 ≤ a0) (g₁ : 0 < a1) (g₂ : 0 ≤ b0)
    (g₃ : 0 < b1) :
    ¬(a0 + a1 * 340282366920938463463374607431768211456) *
        (b0 + b1 * 340282366920938463463374607431768211456) <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  have := Int.mul_le_mul
    (show 340282366920938463463374607431768211456 ≤
      a0 + a1 * 340282366920938463463374607431768211456 by omega)
    (show 340282366920938463463374607431768211456 ≤
      b0 + b1 * 340282366920938463463374607431768211456 by omega) (by decide) (by omega)
  omega

theorem proof : Goal := by
  refine Computes.of_tree (by decide) (by operation_tree) fun xs v given ins => ?_
  match xs, given with
  | [«a0», «a1», «b0», «b1»], given =>
  operation_facts [code, impl, meaning] at given ins
  obtain ⟨g₀, g₁, g₂, g₃⟩ := given
  have small_a0 := input_small g₀
  have small_a1 := input_small g₁
  have small_b0 := input_small g₂
  have small_b1 := input_small g₃
  refine fun both => ⟨fun zero => ⟨fun right => ?_, fun right => ?_⟩, fun wide => ?_⟩
  · intro c₀ c₁ e₁ c₂ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ c₃ c₄ c₅ e₁₁ e₁₂ e₁₃
    have value : (a0 + a1 * 340282366920938463463374607431768211456) *
        (b0 + b1 * 340282366920938463463374607431768211456) =
        ((Felt.ofInt b0).val * ((Felt.ofInt a0).val + (Felt.ofInt a1).val * 2 ^ 128) : Nat) := by
      have none : b1 = 0 := zero_input g₃ right
      rw [none, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.zero_mul, Int.add_zero, Int.mul_comm, word_val g₀, word_val g₁, word_val g₂]
      simp
    refine ⟨fun _ q₀ q₁ e₁₄ e₁₅ e₁₆ q₂ e₁₇ e₁₈ e₁₉ q₃ next => ⟨next, ?_⟩, fun _ q₀ e₁₄ e₁₅ q₁ => ?_⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨r₀, r₁⟩, r₂⟩, r₃⟩, r₄⟩, r₅⟩, r₆⟩, r₇⟩, r₈⟩, r₉⟩
      rw [← c₃] at r₃
      obtain ⟨he, -, all⟩ := word small_b0 small_a0 small_a1 (c₀ ▸ r₀) (c₁ ▸ r₁) (c₂ ▸ r₂) r₃ (c₄ ▸ r₄) (c₅ ▸ r₅)
        e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃
      exact (results (top := 0) r₃ (value.trans (congrArg _ all))).1
        (overflows he (q₀ ▸ r₆) (q₁ ▸ r₇) (q₂ ▸ r₈) (q₃ ▸ r₉) e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ e₁₉)
    · rintro ⟨⟨⟨⟨⟨⟨⟨r₀, r₁⟩, r₂⟩, r₃⟩, r₄⟩, r₅⟩, r₆⟩, r₇⟩
      rw [← c₃] at r₃
      rw [← q₀] at r₆
      rw [← q₁] at r₇
      obtain ⟨-, hg, all⟩ := word small_b0 small_a0 small_a1 (c₀ ▸ r₀) (c₁ ▸ r₁) (c₂ ▸ r₂) r₃ (c₄ ▸ r₄) (c₅ ▸ r₅)
        e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃
      have sum := fits r₆ hg e₁₄ e₁₅
      exact (results r₃ (value.trans (congrArg _ all))).2 sum (sum ▸ r₇)
  · replace right : Felt.ofInt a1 = 0 :=
      (Refine.CairoPrime.mul_zero (both.symm.trans zero)).resolve_right right
    intro c₀ c₁ e₁ c₂ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ c₃ c₄ c₅ e₁₁ e₁₂ e₁₃
    have value : (a0 + a1 * 340282366920938463463374607431768211456) *
        (b0 + b1 * 340282366920938463463374607431768211456) =
        ((Felt.ofInt a0).val * ((Felt.ofInt b0).val + (Felt.ofInt b1).val * 2 ^ 128) : Nat) := by
      have none : a1 = 0 := zero_input g₁ right
      rw [none, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.zero_mul, Int.add_zero, word_val g₀, word_val g₂, word_val g₃]
      simp
    refine ⟨fun _ q₀ q₁ e₁₄ e₁₅ e₁₆ q₂ e₁₇ e₁₈ e₁₉ q₃ next => ⟨next, ?_⟩, fun _ q₀ e₁₄ e₁₅ q₁ => ?_⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨r₀, r₁⟩, r₂⟩, r₃⟩, r₄⟩, r₅⟩, r₆⟩, r₇⟩, r₈⟩, r₉⟩
      rw [← c₃] at r₃
      obtain ⟨he, -, all⟩ := word small_a0 small_b0 small_b1 (c₀ ▸ r₀) (c₁ ▸ r₁) (c₂ ▸ r₂) r₃ (c₄ ▸ r₄) (c₅ ▸ r₅)
        e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃
      exact (results (top := 0) r₃ (value.trans (congrArg _ all))).1
        (overflows he (q₀ ▸ r₆) (q₁ ▸ r₇) (q₂ ▸ r₈) (q₃ ▸ r₉) e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ e₁₉)
    · rintro ⟨⟨⟨⟨⟨⟨⟨r₀, r₁⟩, r₂⟩, r₃⟩, r₄⟩, r₅⟩, r₆⟩, r₇⟩
      rw [← c₃] at r₃
      rw [← q₀] at r₆
      rw [← q₁] at r₇
      obtain ⟨-, hg, all⟩ := word small_a0 small_b0 small_b1 (c₀ ▸ r₀) (c₁ ▸ r₁) (c₂ ▸ r₂) r₃ (c₄ ▸ r₄) (c₅ ▸ r₅)
        e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃
      have sum := fits r₆ hg e₁₄ e₁₅
      exact (results r₃ (value.trans (congrArg _ all))).2 sum (sum ▸ r₇)
  · refine fun next => ⟨by rw [next]; exact (Fin.add_zero _).symm, fun _ => ?_⟩
    have nonzero : ∀ {x : Int}, Felt.ofInt x ≠ 0 → x ≠ 0 := fun h z => h (z ▸ rfl)
    have left : a1 ≠ 0 := nonzero fun h => wide (by rw [both, h, Fin.zero_mul])
    have right : b1 ≠ 0 := nonzero fun h => wide (by rw [both, h, Fin.mul_zero])
    exact both_wide g₀.1 (by omega) g₂.1 (by omega)
