/-- An input as a natural number. -/
private theorem word {x : Int} (h : 0 ≤ x ∧ x < 18446744073709551616) :
    ∃ n : Nat, x = n ∧ n < 2 ^ 64 ∧ (Felt.ofInt x).val = n := by
  have prime := PRIME_eq
  exact ⟨x.toNat, by omega, by omega, Felt.val_ofInt_of_nonneg h.1 (by omega)⟩

theorem proof : Goal := by
  refine Computes.of_tree (by decide) (by operation_tree) fun xs v given ins => ?_
  match xs, given with
  | [«a», «b»], given =>
  operation_facts [code, impl, meaning] at given ins
  obtain ⟨ga, gb, nonzero⟩ := given
  obtain ⟨m, rfl, hm, va⟩ := word ga
  obtain ⟨n, rfl, hn, vb⟩ := word gb
  rintro e₀ e₁ e₂ e₃ e₄ e₅ e₆ ⟨⟨r₀, r₁⟩, r₂⟩
  rw [← e₀] at r₀
  rw [← e₁] at r₁
  rw [← e₄] at r₂
  have prime := PRIME_eq
  have one : (Felt.ofInt 1).val = 1 := by decide
  -- The product does not wrap, and neither do the sums.
  have product : (v.tmp 2).val = (v.tmp 3).val * n := by
    rw [e₅, mul_val r₀ (n := 2 ^ 64) (by omega) (by decide), vb]
  have small : (v.tmp 3).val * n < 2 ^ 128 * 2 ^ 64 := Nat.mul_lt_mul'' r₀ hn
  have above : (v.tmp 0).val = (v.tmp 4).val + 1 := by
    rw [e₂, Felt.val_add_of_lt (by omega), one]
  have gap : n = (v.tmp 1).val + (v.tmp 0).val := by
    rw [← vb, e₃, Felt.val_add_of_lt (by omega)]
  have total : m = (v.tmp 3).val * n + (v.tmp 4).val := by
    rw [← va, e₆, Felt.val_add_of_lt (by omega), product]
  have less : (v.tmp 4).val < n := by omega
  have quotient : m / n = (v.tmp 3).val := by
    rw [total, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt less, Nat.add_zero]
  have rest : m % n = (v.tmp 4).val := by
    rw [total, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt less]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg n),
    Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg n), ← Int.natCast_ediv, ← Int.natCast_emod,
    quotient, rest]
  have fits : (v.tmp 3).val ≤ (v.tmp 3).val * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
  · exact Fin.ext (by rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; omega)
  · exact Fin.ext (by rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; omega)
