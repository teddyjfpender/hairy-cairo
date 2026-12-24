theorem proof : Goal := by
  refine Computes.of_tree (by decide) (by operation_tree) fun xs view given ins => ?_
  match xs, given with
  | [«v»], given =>
  operation_facts [code, impl, meaning] at given ins
  rintro e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ ⟨⟨r₀, r₁⟩, r₂⟩
  rw [← e₁, e₀] at r₀
  rw [← e₄] at r₁
  rw [← e₇] at r₂
  have prime := PRIME_eq
  have vv : ((Felt.ofInt v).val : Int) = v := by
    rw [Felt.val_ofInt_of_nonneg given.1 (by omega)]; omega
  have shift : (Felt.ofInt 340282366920938463463374607427473244160).val = 2 ^ 128 - 2 ^ 32 := by
    decide
  have root := (view.tmp 5).isLt
  have twice : (view.tmp 5 + view.tmp 5).val = ((view.tmp 4).val + (view.tmp 2).val) % PRIME := by
    rw [← e₅, e₆, Felt.val_add]
  rw [Felt.val_add] at twice
  rw [Felt.val_add, shift] at r₀
  -- A root `-s` passes the first check, but then `2r - rest` is not small.
  have small : (view.tmp 5).val < 2 ^ 32 := by
    rw [Nat.mod_eq_of_lt (a := (view.tmp 4).val + _) (by omega)] at twice
    refine Nat.lt_of_not_le fun large => ?_
    have wraps : PRIME ≤ (view.tmp 5).val + (2 ^ 128 - 2 ^ 32) := by
      refine Nat.le_of_not_lt fun fits => ?_
      rw [Nat.mod_eq_of_lt fits] at r₀; omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at twice
    omega
  have square : (view.tmp 1).val = (view.tmp 5).val * (view.tmp 5).val := by
    rw [e₂, mul_val small small (by decide)]
  have bound : (view.tmp 5).val * (view.tmp 5).val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' small small
  have total : (Felt.ofInt v).val = (view.tmp 2).val + (view.tmp 5).val * (view.tmp 5).val := by
    rw [e₃, Felt.val_add_of_lt (by omega), square]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at twice
  rw [← vv, total]
  generalize (view.tmp 5).val = r at *
  have next : ((r : Int) + 1) * (r + 1) = r * r + (r + r) + 1 := by
    rw [Int.add_mul, Int.mul_add]; omega
  rw [next]
  have cast : ((r * r : Nat) : Int) = r * r := Int.natCast_mul r r
  omega
