import HairyCairoSpec.Opt.Fold

/-! # A sum of two-limb products

The entire u256 result need not fit in the Cairo field. Sum the low
products there, split the result once, then add the high products to
the carry. The four runtime guards protect all source panic edges. -/

namespace HairyCairoSpec.Opt.Fold.Wide

open HairyCairoSpec

local notation "radix" => (2^128 : Nat)
private abbrev lift := Felt.ofNat'

/-- Low products before the final carry is extracted. -/
def lows (lo b n : Nat) : Nat := total (fun i => (lo+i)*b) n

/-- The checked source operations. At each iteration the high half of
the product includes the carry from multiplying its low half. -/
def checked (lo hi b : Nat) : Nat → Option (Nat × Nat)
  | 0 => some (0,0)
  | i+1 => do
    let (u,v) ← checked lo hi b i
    let x := (lo+i)*b
    let h := x/radix + hi*b
    let z := u + x%radix
    let w := v + h + z/radix
    guard (lo+i < radix && hi*b < radix && h < radix && w < radix)
    return (z%radix, w)

/-- The low sum wraps neither the field nor the bounded split.
Every prefix satisfies the same bound. -/
theorem low_bound {lo b n : Nat} (hl : lo < radix-2^16+1)
    (hb : b < 2^104) (hn : n < 2^16) : lows lo b n < 2^248 := by
  have h : lows lo b n ≤ n * 2^232 := by
    apply total_bound
    intro i hi
    have p := Nat.mul_le_mul (show lo+i ≤ radix by omega) (show b ≤ 2^104 by omega)
    exact p
  have := Nat.mul_le_mul_right (2^232) (show n ≤ 2^16-1 by omega)
  omega

/-- The high products leave room for the final carry. -/
theorem high_bound {hi b n : Nat} (hh : hi < 2^7)
    (hb : b < 2^104) (hn : n < 2^16) : n*(hi*b) < 2^127 := by
  have h : hi*b ≤ 2^111 :=
    by
      have p := Nat.mul_le_mul (show hi ≤ 2^7 by omega) (show b ≤ 2^104 by omega)
      exact p
  have := Nat.mul_le_mul (show n ≤ 2^16-1 by omega) h
  omega

/-- Both carry arms have the same decomposition, and none of the
discarded overflow paths is reachable in the fast domain. -/
theorem safe {lo hi b n : Nat} (hl : lo < radix-2^16+1)
    (hh : hi < 2^7) (hb : b < 2^104) (hn : n < 2^16) :
    checked lo hi b n = some (lows lo b n % radix, lows lo b n / radix + n*(hi*b)) := by
  induction n with
  | zero => simp [checked, lows, total]
  | succ n ih =>
    let x := (lo+n)*b
    let y := lows lo b n
    have step : lows lo b (n+1) = y + x := rfl
    have low : y+x < 2^248 := low_bound hl hb hn
    have high := high_bound hh hb hn
    rw [Nat.succ_mul] at high
    have ha : lo+n < radix := by omega
    have hp : hi*b < radix := by omega
    have hq : x/radix + hi*b < radix := by omega
    have quo : y/radix + n*(hi*b) + (x/radix+hi*b) + (y%radix+x%radix)/radix =
        (y+x)/radix + (n+1)*(hi*b) := by
      rw [Nat.succ_mul]
      omega
    have ok : (y+x)/radix + (n+1)*(hi*b) < radix := by rw [Nat.succ_mul]; omega
    rw [checked, ih (by omega), step]
    simp [ha, hp, hq, quo, ok, guard, x, y]

private theorem lift_add (x y : Nat) : lift (x+y) = lift x + lift y := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.add_mod]

private theorem lift_mul (x y : Nat) : lift (x*y) = lift x * lift y := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.mul_mod]

/-- An assertion against twice the sum determines it uniquely, even
if the doubled value itself wraps in the field. -/
theorem twice (lo b n : Nat) :
    lift (lows lo b n) * 2 = lift n * (lift lo * 2 + (lift n - 1)) * lift b := by
  induction n with
  | zero => rw [lows, total, show lift 0 = (0:Felt) from rfl]; grind
  | succ n ih =>
    unfold lows at *
    rw [total]
    simp only [lift_add, lift_mul, show lift 1 = 1 by decide]
    grind

/-- The shifted quotient range cell is essential. Without it, an
alternative split can satisfy the same equation modulo the field. -/
theorem split_unique {x q r : Nat} (hx : x < 2^248) (hq : q < radix) (hr : r < radix)
    (hc : (lift q + lift (radix-2^120)).val < radix)
    (he : lift x = lift q * lift radix + lift r) : q = x/radix ∧ r = x%radix := by
  have hp := two_pow_251_lt_PRIME
  have h := (guard_true hq (show 2^120 ≤ radix by decide)).mp hc
  have v := congrArg Fin.val he
  simp only [Felt.val_add, Felt.val_mul, Felt.val_ofNat'] at v
  rw [Nat.mod_eq_of_lt (show x < PRIME by omega), Nat.mod_eq_of_lt (show q < PRIME by omega),
      Nat.mod_eq_of_lt (show radix < PRIME by omega), Nat.mod_eq_of_lt (show q*radix < PRIME by omega),
      Nat.mod_eq_of_lt (show r < PRIME by omega), Nat.mod_eq_of_lt (show q*radix+r < PRIME by omega)] at v
  omega

/-- Refinement of a successful guarded run, including both constrained
outputs of the division hint and the final high-limb field addition. -/
theorem refine {lo hi b n q r : Nat}
    (hl : lo < radix-2^16+1) (hh : hi < 2^7) (hb : b < 2^104) (hn : n < 2^16)
    (hq : q < radix) (hr : r < radix) (hc : (lift q + lift (radix-2^120)).val < radix)
    (he : lift n * (lift lo * 2 + (lift n - 1)) * lift b = (lift q * lift radix + lift r) * 2) :
    checked lo hi b n = some (r, (lift q + lift n * (lift hi * lift b)).val) := by
  have inv : Felt.inverse? 2 = some (Felt.ofNat' ((PRIME+1)/2)) := by decide +kernel
  rw [← twice] at he
  have split := congrArg (fun a => a * Felt.ofNat' ((PRIME+1)/2)) he
  simp only [Fin.mul_assoc, Felt.inverse?_sound inv, Fin.mul_one] at split
  have low := low_bound hl hb hn
  have high := high_bound hh hb hn
  obtain ⟨h₁,h₂⟩ := split_unique low hq hr hc split
  have := two_pow_251_lt_PRIME
  rw [safe hl hh hb hn, ← lift_mul, ← lift_mul, ← lift_add,
      Felt.val_ofNat', Nat.mod_eq_of_lt (show q+n*(hi*b) < PRIME by omega), h₁, h₂]

end HairyCairoSpec.Opt.Fold.Wide
