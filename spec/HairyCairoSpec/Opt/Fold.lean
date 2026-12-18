import HairyCairoSpec.Felt

/-! # Arithmetic of guarded integer folds

A guard must establish safety for every discarded overflow path. The
summation identity is an equality in the Cairo field, even when a
coefficient or an intermediate product is larger than the field. -/

namespace HairyCairoSpec.Opt.Fold

open HairyCairoSpec

private abbrev lift := Felt.ofNat'

private theorem lift_add (x y : Nat) : lift (x + y) = lift x + lift y := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.add_mod]

private theorem lift_mul (x y : Nat) : lift (x * y) = lift x * lift y := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.mul_mod]

/-- The value placed in the true arm's range check cell. This is also
the constraint used to bound the remainder of a division hint. -/
theorem guard_true {v k : Nat} (hv : v < 2^128) (hk : k ≤ 2^128) :
    (lift v + lift (2^128-k)).val < 2^128 ↔ v < k := by
  have hp := two_pow_251_lt_PRIME
  have hv' : (lift v).val = v := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hk' : (lift (2^128-k)).val = 2^128-k := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [Felt.val_add, hv', hk', Nat.mod_eq_of_lt (by omega)]
  omega

/-- A negative difference wraps far above the range check limit. The
fallback arm is possible exactly when the fast arm is not. -/
theorem guard_false {v k : Nat} (hv : v < 2^128) (hk : 0 < k) (hu : k ≤ 2^128) :
    (lift v + Felt.ofInt (-(k : Int))).val < 2^128 ↔ k ≤ v := by
  have hp := two_pow_251_lt_PRIME
  have hv' : (lift v).val = v := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [Felt.val_add, hv', Felt.val_ofInt_of_neg (by omega) (by omega), PRIME_eq]
  omega

/-- Both operands of the guard fit in the comparison domain even when
the original source would panic on its first iteration. -/
theorem top_fits {s b n : Nat} (hs : s < 2^64) (hb : b < 2^64) (hn : n < 2^64) :
    s*(n-1)+b < 2^128 := by
  have := Nat.mul_le_mul (show s ≤ 2^64-1 by omega) (show n-1 ≤ 2^64-1 by omega)
  omega

/-- The division in the length threshold is evaluated at compile time. -/
theorem length_limit {n d w : Nat} (hd : 0 < d) :
    n < (2^w-1)/d+1 ↔ n*d < 2^w := by
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
  have h : 0 < 2^w := Nat.pow_pos (by decide)
  omega

/-- Sum over the half-open range starting at zero. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- Six times the sum of a quadratic, in Horner form. -/
def numerator (a b c n : Felt) : Felt :=
  n * (((2 * c * n + 3 * b - 3 * c) * n + 6 * a) - 3 * b + c)

/-- Each next term is the finite difference of the numerator divided by six. -/
theorem quadratic (a b c n : Nat) :
    lift (total (fun i => a + b * i + c * i * i) n) * 6 =
      numerator (lift a) (lift b) (lift c) (lift n) := by
  induction n with
  | zero => rw [total, show lift 0 = (0:Felt) from rfl, numerator]; grind
  | succ n ih =>
    rw [total, lift_add]
    simp only [numerator, lift_add, lift_mul, show lift 1 = 1 by decide] at ih ⊢
    grind

/-- Source terms before addition to the checked accumulator. -/
def square (step base bias scale i : Nat) : Nat :=
  let x := step * i + base
  (x * x + bias) * scale

/-- The source with explicit checks on the linear expression, its square,
the biased term, the wide product and every partial sum. -/
def checkedSquare (step base bias scale : Nat) : Nat → Option Nat
  | 0 => some 0
  | i+1 => do
    let acc ← checkedSquare step base bias scale i
    let x := step * i + base
    let v := square step base bias scale i
    guard (step * i < 2^64 && x < 2^64 && x*x < 2^64 && x*x+bias < 2^64 &&
           v < 2^128 && acc+v < 2^128)
    return acc + v

/-- Bound a partial sum using a uniform bound on its terms. -/
theorem total_bound (f : Nat → Nat) (bound n : Nat)
    (h : ∀ i, i < n → f i ≤ bound) : total f n ≤ n * bound := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

/-- A single check of the largest argument proves all the narrow operations safe. -/
theorem linear_bound (step base bias n : Nat) (hb : bias < 2^32)
    (hx : step * (n-1) + base < 2^32) (i : Nat) (hi : i < n) :
    let x := step * i + base
    x < 2^64 ∧ x*x+bias < 2^64 := by
  let x := step * i + base
  have hl := Nat.mul_le_mul_left step (show i ≤ n-1 by omega)
  have hu : x ≤ 2^32-1 := by unfold x; omega
  have := Nat.mul_le_mul hu hu
  change x < 2^64 ∧ x*x+bias < 2^64
  omega

/-- A runtime bound on the length and largest argument implies that every
iteration, including all intermediate arithmetic checks, succeeds. -/
theorem square_safe (step base bias scale n : Nat) (hb : bias < 2^32)
    (hx : step * (n-1) + base < 2^32) (hs : n * scale < 2^64) :
    checkedSquare step base bias scale n = some (total (square step base bias scale) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let f := square step base bias scale
    have bound (i : Nat) (hi : i < n+1) : f i ≤ 2^64 * scale := by
      exact Nat.mul_le_mul_right scale (Nat.le_of_lt (linear_bound step base bias (n+1) hb hx i hi).2)
    have acc := total_bound f _ (n+1) bound
    have size : (n+1) * (2^64 * scale) < 2^128 := by
      rw [Nat.mul_comm (2^64) scale, ← Nat.mul_assoc]
      have := Nat.mul_le_mul_right (2^64) (show (n+1)*scale ≤ 2^64-1 by omega)
      omega
    have final := Nat.lt_of_le_of_lt acc size
    have term : total f n + f n < 2^128 := final
    have lim := linear_bound step base bias (n+1) hb hx n (by omega)
    have prev := Nat.mul_le_mul_left step (show n-1 ≤ n+1-1 by omega)
    have earlier := ih (by omega) (by rw [Nat.succ_mul] at hs; omega)
    rw [checkedSquare, earlier, total]
    have h₁ : step*n < 2^64 := by omega
    have h₂ : (step*n+base)*(step*n+base) < 2^64 := by omega
    have h₃ : f n < 2^128 := by omega
    simp [h₁, lim.1, lim.2, h₂, h₃, term, f, guard]

/-- Exact division by six in the field recovers the natural checked sum. -/
theorem square_refine (step base bias scale n : Nat) (hb : bias < 2^32)
    (hx : step * (n-1) + base < 2^32) (hs : n * scale < 2^64) :
    let a := (base * base + bias) * scale
    let b := 2 * step * base * scale
    let c := step * step * scale
    Felt.div? (numerator (lift a) (lift b) (lift c) (lift n)) 6 =
      (checkedSquare step base bias scale n).map lift := by
  intro a b c
  have expand : square step base bias scale = fun i => a + b * i + c * i * i := by
    funext i
    simp only [square, a, b, c]
    grind
  rw [square_safe _ _ _ _ _ hb hx hs, expand, ← quadratic]
  have h : Felt.inverse? 6 = some (Felt.ofNat' ((PRIME+1)/6)) := by decide +kernel
  simp only [Felt.div?, h, Option.map, Fin.mul_assoc, Felt.inverse?_sound h, Fin.mul_one]

end HairyCairoSpec.Opt.Fold
