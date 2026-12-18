import HairyCairoSpec.Opt.Power
import HairyCairoSpec.Opt.Division

/-! # Affine recurrences with a checked u32 multiply and add

Repeated squaring is done at compile time modulo the original divisor.
The input count is opaque. A chain of at most 32 constrained digits,
ending at zero, fixes the iteration count uniquely. The bit transitions
may defer reductions across at most three steps. -/

namespace HairyCairoSpec.Opt.Fold

open HairyCairoSpec
open Power (digit steps binaryStep)

/-- A single modular transition. -/
def affine (m a b x : Nat) : Nat := (a*x+b)%m

/-- Source checks before taking the residue. -/
def checkedRec (m a b : Nat) : Nat → Nat → Option Nat
  | 0, x => some x
  | n+1, x => do
    guard (a*x < 2^32 && a*x+b < 2^32 && 0 < m)
    checkedRec m a b n (affine m a b x)

/-- The input guard and compile-time check justify every step. -/
theorem rec_safe (m a b n x : Nat) (hx : x < m) (hu : a*(m-1)+b < 2^32) :
    checkedRec m a b n x = some (steps (affine m a b) n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have := Nat.mul_le_mul_left a (show x ≤ m-1 by omega)
    have h1 : a*x < 2^32 := by omega
    have h2 : a*x+b < 2^32 := by omega
    have hm : 0 < m := by omega
    simp [checkedRec,guard,h1,h2,hm,steps]
    exact ih _ (Nat.mod_lt _ hm)

/-- A queued transition can operate on a noncanonical representative. -/
theorem reduce_before (m a b x : Nat) : affine m a b (x%m) = affine m a b x := by
  unfold affine
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]

/-- Reducing both coefficients does not affect the map. -/
theorem reduce_coefficients (m a b : Nat) : affine m (a%m) (b%m) = affine m a b := by
  funext x
  unfold affine
  rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

/-- Composition for the next bit. -/
theorem square_map (m a b : Nat) :
    affine m ((a*a)%m) ((a*b+b)%m) = fun x => affine m a b (affine m a b x) := by
  rw [reduce_coefficients]
  funext x
  change _ = affine m a b ((a*x+b)%m)
  rw [reduce_before]
  unfold affine
  congr 1
  grind

/-- The pending value grows by at most one digit in base m per bit. -/
theorem grow (a b m x j : Nat) (ha : a < m) (hb : b < m) (hx : x < m^j) :
    a*x+b < m^(j+1) := by
  have h := Nat.mul_le_mul_right x (Nat.le_of_lt ha)
  have p := Nat.mul_le_mul_left m hx
  rw [Nat.pow_succ, Nat.mul_comm (m^j)]
  rw [Nat.mul_succ] at p
  omega

/-- A reduction after three bits starts with a genuine u128 integer. -/
theorem batch_fits (m x j : Nat) (hm : 0 < m) (hu : m < 2^32)
    (hx : x < m^j) (hj : j ≤ 4) : x < 2^128 := by
  have := Nat.pow_le_pow_right hm hj
  have := Nat.pow_le_pow_left (Nat.le_of_lt hu) 4
  omega

/-- A successful binary trace, recording the actual field constraints
on hinted bits and quotient cells. The carried state is viewed modulo m,
whether or not the implementation has reduced it yet. -/
inductive Bits (m : Nat) : Nat → Felt → Nat → Nat → Nat → Nat → Prop where
  /-- The unused high bits are zero. -/
  | done (r a b x : Nat) : Bits m r 0 a b x (x%m)
  /-- The nonzero bit arm checks one explicitly. -/
  | more {r : Nat} {q q' : Felt} {a b x z : Nat} {bit : Bool}
      (eq : q = q' + q' + Felt.ofNat' (digit bit))
      (rest : Bits m r q' ((a*a)%m) ((a*b+b)%m) (if bit then a*x+b else x) z) :
      Bits m (r+1) q a b x z
  /-- A validated remainder can replace a pending value. -/
  | reduce {r : Nat} {q : Felt} {a b x z : Nat}
      (rest : Bits m r q a b (x%m) z) : Bits m r q a b x z

/-- Terminal zero makes alternative field decompositions impossible. -/
theorem bits_sound {m r a b x z : Nat} {q : Felt} (t : Bits m r q a b x z)
    (hr : r ≤ 32) :
    q.val < 2^r ∧ z = steps (affine m a b) q.val (x%m) := by
  induction t with
  | done r a b x =>
    change 0 < 2^r ∧ _
    exact ⟨Nat.pow_pos (by decide), rfl⟩
  | @more r q q' a b x z bit eq _ ih =>
    obtain ⟨small, out⟩ := ih (by omega)
    have hp := two_pow_251_lt_PRIME
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 32 by omega)
    have hb : digit bit ≤ 1 := by cases bit <;> decide
    have bound : q.val = 2*q'.val + digit bit := by
      rw [eq,Felt.val_add,Felt.val_add_of_lt (by omega), Felt.val_ofNat',
          Nat.mod_eq_of_lt (show digit bit < PRIME by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    constructor
    · rw [Nat.pow_succ]; omega
    · rw [bound,← binaryStep]
      rw [square_map] at out
      cases bit
      · exact out
      · simp only [ite_true, reduce_before]
        exact out
  | reduce _ ih =>
    rw [Nat.mod_mod] at ih
    exact ih hr

/-- Every permitted digit length admits witnesses, including padding
with leading zero bits. Reductions preserve the remaining computation. -/
theorem bits_total (m r n a b x : Nat) (hn : n < 2^r) (hr : r ≤ 32) :
    ∃ z, Bits m r (Felt.ofNat' n) a b x z := by
  induction r generalizing a b n x with
  | zero =>
    have h : n = 0 := by simp at hn; omega
    subst n
    exact ⟨_, .done 0 a b x⟩
  | succ r ih =>
    let bit := n%2 == 1
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have hp := two_pow_251_lt_PRIME
    have rem : digit bit = n%2 := by
      unfold bit digit
      split <;> simp_all only [beq_iff_eq] <;> omega
    have eq : Felt.ofNat' n = Felt.ofNat' (n/2) + Felt.ofNat' (n/2) + Felt.ofNat' (digit bit) := by
      apply Fin.ext
      simp only [Felt.val_add,Felt.val_ofNat', rem]
      rw [Nat.mod_eq_of_lt (show n < PRIME by omega),
          Nat.mod_eq_of_lt (show n/2 < PRIME by omega),
          Nat.mod_eq_of_lt (show n/2+n/2 < PRIME by omega),
          Nat.mod_eq_of_lt (show n%2 < PRIME by omega),
          Nat.mod_eq_of_lt (show n/2+n/2+n%2 < PRIME by omega)]
      omega
    obtain ⟨z,rest⟩ := ih (n/2) ((a*a)%m) ((a*b+b)%m) (if bit then a*x+b else x)
      (by rw [Nat.pow_succ] at hn; omega) (by omega)
    exact ⟨z,.more eq rest⟩

/-- Soundness for the u32 loop with a guarded seed. -/
theorem recurrence_refine (m a b x n z : Nat) (hx : x < m) (hu : a*(m-1)+b < 2^32)
    (hn : n < 2^32) (t : Bits m 32 (Felt.ofNat' n) (a%m) (b%m) x z) :
    checkedRec m a b n x = some z := by
  have hp := two_pow_251_lt_PRIME
  have out := (bits_sound t (by decide)).2
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (show n < PRIME by omega), reduce_coefficients,
      Nat.mod_eq_of_lt hx] at out
  rw [rec_safe _ _ _ _ _ hx hu, out]

end HairyCairoSpec.Opt.Fold
