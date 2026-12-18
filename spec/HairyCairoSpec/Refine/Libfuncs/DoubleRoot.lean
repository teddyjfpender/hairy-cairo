import HairyCairoSpec.Refine.Field
import HairyCairoSpec.Refine.Join
import HairyCairoSpec.Refine.Libfuncs.Guarantee
import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Sierra.Libfuncs.DoubleRoot

/-! # Checking the 256-bit square root

The two hinted root limbs need not be canonical base-2^64 digits. Only
their sum is bounded by 2^65. Recover the natural square in three partial
products, representing a signed carry by a biased unsigned value. The
high remainder bit is constrained by idempotence over the Cairo field.
Either path through the final fork proves the same strict upper bound.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace DoubleRoot

theorem product {a b : Felt} (ha : a.val < 2 ^ 65) (hb : b.val < 2 ^ 65) :
    (a * b).val = a.val * b.val ∧ a.val * b.val < 2 ^ 130 := by
  have bound : a.val * b.val < 2 ^ 130 :=
    (Nat.mul_lt_mul_of_lt_of_lt ha hb : _ < 2 ^ 65 * 2 ^ 65)
  have := two_pow_251_lt_PRIME
  rw [Felt.val_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, bound⟩

theorem swap (a b c : Felt) : a + b + c = a + c + b := by
  rw [Felt.add_assoc', Felt.add_assoc', show b + c = c + b by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_add, Nat.add_comm]]

/-- Eliminate the negative carry by adding an offset on both sides. -/
theorem bias (u x c k t : Felt) (eq : u - x = c * k) :
    u + t * k = (c + t) * k + x := by
  have expand : (c + t) * k = c * k + t * k := by
    rw [Fin.mul_comm, CairoPrime.mul_add, Fin.mul_comm k c, Fin.mul_comm k t]
  rw [expand, ← eq, swap _ (t * k), CairoPrime.sub_add]

/-- Lift all three digit equations without modular reduction. -/
theorem digits {x y a b r s c d : Felt}
    (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (ha : a.val < 2 ^ 65) (hb : b.val < 2 ^ 65)
    (hr : r.val < 2 ^ 128) (hs : s.val < 2)
    (hc : (c + Felt.ofInt (2 ^ 127)).val < 2 ^ 128)
    (hd : d.val < 2 ^ 128)
    (low : r + a * a - x = c * Felt.ofInt (2 ^ 64))
    (mid : c + a * b + a * b = d * Felt.ofInt (2 ^ 64))
    (top : y = d + s + b * b) :
    (a.val + b.val * 2 ^ 64) * (a.val + b.val * 2 ^ 64) + wideValue r s = wideValue x y := by
  have p := two_pow_251_lt_PRIME
  obtain ⟨aa, aa'⟩ := product ha ha
  obtain ⟨ab, ab'⟩ := product ha hb
  obtain ⟨bb, bb'⟩ := product hb hb
  have h₀ := congrArg Fin.val (bias _ _ _ _ (Felt.ofInt (2 ^ 127)) low)
  rw [Felt.val_add, Felt.val_add, aa, show (Felt.ofInt (2 ^ 127) * Felt.ofInt (2 ^ 64)).val =
    2 ^ 191 by decide, Felt.val_add, exact_scale64 hc] at h₀
  have mid' : c + Felt.ofInt (2 ^ 127) + a * b + a * b =
      d * Felt.ofInt (2 ^ 64) + Felt.ofInt (2 ^ 127) := by
    rw [swap c, swap (c + a * b), mid]
  have h₁ := congrArg Fin.val mid'
  rw [Felt.val_add, Felt.val_add, ab, Felt.val_add (d * Felt.ofInt (2 ^ 64)), exact_scale64 hd,
    show (Felt.ofInt (2 ^ 127)).val = 2 ^ 127 by decide] at h₁
  have h₂ := congrArg Fin.val top
  rw [Felt.val_add, Felt.val_add, bb] at h₂
  simp only [PRIME_eq] at p h₀ h₁ h₂
  have e₀ : r.val + a.val * a.val + 2 ^ 191 =
      (c + Felt.ofInt (2 ^ 127)).val * 2 ^ 64 + x.val := by omega
  have e₁ : (c + Felt.ofInt (2 ^ 127)).val + a.val * b.val + a.val * b.val =
      d.val * 2 ^ 64 + 2 ^ 127 := by omega
  have e₂ : y.val = d.val + s.val + b.val * b.val := by omega
  unfold wideValue
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc a.val,
    Nat.mul_right_comm b.val _ a.val, Nat.mul_comm b.val a.val,
    ← Nat.mul_assoc _ b.val, Nat.mul_right_comm b.val _ b.val]
  omega

/-- Both paths of the fork check nonnegativity of twice the root minus
the remainder. A negative difference would exceed either range. -/
theorem upper {z rem : Felt}
    (hz : z.val < 2 ^ 128) (hr : rem.val < 2 ^ 129)
    (check : (z + z - rem).val < 2 ^ 128 ∨
      (z + z - rem - Felt.ofInt (2 ^ 128)).val < 2 ^ 128) :
    rem.val ≤ z.val + z.val := by
  rw [Felt.val_sub (z+z) rem, Felt.val_add, Felt.val_sub, Felt.val_sub, Felt.val_add,
    show (Felt.ofInt (2 ^ 128)).val = 2 ^ 128 by decide] at check
  simp only [PRIME_eq] at check
  omega

theorem floor {x z r : Nat} (eq : z * z + r = x) (lim : r ≤ z + z) : FloorRoot x z := by
  unfold FloorRoot
  rw [Nat.succ_mul_succ_eq]
  omega

theorem correct {x y a b r s c d : Felt}
    (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128)
    (ht : (a + b + Felt.ofInt (2 ^ 128 - 2 ^ 65)).val < 2 ^ 128)
    (hr : r.val < 2 ^ 128) (hs : s = s * s)
    (hc : (c + Felt.ofInt (2 ^ 127)).val < 2 ^ 128)
    (hd : d.val < 2 ^ 128)
    (low : r + a * a - x = c * Felt.ofInt (2 ^ 64))
    (mid : c + a * b + a * b = d * Felt.ofInt (2 ^ 64))
    (top : y = d + s + b * b)
    (check : let z := a + b * Felt.ofInt (2 ^ 64)
             let rem := r + s * Felt.ofInt (2 ^ 128)
             (z + z - rem).val < 2 ^ 128 ∨
              (z + z - rem - Felt.ofInt (2 ^ 128)).val < 2 ^ 128) :
    let z := a + b * Felt.ofInt (2 ^ 64)
    z.val < 2 ^ 128 ∧ FloorRoot (wideValue x y) z.val := by
  have p := two_pow_251_lt_PRIME
  have small : a.val + b.val < 2 ^ 65 := by
    rw [Felt.val_add, Felt.val_add, show (Felt.ofInt (2 ^ 128 - 2 ^ 65)).val =
      2 ^ 128 - 2 ^ 65 by decide] at ht
    simp only [PRIME_eq] at ht
    omega
  have bit : s.val < 2 := by
    rcases CairoPrime.idempotent hs with h | h <;> rw [h] <;> decide
  have eq := digits hx hy (by omega) (by omega) hr bit hc hd low mid top
  let z := a + b * Felt.ofInt (2 ^ 64)
  let rem := r + s * Felt.ofInt (2 ^ 128)
  have zv : z.val = a.val + b.val * 2 ^ 64 := by
    unfold z
    rw [Felt.val_add, exact_scale64 hb, Nat.mod_eq_of_lt (by omega)]
  have rv : rem.val = wideValue r s := by
    unfold rem wideValue
    rw [Felt.val_add, exact_scale128 (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← zv, ← rv] at eq
  have bound : z.val < 2 ^ 128 := by
    apply Classical.byContradiction
    intro neg
    have := Nat.mul_self_le_mul_self (Nat.le_of_not_gt neg)
    unfold wideValue at eq
    omega
  have lim := upper (rem := rem) bound (by rw [rv]; unfold wideValue; omega) check
  exact ⟨bound, floor eq lim⟩

end DoubleRoot

/-- CASM equations for the two root digits, the two remainder digits,
the two carries, and finally the range check of twice-root minus remainder. -/
def doubleRootCode (rc : CellRef) (k : Nat) (lo hi : CellRef) : Joined where
  pre := [
    atPtr (tmp 0) rc k true,
    atPtr (tmp 1) rc (k+1) true,
    plus (tmp 5) (tmp 0) (.deref (tmp 1)),
    plus (tmp 6) (tmp 5) (.imm (2 ^ 128 - 2 ^ 65)),
    atPtr (tmp 6) rc (k+2) true,
    atPtr (tmp 2) rc (k+3) true,
    times (tmp 3) (tmp 3) (.deref (tmp 3)),
    times (tmp 7) (tmp 0) (.deref (tmp 0)),
    plus (tmp 8) (tmp 2) (.deref (tmp 7)),
    diff (tmp 9) (tmp 8) (.deref lo),
    times (tmp 9) (tmp 10) (.imm (2 ^ 64)),
    plus (tmp 11) (tmp 10) (.imm (2 ^ 127)),
    atPtr (tmp 11) rc (k+4),
    times (tmp 12) (tmp 0) (.deref (tmp 1)),
    plus (tmp 13) (tmp 10) (.deref (tmp 12)),
    plus (tmp 14) (tmp 13) (.deref (tmp 12)),
    times (tmp 14) (tmp 15) (.imm (2 ^ 64)),
    atPtr (tmp 15) rc (k+5),
    plus (tmp 16) (tmp 15) (.deref (tmp 3)),
    times (tmp 17) (tmp 1) (.deref (tmp 1)),
    plus hi (tmp 16) (.deref (tmp 17)) false,
    times (tmp 18) (tmp 1) (.imm (2 ^ 64)),
    plus (tmp 19) (tmp 0) (.deref (tmp 18)),
    times (tmp 20) (tmp 3) (.imm (2 ^ 128)),
    plus (tmp 21) (tmp 2) (.deref (tmp 20)),
    plus (tmp 22) (tmp 19) (.deref (tmp 19)),
    diff (tmp 23) (tmp 22) (.deref (tmp 21))]
  fork := ⟨tmp 4, true, [atPtr (tmp 23) rc (k+6)],
    [diff (tmp 24) (tmp 23) (.imm (2 ^ 128)) false, atPtr (tmp 24) rc (k+6)]⟩
  post := []
  outs := [advance rc k 7, [.deref (tmp 19)]]

/-- Use seven cells of the range-check segment. -/
def doubleRootImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref lo, .deref hi]] => do
    let (rc, k) ← r.asBuffer
    (doubleRootCode rc k lo hi).build (some (rc, k)) 7
  | _ => none

set_option maxHeartbeats 600000 in
theorem doubleRootImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : doubleRootImpl ins = some c) : c.Implements doubleRoot ins := by
  unfold doubleRootImpl at h
  split at h
  case h_2 => cases h
  rename_i r lo hi
  obtain ⟨⟨rc, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply Joined.sound (sem := fun _ => doubleRoot) h
  intro mem s vs e checks fork _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, y, _, hx, hy, done, rfl⟩ :=
    inputPair (r := [.deref lo, .deref hi]) (a := lo) (b := hi) rfl h₁
  cases done
  obtain ⟨_, _, _, he, X, Y⟩ := e.typed
  simp only [List.cons.injEq, and_true, List.reverse_nil] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨a, ha⟩ := read_tmp s 0 e.total
  obtain ⟨b, hb⟩ := read_tmp s 1 e.total
  obtain ⟨r, hrem⟩ := read_tmp s 2 e.total
  obtain ⟨u, hu⟩ := read_tmp s 3 e.total
  obtain ⟨carry, hc⟩ := read_tmp s 10 e.total
  obtain ⟨d, hd⟩ := read_tmp s 15 e.total
  obtain ⟨ra, rb, add, fix, rt, rr, sq, aa, l₁, l₂, l₃, bias, rc', ab, m₁, m₂, m₃, rd,
    t₁, bb, t₂, scale, root, shift, rem, twice, delta, -⟩ := checks
  have hbit := Option.some.inj (hu.symm.trans (read_times sq hu hu))
  have l := read_diff l₂ (read_plus l₁ hrem (read_times aa ha ha)) hx
  have low := Option.some.inj (l.symm.trans (read_times l₃ hc rfl))
  have cross := read_times ab ha hb
  have m := read_plus m₂ (read_plus m₁ hc cross) cross
  have mid := Option.some.inj (m.symm.trans (read_times m₃ hd rfl))
  have high := Option.some.inj (hy.symm.trans (read_plus t₂ (read_plus t₁ hd hu)
    (read_times bb hb hb)))
  have z := read_plus root ha (read_times scale hb rfl)
  have w := read_plus rem hrem (read_times shift hu rfl)
  have gap := read_diff delta (read_plus twice z z) w
  have result := DoubleRoot.correct X Y (check_bound e hp ra ha) (check_bound e hp rb hb)
    (check_bound e hp rt (read_plus fix (read_plus add ha hb) rfl))
    (check_bound e hp rr hrem) hbit (check_bound e hp rc' (read_plus bias hc rfl))
    (check_bound e hp rd hd) low mid high (by
      rcases fork with ⟨_, pos, -⟩ | ⟨_, _, _, fix, pos, -⟩
      · exact Or.inl (check_bound e hp pos gap)
      · exact Or.inr (check_bound e hp pos (read_diff fix gap rfl)))
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 7], [a + b * Felt.ofInt (2 ^ 64)]],
    ?_, rfl, p + Felt.ofInt k, x, y, _, rfl, rfl, result⟩
  change evalRefs mem s [advance rc k 7, [.deref (tmp 19)]] = _
  simp [evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, z]

end HairyCairoSpec.Refine
