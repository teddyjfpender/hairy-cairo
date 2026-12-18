import HairyCairoSpec.Refine.Reserved
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.Guarantee

/-! # Verifying a 128-by-128 multiplication

Split the first operand into two 64-bit limbs. Multiplying each by the
second operand fits in 192 bits. Split the upper partial product at bit
64 and the lower accumulation at bit 128. Every checked equality lifts
to the naturals with the range checks alone.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Products in the proof fit well below the field prime. -/
theorem exact_product {x y : Felt} (hx : x.val < 2 ^ 64) (hy : y.val < 2 ^ 128) :
    (x * y).val = x.val * y.val ∧ (x * y).val < 2 ^ 192 := by
  have h : x.val * y.val < 2 ^ 192 :=
    (Nat.mul_lt_mul_of_lt_of_lt hx hy : _ < 2 ^ 64 * 2 ^ 128)
  have := two_pow_251_lt_PRIME
  rw [Felt.val_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, h⟩

theorem exact_scale64 {x : Felt} (hx : x.val < 2 ^ 128) :
    (x * Felt.ofInt (2 ^ 64)).val = x.val * 2 ^ 64 := by
  have := two_pow_251_lt_PRIME
  rw [Felt.val_mul, show (Felt.ofInt (2 ^ 64)).val = 2 ^ 64 by decide, Nat.mod_eq_of_lt (by omega)]

theorem exact_scale128 {x : Felt} (hx : x.val < 2 ^ 65) :
    (x * Felt.ofInt (2 ^ 128)).val = x.val * 2 ^ 128 := by
  have := two_pow_251_lt_PRIME
  rw [Felt.val_mul, show (Felt.ofInt (2 ^ 128)).val = 2 ^ 128 by decide, Nat.mod_eq_of_lt (by omega)]

theorem exact_split64 {v hi lo : Felt} (hhi : hi.val < 2 ^ 128) (hlo : lo.val < 2 ^ 64)
    (eq : v = hi * Felt.ofInt (2 ^ 64) + lo) :
    v.val = hi.val * 2 ^ 64 + lo.val := by
  have := two_pow_251_lt_PRIME
  rw [eq, Felt.val_add, exact_scale64 hhi, Nat.mod_eq_of_lt (by omega)]

/-- Combine the partial products without reducing modulo the Cairo prime. -/
theorem verifyMul_constraints {a b hi lo a₀ a₁ upper bottom carry : Felt}
    (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128)
    (h₀ : a₀.val < 2 ^ 64) (h₁ : a₁.val < 2 ^ 128)
    (split : a = a₁ * Felt.ofInt (2 ^ 64) + a₀)
    (hu : upper.val < 2 ^ 128) (hd : bottom.val < 2 ^ 64)
    (part : a₁ * b = upper * Felt.ofInt (2 ^ 64) + bottom)
    (hc : carry.val < 2 ^ 65) (hl : lo.val < 2 ^ 128)
    (low : a₀ * b + bottom * Felt.ofInt (2 ^ 64) = carry * Felt.ofInt (2 ^ 128) + lo)
    (high : hi = upper + carry) : MulOK a b hi lo := by
  have hP := two_pow_251_lt_PRIME
  have a' := exact_split64 h₁ h₀ split
  have small : a₁.val < 2 ^ 64 := by omega
  have part' := exact_split64 hu hd part
  rw [(exact_product small hb).1] at part'
  have low' := congrArg Fin.val low
  rw [Felt.val_add, Felt.val_add, (exact_product h₀ hb).1, exact_scale64 (by omega),
    exact_scale128 hc] at low'
  have p : a₀.val * b.val < 2 ^ 192 := by
    rw [← (exact_product h₀ hb).1]
    exact (exact_product h₀ hb).2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at low'
  have high' : hi.val = upper.val + carry.val := by
    rw [high, Felt.val_add_of_lt (by omega)]
  have eq : a.val * b.val = hi.val * 2 ^ 128 + lo.val := by
    rw [a', Nat.add_mul, Nat.mul_right_comm a₁.val _ b.val, part']
    omega
  have prod : a.val * b.val < 2 ^ 256 :=
    (Nat.mul_lt_mul_of_lt_of_lt ha hb : _ < 2 ^ 128 * 2 ^ 128)
  exact ⟨by omega, hl, eq⟩

/-- The upstream verifier consumes exactly nine range-check cells. -/
def verifyMulChecks (rc : CellRef) (k : Nat) (a b hi lo : CellRef) : Checks :=
  let base := DerefOrImm.imm (2 ^ 64)
  let fix := DerefOrImm.imm (2 ^ 128 - 2 ^ 64)
  [plus (tmp 2) (tmp 0) fix, atPtr (tmp 2) rc k true,
   atPtr (tmp 0) rc (k+1) true, atPtr (tmp 1) rc (k+2),
   times (tmp 3) (tmp 1) base, plus a (tmp 3) (.deref (tmp 0)) false,
   times (tmp 4) (tmp 0) (.deref b), times (tmp 5) (tmp 1) (.deref b),
   plus (tmp 8) (tmp 7) fix, atPtr (tmp 8) rc (k+3) true,
   atPtr (tmp 7) rc (k+4) true, atPtr (tmp 6) rc (k+5),
   times (tmp 9) (tmp 6) base, plus (tmp 5) (tmp 9) (.deref (tmp 7)) false,
   times (tmp 10) (tmp 7) base, plus (tmp 14) (tmp 4) (.deref (tmp 10)),
   plus (tmp 12) (tmp 11) (.imm (2 ^ 128 - 2 ^ 65)),
   atPtr (tmp 12) rc (k+6) true, atPtr (tmp 11) rc (k+7) true, atPtr lo rc (k+8),
   times (tmp 13) (tmp 11) (.imm (2 ^ 128)) false,
   plus (tmp 14) (tmp 13) (.deref lo) false, plus hi (tmp 6) (.deref (tmp 11)) false]

/-- The four cells of a U128MulGuarantee are in operand, high, low order. -/
def verifyMulImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref a, .deref b, .deref hi, .deref lo]] => do
    let (rc, k) ← r.asBuffer
    linear (verifyMulChecks rc k a b hi lo) [advance rc k 9] (some (rc, k)) 9
  | _ => none

theorem fourCells_read {mem : Memory} {s : Registers} {a b c d : CellRef} {vals : List Value}
    (h : evalRefs mem s [[.deref a, .deref b, .deref c, .deref d]] = some vals) :
    ∃ x y z w, a.read mem s = some x ∧ b.read mem s = some y ∧
      c.read mem s = some z ∧ d.read mem s = some w ∧ vals = [[x, y, z, w]] := by
  simp only [evalRefs, RefExpr.eval, CellExpr.eval, List.mapM_cons, List.mapM_nil,
    Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, ⟨x, hx, _, ⟨y, hy, _, ⟨z, hz, _, ⟨w, hw, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    _, rfl, rfl⟩ := h
  exact ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩

theorem verifyMulImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : verifyMulImpl ins = some c) : c.Implements verifyMul ins := by
  unfold verifyMulImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨rc, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply linear_sound (sem := fun _ => verifyMul) h
  intro mem s vs e checks
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨a, b, hi, lo, ha, hb, hh, hl, rfl⟩ := fourCells_read h₁
  obtain ⟨_, _, _, _, _, he, haSmall, hbSmall⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨a₀, h₀⟩ := read_tmp s 0 e.total
  obtain ⟨a₁, h₁⟩ := read_tmp s 1 e.total
  obtain ⟨upper, hu⟩ := read_tmp s 6 e.total
  obtain ⟨bottom, hd⟩ := read_tmp s 7 e.total
  obtain ⟨carry, hc⟩ := read_tmp s 11 e.total
  obtain ⟨fa, rfa, ra₀, ra₁, t₁, sa, mul₀, mul₁, fd, rfd, rd, ru, tu, su, td, sd,
    fc, rfc, rc', rl, tc, sl, sh, -⟩ := checks
  have ha₀ := shifted_bound (limit := 2 ^ 64) (by decide)
    (check_bound e hp ra₀ h₀) (check_bound e hp rfa (read_plus fa h₀ rfl))
  have hbottom := shifted_bound (limit := 2 ^ 64) (by decide)
    (check_bound e hp rd hd) (check_bound e hp rfd (read_plus fd hd rfl))
  have hcarry := shifted_bound (limit := 2 ^ 65) (by decide)
    (check_bound e hp rc' hc) (check_bound e hp rfc (read_plus fc hc rfl))
  have split := Option.some.inj (ha.symm.trans (read_plus sa (read_times t₁ h₁ rfl) h₀))
  have part := Option.some.inj ((read_times mul₁ h₁ hb).symm.trans
    (read_plus su (read_times tu hu rfl) hd))
  have lower := read_plus sd (read_times mul₀ h₀ hb) (read_times td hd rfl)
  have low := Option.some.inj (lower.symm.trans (read_plus sl (read_times tc hc rfl) hl))
  have high := Option.some.inj (hh.symm.trans (read_plus sh hu hc))
  have result := verifyMul_constraints haSmall hbSmall ha₀ (check_bound e hp ra₁ h₁)
    split (check_bound e hp ru hu) hbottom part hcarry (check_bound e hp rl hl) low high
  exact ⟨[[p + Felt.ofInt k + Felt.ofNat' 9]], by simp [evalRefs, eval_advance _ _ hp],
    rfl, p + Felt.ofInt k, a, b, hi, lo, rfl, rfl, result⟩

/-- Reserve the two hint cells and return them both directly and in a
token with the two original arguments. The verifier pins both limbs. -/
def mulWitnessImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref x], [.deref y]] =>
    reserved 2 [] [[.deref (tmp 0)], [.deref (tmp 1)],
      [.deref x, .deref y, .deref (tmp 0), .deref (tmp 1)]]
  | _ => none

theorem mulWitnessImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : mulWitnessImpl ins = some c) : c.Implements mulWitness ins := by
  unfold mulWitnessImpl at h
  split at h
  case h_2 => cases h
  rename_i x y
  apply reserved_sound (sem := fun _ => mulWitness) h
  intro mem s vs e _
  obtain ⟨a, rest, ha, tail, rfl⟩ := inputCell (c := x) rfl e.inputs
  obtain ⟨b, _, hb, done, rfl⟩ := inputCell (c := y) rfl tail
  cases done
  obtain ⟨hi, hh⟩ := read_tmp s 0 e.total
  obtain ⟨lo, hl⟩ := read_tmp s 1 e.total
  exact ⟨[[hi], [lo], [a, b, hi, lo]],
    by simp [evalRefs, RefExpr.eval, CellExpr.eval, List.mapM_cons, ha, hb, hh, hl],
    rfl, a, b, hi, lo, rfl, rfl⟩

end HairyCairoSpec.Refine
