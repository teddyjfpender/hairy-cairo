import HairyCairoSpec.Refine.Libfuncs.Guarantee
import HairyCairoSpec.Target.DutyHints

/-! # The local duty of a product and its verifier

HONEST ONLY. `u128_guarantee_mul` hints both limbs of a product, and `u128_mul_guarantee_verify` checks
them later. The verifier has a run only for the correct limbs, so its duty needs the claim about
its token that the first libfunc made.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {m : Memory} {s : Registers} {c : Compiled} {ins : List RefExpr} {cur k : Nat}

theorem ofNat_add (a b : Nat) : Felt.ofNat' (a + b) = Felt.ofNat' a + Felt.ofNat' b := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]

theorem ofNat_mul (a b : Nat) : Felt.ofNat' (a * b) = Felt.ofNat' a * Felt.ofNat' b := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.mul_mod]

theorem ofNat_val (a : Felt) : Felt.ofNat' a.val = a := by
  apply Fin.ext
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt a.isLt]

/-- Both limbs. -/
def productAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[a], [b]] => { stack := [Felt.ofNat' (a.val * b.val / 2 ^ 128), Felt.ofNat' (a.val * b.val % 2 ^ 128)] }
  | _ => {}

/-- The token holds the product of its operands. -/
def ProductClaim (vals : List Sierra.Value) (_ : Nat) (outs : List Sierra.Value) : Prop :=
  ∃ a b hi lo, vals = [[a], [b]] ∧ outs = [[hi], [lo], [a, b, hi, lo]] ∧ MulOK a b hi lo

theorem product_serves (h : mulWitnessImpl ins = some c) :
    Serves c mulWitness.pre ins productAdvice ProductClaim := by
  unfold mulWitnessImpl at h
  split at h
  case h_2 => cases h
  rename_i x y
  refine reserved_serves h ?_ ?_
  · rintro _ ap ⟨a, b, rfl, _⟩ _ _
    refine Advice.fits_stack ?_ ap
    simp only [reserved] at h
    split at h <;> cases h
    simp only [Compiled.size, codeSize_cons, show (reserveInstr 2).size = 2 from rfl]
    exact Nat.le_add_right 2 _
  · rintro m s _ cur ⟨hev, ⟨a, b, rfl, ha, hb⟩, -, -, w⟩
    simp only [refs_cons, cell_of (r := [.deref x]) rfl, cell_of (r := [.deref y]) rfl] at hev
    obtain ⟨ra, rb, -⟩ := hev
    have c0 := w.tmp (k := 0) rfl
    have c1 := w.tmp (k := 1) rfl
    refine ⟨trivial, Nat.le_refl _, _, ?_, by simp, by simp [productAdvice], a, b, Felt.ofNat' (a.val * b.val / 2 ^ 128),
      Felt.ofNat' (a.val * b.val % 2 ^ 128), rfl, rfl, ?_⟩
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, ra, rb, c0, c1]
    · have lt : a.val * b.val < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      have h₁ : a.val * b.val / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul lt
      have h₂ := Nat.mod_lt (a.val * b.val) (show 0 < 2 ^ 128 by decide)
      unfold MulOK
      rw [val_nat (Nat.lt_trans h₁ (by decide)), val_nat (Nat.lt_trans h₂ (by decide)), Nat.mul_comm (_ / _), Nat.div_add_mod]
      exact ⟨h₁, h₂, rfl⟩

/-- The verifier's argument is a correct token. -/
def VerifyPre (vals : List Sierra.Value) : Prop :=
  ∃ rc a b hi lo, vals = [rc, [a, b, hi, lo]] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 ∧ MulOK a b hi lo

/-- The cells of the verifier for halves `a₀, a₁`, a second operand `b` and the partial results. -/
def verifyCells (a₀ a₁ b upper bottom carry : Nat) (lo : Felt) : Advice :=
  let n := Felt.ofNat'
  let bias := Felt.ofInt (2 ^ 128 - 2 ^ 64)
  let f₀ := n a₀ + bias
  let f₁ := n bottom + bias
  let f₂ := n carry + Felt.ofInt (2 ^ 128 - 2 ^ 65)
  { stack := [n a₀, n a₁, f₀, n (a₁ * 2 ^ 64), n (a₀ * b), n (a₁ * b), n upper, n bottom, f₁,
      n (upper * 2 ^ 64), n (bottom * 2 ^ 64), n carry, f₂, n (carry * 2 ^ 128), n (a₀ * b + bottom * 2 ^ 64)]
    checks := [f₀, n a₀, n a₁, f₁, n bottom, n upper, f₂, n carry, lo] }

/-- The partial products and carries of a multiplication by 64-bit halves. -/
def verifyAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [_, [a, b, _, lo]] =>
    let a₀ := a.val % 2 ^ 64
    let a₁ := a.val / 2 ^ 64
    let bottom := a₁ * b.val % 2 ^ 64
    verifyCells a₀ a₁ b.val (a₁ * b.val / 2 ^ 64) bottom ((a₀ * b.val + bottom * 2 ^ 64) / 2 ^ 128) lo
  | _ => {}

/-- The equations of the verifier follow from equations about natural numbers. -/
private theorem verify_holds {rc a b hi lo : CellRef} {P : Felt} {x y u v : Felt} {a₀ a₁ upper bottom carry : Nat}
    (w : (verifyCells a₀ a₁ y.val upper bottom carry v).Written m s.ap cur)
    (hP : rc.read m s = some P) (at_ : P.val + k = cur) (ra : a.read m s = some x) (rb : b.read m s = some y)
    (rh : hi.read m s = some u) (rl : lo.read m s = some v) (split : a₁ * 2 ^ 64 + a₀ = x.val)
    (part : upper * 2 ^ 64 + bottom = a₁ * y.val) (low : carry * 2 ^ 128 + v.val = a₀ * y.val + bottom * 2 ^ 64)
    (high : upper + carry = u.val) : (verifyMulChecks rc k a b hi lo).Holds m s := by
  have c0 := w.tmp (k := 0) rfl
  have c1 := w.tmp (k := 1) rfl
  have c2 := w.tmp (k := 2) rfl
  have c3 := w.tmp (k := 3) rfl
  have c4 := w.tmp (k := 4) rfl
  have c5 := w.tmp (k := 5) rfl
  have c6 := w.tmp (k := 6) rfl
  have c7 := w.tmp (k := 7) rfl
  have c8 := w.tmp (k := 8) rfl
  have c9 := w.tmp (k := 9) rfl
  have c10 := w.tmp (k := 10) rfl
  have c11 := w.tmp (k := 11) rfl
  have c12 := w.tmp (k := 12) rfl
  have c13 := w.tmp (k := 13) rfl
  have c14 := w.tmp (k := 14) rfl
  have i64 : DerefOrImm.eval m s (.imm (2 ^ 64)) = some (Felt.ofNat' (2 ^ 64)) :=
    congrArg some (show Felt.ofInt (2 ^ 64) = Felt.ofNat' (2 ^ 64) by decide)
  have i128 : DerefOrImm.eval m s (.imm (2 ^ 128)) = some (Felt.ofNat' (2 ^ 128)) :=
    congrArg some (show Felt.ofInt (2 ^ 128) = Felt.ofNat' (2 ^ 128) by decide)
  have rb' := rb.trans (congrArg some (ofNat_val _).symm)
  have rl' := rl.trans (congrArg some (ofNat_val _).symm)
  have ra' := ra.trans (congrArg some ((ofNat_val x).symm.trans (congrArg Felt.ofNat' split.symm)))
  have rh' := rh.trans (congrArg some ((ofNat_val u).symm.trans (congrArg Felt.ofNat' high.symm)))
  have c5' := c5.trans (congrArg (some <| Felt.ofNat' ·) part.symm)
  have c14' := c14.trans (congrArg (some <| Felt.ofNat' ·) low.symm)
  rw [ofNat_mul] at c3 c4 c5 c9 c10 c13
  rw [ofNat_add] at ra' rh' c14
  simp only [ofNat_add] at c5' c14'
  rw [ofNat_mul] at ra'
  simp only [ofNat_mul] at c5' c14' c14
  exact ⟨holds_plus c2 c0 rfl, holds_ptr w hP at_ (j := 0) c2 rfl,
    holds_ptr w hP at_ (j := 1) c0 rfl, holds_ptr w hP at_ (j := 2) c1 rfl,
    holds_times c3 c1 i64, holds_plus ra' c3 c0,
    holds_times c4 c0 rb', holds_times c5 c1 rb',
    holds_plus c8 c7 rfl, holds_ptr w hP at_ (j := 3) c8 rfl, holds_ptr w hP at_ (j := 4) c7 rfl,
    holds_ptr w hP at_ (j := 5) c6 rfl, holds_times c9 c6 i64, holds_plus c5' c9 c7,
    holds_times c10 c7 i64, holds_plus c14 c4 c10,
    holds_plus c12 c11 rfl, holds_ptr w hP at_ (j := 6) c12 rfl, holds_ptr w hP at_ (j := 7) c11 rfl,
    holds_ptr w hP at_ (j := 8) rl rfl, holds_times c13 c11 i128, holds_plus c14' c13 rl', holds_plus rh' c6 c11, trivial⟩

/-- The arithmetic of the school method. -/
private theorem school {a b hi lo : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (hl : lo < 2 ^ 128)
    (eq : a * b = hi * 2 ^ 128 + lo) :
    let a₀ := a % 2 ^ 64
    let a₁ := a / 2 ^ 64
    let upper := a₁ * b / 2 ^ 64
    let bottom := a₁ * b % 2 ^ 64
    let low := a₀ * b + bottom * 2 ^ 64
    let carry := low / 2 ^ 128
    a₁ < 2 ^ 64 ∧ upper < 2 ^ 128 ∧ carry < 2 ^ 65 ∧ carry * 2 ^ 128 + lo = low ∧ upper + carry = hi := by
  intro a₀ a₁ upper bottom low carry
  have s₁ : a₁ < 2 ^ 64 := by omega
  have s₀ : a₀ < 2 ^ 64 := by omega
  have p₁ : a₁ * b < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_lt s₁ hb
  have p₀ : a₀ * b < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_lt s₀ hb
  have whole : a * b = a₁ * b * 2 ^ 64 + a₀ * b := by
    have : a = a₁ * 2 ^ 64 + a₀ := by omega
    conv => lhs; rw [this, Nat.add_mul, Nat.mul_right_comm]
  have u : upper = a₁ * b / 2 ^ 64 := rfl
  have d : bottom = a₁ * b % 2 ^ 64 := rfl
  have l : low = a₀ * b + bottom * 2 ^ 64 := rfl
  have k : carry = low / 2 ^ 128 := rfl
  clear_value upper bottom low carry
  generalize a₁ * b = x at *
  generalize a₀ * b = y at *
  generalize a * b = z at *
  refine ⟨s₁, by omega, by omega, ?_, ?_⟩ <;> omega

private theorem verify_ap (rc : CellRef) (k : Nat) (a b hi lo : CellRef) :
    apIncs ((verifyMulChecks rc k a b hi lo).emit 0) = 15 := by
  simp [verifyMulChecks, Checks.emit, Check.emit, apIncs, plus, times, atPtr, incApBy]

theorem verify_serves (h : verifyMulImpl ins = some c) : Serves c VerifyPre ins verifyAdvice NoClaim := by
  unfold verifyMulImpl at h
  split at h
  case h_2 => cases h
  rename_i r a b hi lo
  obtain ⟨⟨rc, k⟩, hrc, h⟩ := Option.bind_eq_some_iff.mp h
  have b64 : (Felt.ofInt (2 ^ 128 - 2 ^ 64)).val = 2 ^ 128 - 2 ^ 64 := by decide
  have b65 : (Felt.ofInt (2 ^ 128 - 2 ^ 65)).val = 2 ^ 128 - 2 ^ 65 := by decide
  have big := PRIME_eq
  refine linear_serves h ?_ ?_
  · rintro _ ap ⟨p, x, y, u, v, rfl, hx, hy, -, hl, eq⟩ _ _
    obtain ⟨s₁, s₂, s₃, -, -⟩ := school hx hy hl eq
    refine Advice.fits_checks (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (linear_size h).1) (Nat.le_refl 15)
      (Nat.le_of_ble_eq_true rfl) ?_ (by simp [(linear_size h).2]) rfl rfl
    simp only [verifyAdvice, verifyCells, List.mem_cons, List.not_mem_nil, or_false]
    have m₀ := Nat.mod_lt x.val (show 0 < 2 ^ 64 by decide)
    have m₁ := Nat.mod_lt (x.val / 2 ^ 64 * y.val) (show 0 < 2 ^ 64 by decide)
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [Felt.val_add, val_nat (Nat.lt_trans m₀ (by decide)), b64]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · rw [val_nat (Nat.lt_trans m₀ (by decide))]; omega
    · rw [val_nat (Nat.lt_trans s₁ (by decide))]; omega
    · rw [Felt.val_add, val_nat (Nat.lt_trans m₁ (by decide)), b64]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · rw [val_nat (Nat.lt_trans m₁ (by decide))]; omega
    · rw [val_nat (Nat.lt_trans s₂ (by decide))]; exact s₂
    · rw [Felt.val_add, val_nat (Nat.lt_trans s₃ (by decide)), b65]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · rw [val_nat (Nat.lt_trans s₃ (by decide))]; exact Nat.lt_trans s₃ (by decide)
    · exact hl
  · rintro m s _ cur hev ⟨p, x, y, u, v, rfl, hx, hy, -, hl, eq⟩ small ptr w
    obtain ⟨-, -, -, low, high⟩ := school hx hy hl eq
    simp only [refs_cons] at hev
    obtain ⟨-, tok, -⟩ := hev
    obtain ⟨_, _, _, _, ra, rb, rh, rl, same⟩ := fourCells_read (refs_cons.mpr ⟨tok, rfl⟩)
    cases same
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    refine ⟨by rw [verify_ap]; exact Nat.le_refl _, verify_holds w hP at_ ra rb rh rl ?_ ?_ low high, ?_⟩
    · rw [Nat.mul_comm, Nat.div_add_mod]
    · rw [Nat.mul_comm (_ / 2 ^ 64) (2 ^ 64), Nat.div_add_mod]
    · exact ⟨_, refs_cons.mpr ⟨pointer_here small hP at_ 9, rfl⟩, fun _ => rfl, by simp [verifyAdvice, verifyCells], trivial⟩

end HairyCairoSpec.Target
