import HairyCairoSpec.Opt.Wide

/-! # Lowering the six-check multiplication witness

The only hint needed is the split of the first operand at bit 64 on
instruction zero. The proof treats both split limbs as arbitrary until
checked. A reversed addition determines the temporary y in the field.
Only the biased value x = y + 2^64 is range checked. In particular y
itself need not be a small unsigned integer.

The short form advances the builtin by six. The compatible form checks
three of the same values a second time and preserves Sierra's advance
by nine. Both reserve ten AP cells.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Number of range-check cells consumed by this lowering. -/
def compactVerifyMulUses (short : Bool) : Nat := if short then 6 else 9

/-- Only the range-check pointer advance depends on the selected layout. -/
def compactVerifyMulSem (short : Bool) : LibfuncSem where
  branches := 1
  pre := verifyMul.pre
  rel br vs ws := br = 0 ∧ ∃ rc a b hi lo,
    vs = [[rc], [a, b, hi, lo]] ∧
    ws = [[rc + Felt.ofNat' (compactVerifyMulUses short)]] ∧ MulOK a b hi lo

/-- Without the short form the meaning is exactly the one of Sierra. -/
theorem compactVerifyMulSem_false : compactVerifyMulSem false = Sierra.verifyMul := rfl

/-- Entry-relative assertions. Temporaries 0 and 1 hold the split,
7 holds the unbiased residual, 8 its biased value and 9 the product
of the residual with the radix. The optional tail does not move AP. -/
def compactVerifyMulChecks (short : Bool) (rc : CellRef) (k : Nat)
    (a b hi lo : CellRef) : Checks :=
  let base := DerefOrImm.imm (2 ^ 64)
  let fix := DerefOrImm.imm (2 ^ 128 - 2 ^ 64)
  [plus (tmp 2) (tmp 0) fix, atPtr (tmp 2) rc k true,
   atPtr (tmp 0) rc (k+1) true, atPtr (tmp 1) rc (k+2),
   times (tmp 3) (tmp 1) base, plus a (tmp 3) (.deref (tmp 0)) false,
   times (tmp 4) (tmp 0) (.deref b), times (tmp 5) (tmp 1) (.deref b),
   times (tmp 6) hi base, plus (tmp 6) (tmp 7) (.deref (tmp 5)),
   plus (tmp 8) (tmp 7) base, times (tmp 9) (tmp 7) base,
   plus (tmp 4) (tmp 9) (.deref lo) false,
   atPtr (tmp 8) rc (k+3), atPtr hi rc (k+4), atPtr lo rc (k+5)] ++
  (if short then [] else
    [atPtr (tmp 8) rc (k+6), atPtr hi rc (k+7), atPtr lo rc (k+8)])

/-- Both forms use ten cells above AP. -/
theorem compactVerifyMulChecks_apIncs (short : Bool) (rc : CellRef) (k : Nat)
    (a b hi lo : CellRef) :
    apIncs ((compactVerifyMulChecks short rc k a b hi lo).emit 0) = 10 := by
  have count : ∀ (qs : Checks) (d : Nat),
      apIncs (qs.emit d) = (qs.map fun q => incApBy q.inc).sum := by
    intro qs
    induction qs with
    | nil => intro _; rfl
    | cons q qs ih =>
      intro d
      simp only [apIncs, Checks.emit, Check.emit, List.map_cons, List.sum_cons]
      exact congrArg (incApBy q.inc + ·) (ih _)
  rw [count]
  cases short <;> simp [compactVerifyMulChecks, plus, atPtr, times, incApBy, List.sum_cons]

/-- The short form has 16 instructions and the compatible one 19. -/
theorem compactVerifyMulChecks_steps (short : Bool) (rc : CellRef) (k : Nat)
    (a b hi lo : CellRef) :
    ((compactVerifyMulChecks short rc k a b hi lo).emit 0).length =
      (if short then 16 else 19) := by
  cases short <;> rfl

/-- The same input reference shape as the stock verifier. -/
def compactVerifyMulImpl (short : Bool) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref a, .deref b, .deref hi, .deref lo]] => do
    let (rc, k) ← r.asBuffer
    linear (compactVerifyMulChecks short rc k a b hi lo)
      [advance rc k (compactVerifyMulUses short)] (some (rc, k)) (compactVerifyMulUses short)
  | _ => none

private theorem compact_swap (a b c : Felt) : a + b + c = a + c + b := by
  have comm : b + c = c + b := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_add, Nat.add_comm]
  rw [Felt.add_assoc', Felt.add_assoc', comm]

private theorem compact_distrib (a b c : Felt) : (a + b) * c = a * c + b * c := by
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_mul]
  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem compact_upper {hi y p : Felt} (eq : hi * Felt.ofInt (2 ^ 64) = y + p) :
    hi * Felt.ofInt (2 ^ 64) + Felt.ofInt (2 ^ 64) = y + Felt.ofInt (2 ^ 64) + p := by
  rw [eq]
  exact compact_swap _ _ _

private theorem compact_lower {p y lo : Felt} (eq : p = y * Felt.ofInt (2 ^ 64) + lo) :
    (y + Felt.ofInt (2 ^ 64)) * Felt.ofInt (2 ^ 64) + lo = p + Felt.ofInt (2 ^ 128) := by
  have square : Felt.ofInt (2 ^ 64) * Felt.ofInt (2 ^ 64) = Felt.ofInt (2 ^ 128) := by decide
  rw [eq, compact_distrib, square]
  exact compact_swap _ _ _

/-- Every execution satisfies the original product relation and the
exact builtin advance for this layout, independently of the split hint. -/
theorem compactVerifyMulImpl_sound {short : Bool} {ins : List RefExpr} {c : Compiled}
    (h : compactVerifyMulImpl short ins = some c) :
    c.Implements (compactVerifyMulSem short) ins := by
  unfold compactVerifyMulImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨rc, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply linear_sound (sem := fun _ => compactVerifyMulSem short) h
  intro mem s vs e checks
  obtain ⟨p, vs, hp, rest, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨a, b, hi, lo, ha, hb, hh, hl, rfl⟩ := fourCells_read rest
  obtain ⟨_, _, _, _, _, he, haSmall, hbSmall⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨a₀, h₀⟩ := read_tmp s 0 e.total
  obtain ⟨a₁, h₁⟩ := read_tmp s 1 e.total
  obtain ⟨y, hy⟩ := read_tmp s 7 e.total
  obtain ⟨fa, rfa, ra₀, ra₁, t₁, sa, mul₀, mul₁, th, sy, sx, ty, sl, rx, rh, rl, -⟩ := checks
  have uses : 6 ≤ compactVerifyMulUses short := by cases short <;> decide
  have split := Option.some.inj (ha.symm.trans (read_plus sa (read_times t₁ h₁ rfl) h₀))
  have high := Option.some.inj ((read_times th hh rfl).symm.trans
    (read_plus sy hy (read_times mul₁ h₁ hb)))
  have low := Option.some.inj ((read_times mul₀ h₀ hb).symm.trans
    (read_plus sl (read_times ty hy rfl) hl))
  have checked : Opt.Wide.Checked a b hi lo a₀ a₁ (y + Felt.ofInt (2 ^ 64)) :=
    ⟨check_bound e hp ra₀ h₀, check_bound e hp rfa (read_plus fa h₀ rfl),
     check_bound e hp ra₁ h₁, check_bound e hp rx (read_plus sx hy rfl),
     check_bound e hp rh hh, check_bound e hp rl hl,
     split, compact_upper high, compact_lower low⟩
  exact ⟨[[p + Felt.ofInt k + Felt.ofNat' (compactVerifyMulUses short)]],
    by simp [evalRefs, eval_advance _ _ hp],
    rfl, p + Felt.ofInt k, a, b, hi, lo, rfl, rfl, checked.sound haSmall hbSmall⟩

/-- With the repeated checks, both implementations refine the same
Sierra relation, including the returned range-check pointer. -/
theorem compactVerifyMul_both_sound {ins : List RefExpr} {original replacement : Compiled}
    (old : verifyMulImpl ins = some original)
    (new : compactVerifyMulImpl false ins = some replacement) :
    original.Implements verifyMul ins ∧ replacement.Implements verifyMul ins :=
  ⟨verifyMulImpl_sound old, compactVerifyMulImpl_sound new⟩

end HairyCairoSpec.Refine
