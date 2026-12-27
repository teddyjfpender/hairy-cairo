import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.LocalWitness
import HairyCairoSpec.Sierra.Libfuncs.Divmod

/-! # `u8/u16/u32/u64_safe_divmod`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/int/unsigned.rs` (`Divmod`) calls
`bounded::build_div_rem` with the `KnownSmallRhs` algorithm for every width up to 64 bits
(`rhs.upper * 2**128 ≤ prime`). With `range_check = [[rc] + k]`, `a`, `b` single cells and the
tempvars `r_plus_1 = [ap + 0]`, `b_minus_r_minus_1 = [ap + 1]`, `bq = [ap + 2]`, `q = [ap + 3]`,
`r = [ap + 4]`:

```
%{ (memory[ap + 3], memory[ap + 4]) = divmod(a, b) %}
[ap + 4] = [[rc] + k], ap++              // r < 2**128
[ap - 1] = [ap + 3] + 1, ap++            // r_plus_1 = r + 1
b = [ap - 1] + [ap - 2], ap++            // b_minus_r_minus_1 = b - r_plus_1
[ap - 2] = [[rc] + k + 1], ap++          // b - r - 1 < 2**128, so r < b
[ap - 1] = [[rc] + k + 2], ap++          // q < 2**128
[ap - 3] = b * [ap - 2]                  // bq = b * q
a = [ap - 3] + [ap - 1]                  // a = bq + r
```

Outputs: `[rc] + k + 3`, `q = [ap - 2]`, `r = [ap - 1]`. Since `b < 2**64` and `q, r < 2**128`,
`b * q + r < 2**193 < prime`, so `a = b * q + r` holds over the integers and, with `r < b`, `q` and
`r` are the integer quotient and remainder (`divmod_unique`). The hint is never trusted.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The largest inclusive factor limit whose product with 2^128
is below the Cairo prime. -/
def factorLimit : Nat := 2 ^ 123 + 17 * 2 ^ 64

/-- Quotient and remainder follow from the asserted equations once
the field product and addition are shown not to wrap. -/
theorem divmod_unique_exact {x y q r d : Felt} (room : y.val * q.val + r.val < PRIME)
    (hr : r.val < 2 ^ 128) (hd : d.val < 2 ^ 128)
    (hyd : y = d + (r + 1)) (hxe : x = y * q + r) :
    q.val = x.val / y.val ∧ r.val = x.val % y.val := by
  have hP := two_pow_251_lt_PRIME
  have h1 : (1 : Felt).val = 1 := by decide
  have hr1 : (r + 1).val = r.val + 1 := by rw [Felt.val_add_of_lt (by rw [h1]; omega), h1]
  have hyv : y.val = d.val + (r.val + 1) := by
    rw [hyd, Felt.val_add_of_lt (by rw [hr1]; omega), hr1]
  have hmul : (y * q).val = y.val * q.val := by
    rw [Felt.val_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hxv : x.val = y.val * q.val + r.val := by
    rw [hxe, Felt.val_add_of_lt (by rw [hmul]; omega), hmul]
  have hry : r.val < y.val := by omega
  have hy0 : 0 < y.val := by omega
  constructor
  · rw [hxv, Nat.add_comm, Nat.add_mul_div_left _ _ hy0, Nat.div_eq_of_lt hry, Nat.zero_add]
  · rw [hxv, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hry]

/-- A small divisor is enough. With a small quotient instead, the
typed divisor may reach exactly 2^128. In both cases the residual keeps
the product-plus-remainder strictly below the field modulus. -/
theorem divmod_unique_factors {x y q r d : Felt}
    (factor : y.val < factorLimit ∨ (q.val < factorLimit ∧ y.val ≤ 2 ^ 128))
    (hr : r.val < 2 ^ 128) (hd : d.val < 2 ^ 128) (hq : q.val < 2 ^ 128)
    (hyd : y = d + (r + 1)) (hxe : x = y * q + r) :
    q.val = x.val / y.val ∧ r.val = x.val % y.val := by
  have hyq : y.val * q.val ≤ (factorLimit - 1) * 2 ^ 128 := by
    rcases factor with hy | ⟨hq', hy⟩
    · exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) hy
  have room : (factorLimit - 1) * 2 ^ 128 + 2 ^ 128 < PRIME := by decide
  exact divmod_unique_exact (by omega) hr hd hyd hxe

theorem divmod_unique {x y q r d : Felt} {L : Nat} (hL : L ≤ factorLimit) (hy : y.val < L)
    (hr : r.val < 2 ^ 128) (hd : d.val < 2 ^ 128) (hq : q.val < 2 ^ 128)
    (hyd : y = d + (r + 1)) (hxe : x = y * q + r) :
    q.val = x.val / y.val ∧ r.val = x.val % y.val :=
  divmod_unique_factors (Or.inl (Nat.lt_of_lt_of_le hy hL)) hr hd hq hyd hxe

/-- The code, for `range_check = [[rc] + k]`, `a`, `b` at the entry. -/
def divmodCode (rc : CellRef) (k : Nat) (a b : CellRef) : List Instr :=
  [⟨.assertEq ⟨.ap, 4⟩ (.doubleDeref rc k), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 3⟩ (.imm 1)), true⟩,
   ⟨.assertEq (b.shift 2) (.binOp .add ⟨.ap, -1⟩ (.deref ⟨.ap, -2⟩)), true⟩,
   ⟨.assertEq ⟨.ap, -2⟩ (.doubleDeref (rc.shift 3) (k + 1)), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 4) (k + 2)), true⟩,
   ⟨.assertEq ⟨.ap, -3⟩ (.binOp .mul (b.shift 5) (.deref ⟨.ap, -2⟩)), false⟩,
   ⟨.assertEq (a.shift 5) (.binOp .add ⟨.ap, -3⟩ (.deref ⟨.ap, -1⟩)), false⟩]

/-- `uN_safe_divmod` for `N ≤ 64`, specialised. -/
def uintSafeDivmodImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := divmodCode rc k a b
    if code.all Instr.valid then
      some ⟨code, [⟨.fallthrough, 5, 7, [[.binOp .add (rc.shift 5) (.imm (k + 3))],
        [.deref ⟨.ap, -2⟩], [.deref ⟨.ap, -1⟩]]⟩], 3, some (rc, k)⟩
    else none
  | _ => none

theorem Felt.ofInt_add_three (k : Int) : Felt.ofInt (k + 3) = Felt.ofInt k + 3 := by
  have e : k + 3 = k + 1 + 1 + 1 := by omega
  rw [e, Felt.ofInt_succ, Felt.ofInt_succ, Felt.ofInt_succ, Felt.add_assoc', Felt.add_assoc']
  congr 1

theorem CellRef.shift_zero (c : CellRef) : c.shift 0 = c := by
  rcases c with ⟨r, o⟩; cases r <;> simp [CellRef.shift]

theorem rangedDivmodImpl_sound {N L : Nat} (hL : L ≤ factorLimit) {ins : List RefExpr} {c : Compiled}
    (h : uintSafeDivmodImpl ins = some c) : c.Implements (rangedDivmod N L) ins := by
  unfold_impl uintSafeDivmodImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨p, x, y, hp, hx, hy, rfl⟩ := inputs_rc hrc ha hb e.inputs
  obtain ⟨_, _, _, same, hxlt, hylt, pos⟩ := e.typed
  cases same
  obtain ⟨d, hd⟩ := read_tmp s 1 e.total
  obtain ⟨q, hq⟩ := read_tmp s 3 e.total
  obtain ⟨r, hr⟩ := read_tmp s 4 e.total
  refine .first (atPtr (tmp 4) rc k true) fun cr => .last
    [plus (tmp 0) (tmp 4) (.imm 1), plus b (tmp 1) (.deref (tmp 0)),
    atPtr (tmp 1) rc (k + 1) true, atPtr (tmp 3) rc (k + 2) true, times (tmp 2) b (.deref (tmp 3)) false,
    plus a (tmp 2) (.deref (tmp 4)) false] fun ⟨next, gap, cd, cq, prod, sum, _⟩ => ?_
  have divisor := Option.some.inj (hy.symm.trans (read_plus gap hd (read_plus next hr rfl)))
  have dividend := Option.some.inj (hx.symm.trans (read_plus sum (read_times prod hy hq) hr))
  have ⟨quot, rem⟩ := divmod_unique hL hylt (check_bound (n := 3) e hp cr hr)
    (check_bound (n := 3) e hp cd hd) (check_bound (n := 3) e hp cq hq) divisor dividend
  refine Compiled.leaves 0 (outs := [[.binOp .add rc (.imm (k + 3))], [.deref (tmp 3)], [.deref (tmp 4)]])
    rfl rfl ⟨[[p + Felt.ofInt k + 3], [q], [r]], ?_, rfl, _, x, y, q, r, rfl, rfl, quot, rem⟩
  simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hp, hq, hr,
    Felt.ofInt_add_three, Felt.add_assoc']

theorem uintSafeDivmodImpl_sound {L : Nat} (hL : L ≤ 2 ^ 64) {ins : List RefExpr} {c : Compiled}
    (h : uintSafeDivmodImpl ins = some c) : c.Implements (uintSafeDivmod L) ins :=
  rangedDivmodImpl_sound (N := L) (L := L) (Nat.le_trans hL (by decide)) h

/-! ## Constructive execution for ordinary safe division -/

open LocalWitness

/-- The honest hints are the natural quotient, the remainder and the distance
from the next multiple. Their field equations have no wraparound. -/
theorem divmod_advice {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128)
    (pos : 0 < y.val) :
    ∃ q r d : Felt, q.val = x.val / y.val ∧ r.val = x.val % y.val ∧
      q.val < 2^128 ∧ r.val < 2^128 ∧ d.val < 2^128 ∧
      d + (r + 1) = y ∧ y * q + r = x := by
  let q := Felt.ofNat' (x.val / y.val)
  let r := Felt.ofNat' (x.val % y.val)
  let d := Felt.ofNat' (y.val - (r.val + 1))
  have lq := Nat.div_le_self x.val y.val
  have lr := Nat.mod_lt x.val pos
  have hq : q.val = x.val / y.val :=
    (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lq x.isLt))
  have hr : r.val = x.val % y.val :=
    (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_trans lr y.isLt))
  have hd : d.val = y.val - (r.val + 1) :=
    (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt))
  refine ⟨q, r, d, hq, hr, by omega, by omega, by omega, ?_, ?_⟩
  · apply Fin.ext
    rw [Felt.val_add, Felt.val_add, Nat.add_mod_mod, hd, show (1 : Felt).val = 1 by decide,
        Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt y.isLt]
  · apply Fin.ext
    rw [Felt.val_add, Felt.val_mul, Nat.mod_add_mod, hq, hr, Nat.div_add_mod,
        Nat.mod_eq_of_lt x.isLt]

private def divCode := divmodCode ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩
private def divImage (x y q r d : Felt) :=
  image divCode [x, y, r + 1, d, y * q, q, r] [r, d, q]

private theorem divTrace (x y q r d : Felt) (restore : d + (r + 1) = y)
    (product : y * q + r = x) :
    RunIn (divImage x y q r d) (InRange 0 8) 7 start ⟨8, 72, 64⟩ := by
  let mem := divImage x y q r d
  have remCheck : Step mem start ⟨1, 68, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[0]) (i := divCode[0].repr.1)
      (o := ⟨r, pointer, r, some r⟩) (dstA := 71) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have inc : Step mem ⟨1, 68, 64⟩ ⟨3, 69, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[1]) (i := divCode[1].repr.1)
      (o := ⟨r + 1, r, 1, some (r + 1)⟩) (dstA := 67) (op0A := 71) (op1A := 2)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have gap : Step mem ⟨3, 69, 64⟩ ⟨4, 70, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[3]) (i := divCode[2].repr.1)
      (o := ⟨y, d, r + 1, some (d + (r + 1))⟩) (dstA := 66) (op0A := 68) (op1A := 67)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some restore) rfl rfl rfl
    all_goals rfl
  have gapCheck : Step mem ⟨4, 70, 64⟩ ⟨5, 71, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[4]) (i := divCode[3].repr.1)
      (o := ⟨d, pointer, d, some d⟩) (dstA := 68) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have quotCheck : Step mem ⟨5, 71, 64⟩ ⟨6, 72, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[5]) (i := divCode[4].repr.1)
      (o := ⟨q, pointer, q, some q⟩) (dstA := 70) (op0A := 64) (op1A := 130)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have mul : Step mem ⟨6, 72, 64⟩ ⟨7, 72, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[6]) (i := divCode[5].repr.1)
      (o := ⟨y * q, y, q, some (y * q)⟩) (dstA := 69) (op0A := 66) (op1A := 70)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have sum : Step mem ⟨7, 72, 64⟩ ⟨8, 72, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[7]) (i := divCode[6].repr.1)
      (o := ⟨x, y * q, r, some (y * q + r)⟩) (dstA := 65) (op0A := 69) (op1A := 71)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some product) rfl rfl rfl
    all_goals rfl
  exact .step (by decide) remCheck (.step (by decide) inc (.step (by decide) gap
    (.step (by decide) gapCheck (.step (by decide) quotCheck (.step (by decide) mul
      (.step (by decide) sum (.done _)))))))

/-- An actual seven-step execution for every admissible u8, u16, u32 or u64
pair, with the three range cells in their emitted order. -/
theorem uintSafeDivmod_constructed {x y : Felt} (hx : x.val < 2^64) (hy : y.val < 2^64)
    (pos : 0 < y.val) : ∃ c, uintSafeDivmodImpl binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  obtain ⟨q, r, d, _, _, bq, br, bd, restore, product⟩ :=
    divmod_advice (x := x) (y := y) (by omega) (by omega) pos
  refine ⟨_, rfl, ?_⟩
  refine construct [x, y, r + 1, d, y * q, q, r] [r, d, q]
    (by change (wordsOf divCode).length ≤ 64; decide)
    (by intro b hb; simp only [List.mem_singleton] at hb; subst b; dsimp only [Compiled.size]; decide)
    rfl rfl (by simp [br, bd, bq]) ?_
  exact ⟨⟨8, 72, 64⟩, 7, divTrace x y q r d restore product, by dsimp only [Compiled.size]; decide⟩

end HairyCairoSpec.Refine
