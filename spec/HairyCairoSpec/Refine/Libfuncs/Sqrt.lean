import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.Libfuncs.Array
import HairyCairoSpec.Refine.LocalWitness
import HairyCairoSpec.Sierra.Libfuncs.Sqrt

/-! # Constraining the integer square-root hint

Upstream int/unsigned.rs (build_sqrt), cairo-lang-sierra-to-casm 2.19.6.
The first two range checks enforce a root below 2^125. This makes the
square a natural product without reduction modulo the field prime. The
remaining two checks put the residual in [0, 2r], proving the exact floor.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A value and its shifted copy both fit in range-check cells. -/
theorem shifted_bound {x : Felt} {limit : Nat} (hl : limit ≤ 2 ^ 128)
    (hx : x.val < 2 ^ 128) (hs : (x + Felt.ofInt (2 ^ 128 - (limit : Int))).val < 2 ^ 128) :
    x.val < limit := by
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at hs
  simp only [PRIME_eq] at hs
  omega

/-- A small difference and a bounded subtrahend preclude a field wrap. -/
theorem exact_diff {x y : Felt} (hy : y.val ≤ 2 ^ 250) (hd : (x - y).val < 2 ^ 128) :
    x.val = (x - y).val + y.val := by
  rw [Felt.val_sub] at hd ⊢
  have hx := x.isLt
  simp only [PRIME_eq] at hx hd ⊢
  omega

theorem sqrt_constraints {x r : Felt} (hr : r.val < 2 ^ 128)
    (hf : (r + Felt.ofInt (2 ^ 128 - 2 ^ 125)).val < 2 ^ 128)
    (hd : (x - r * r).val < 2 ^ 128)
    (he : (r + r - (x - r * r)).val < 2 ^ 128) : FloorRoot x.val r.val := by
  have small := shifted_bound (limit := 2 ^ 125) (by decide) hr hf
  have sq : r.val * r.val ≤ 2 ^ 250 := Nat.mul_self_le_mul_self (Nat.le_of_lt small)
  have hP := two_pow_251_lt_PRIME
  have val : (r * r).val = r.val * r.val := by
    rw [Felt.val_mul, Nat.mod_eq_of_lt (by omega)]
  have hx := exact_diff (by rw [val]; exact sq) hd
  have twice := exact_diff (by omega) he
  rw [Felt.val_add_of_lt (by omega)] at twice
  unfold FloorRoot
  rw [Nat.succ_mul_succ_eq]
  omega

/-- Read any reserved temporary from the same total memory as the run.
Its value is arbitrary until constrained by later assertions. -/
theorem read_tmp {mem : Memory} (s : Registers) (i : Nat) (total : ∀ a, (mem a).isSome) :
    ∃ x, (tmp i).read mem s = some x := by
  rw [read_ap mem s i (by omega)]
  exact Option.isSome_iff_exists.mp (total _)

/-- Advance a buffer by n cells. -/
def advance (p : CellRef) (k n : Nat) : RefExpr :=
  [.binOp .add p (.imm ((k + n : Nat) : Int))]

theorem eval_advance {mem : Memory} {s : Registers} {p : CellRef} {P : Felt}
    (k n : Nat) (hp : p.read mem s = some P) :
    (advance p k n).eval mem s = some [P + Felt.ofInt k + Felt.ofNat' n] := by
  rw [Felt.add_assoc', ← Felt.ofInt_add_nat]
  exact evalRefs_buffer hp

/-- Four checks on a square root and its residual. -/
def uintSqrtImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    linear [plus (tmp 0) (tmp 5) (.imm (2 ^ 128 - 2 ^ 125)),
      atPtr (tmp 5) rc k true, atPtr (tmp 0) rc (k+1) true,
      times (tmp 1) (tmp 5) (.deref (tmp 5)),
      diff (tmp 2) a (.deref (tmp 1)), atPtr (tmp 2) rc (k+2) true,
      plus (tmp 3) (tmp 5) (.deref (tmp 5)) false,
      diff (tmp 4) (tmp 3) (.deref (tmp 2)) false, atPtr (tmp 4) rc (k+3)]
      [advance rc k 4, [.deref (tmp 5)]] (some (rc, k)) 4
  | _ => none

theorem uintSqrtImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : uintSqrtImpl ins = some c) : c.Implements uintSqrt ins := by
  unfold uintSqrtImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  apply linear_sound (sem := fun _ => uintSqrt) h
  intro mem s vs e checks
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  obtain ⟨hf, hr, hrf, hsq, hd, hrd, htwice, he, hre, -⟩ := checks
  obtain ⟨root, hroot⟩ := read_tmp s 5 e.total
  have fix := read_plus hf hroot rfl
  have sq := read_times hsq hroot hroot
  have d := read_diff hd hx sq
  have twice := read_plus htwice hroot hroot
  have diff₂ := read_diff he twice d
  have result := sqrt_constraints (check_bound e hp hr hroot) (check_bound e hp hrf fix)
    (check_bound e hp hrd d) (check_bound e hp hre diff₂)
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 4], [root]], ?_, rfl,
    p + Felt.ofInt k, x, root, rfl, rfl, result⟩
  simp [evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, hroot]

/-- The zero-based 32-bit specialization of bounded_int_guarantee_verify. -/
def verifyU32Impl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    linear [atPtr a rc k, plus (tmp 0) a (.imm (2 ^ 128 - 2 ^ 32)),
      atPtr (tmp 0) rc (k+1)] [advance rc k 2] (some (rc, k)) 2
  | _ => none

theorem verifyU32Impl_sound {ins : List RefExpr} {c : Compiled}
    (h : verifyU32Impl ins = some c) : c.Implements verifyU32 ins := by
  unfold verifyU32Impl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  apply linear_sound (sem := fun _ => verifyU32) h
  intro mem s vs e checks
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  obtain ⟨lo, add, hi, -⟩ := checks
  have small := shifted_bound (limit := 2 ^ 32) (by decide)
    (check_bound e hp lo hx) (check_bound e hp hi (read_plus add hx rfl))
  exact ⟨[[p + Felt.ofInt k + Felt.ofNat' 2]], by simp [evalRefs, eval_advance _ _ hp],
    rfl, p + Felt.ofInt k, x, rfl, rfl, small⟩

/-! ## A terminating execution of the unsigned square-root body -/

open LocalWitness

private def sqrtCompiled : Compiled := (uintSqrtImpl unary).get (by decide)

/-- All five widths use this body. Place the mathematical floor root in the
hint slot, its two residuals in temporaries and all four checks in memory. -/
theorem sqrt_constructed {x : Felt} (hx : x.val < 2^128) :
    ∃ c, uintSqrtImpl unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  let n := x.val.sqrt
  let r := Felt.ofNat' n
  let k := Felt.ofInt (2^128 - 2^125)
  let d := Felt.ofNat' (x.val - n * n)
  let e := Felt.ofNat' (n + n - d.val)
  have lo : n * n ≤ x.val := Nat.sqrt_le _
  have hi : x.val < (n + 1) * (n + 1) := Nat.lt_succ_sqrt _
  rw [Nat.succ_mul_succ_eq] at hi
  have small : n < 2^64 := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_self_le_mul_self h
    omega
  have hp := two_pow_251_lt_PRIME
  have hr : r.val = n := Nat.mod_eq_of_lt (by omega : n < PRIME)
  have hd : d.val = x.val - n * n := Nat.mod_eq_of_lt (by omega : x.val - n * n < PRIME)
  have he : e.val = n + n - d.val := Nat.mod_eq_of_lt (by omega : n + n - d.val < PRIME)
  have hf : (r + k).val < 2^128 := by
    have hk : k.val = 2^128 - 2^125 := by
      unfold k
      decide
    rw [Felt.val_add_of_lt (by omega)]
    omega
  have sq : (r * r).val = n * n := by
    rw [Felt.val_mul, hr, Nat.mod_eq_of_lt (by omega)]
  have lower : d + r * r = x := by
    apply Fin.ext
    rw [Felt.val_add_of_lt (by omega)]
    omega
  have upper : e + d = r + r := by
    apply Fin.ext
    rw [Felt.val_add_of_lt (by omega), Felt.val_add_of_lt (by omega)]
    omega
  -- Cell 66 is unused. The six temporaries occupy cells 67 through 72.
  refine ⟨sqrtCompiled, rfl, construct [x, 0, r + k, r * r, d, r + r, e, r] [r, r + k, d, e]
    (by decide) ?_ rfl rfl ?_ ?_⟩
  · intro br h
    cases h with
    | head => decide
    | tail _ t => cases t
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  -- The immediate occupies word 1, so nine instructions end at PC 10.
  refine ⟨⟨10, 73, 64⟩, 9, ?_, by decide⟩
  refine .step (t := ⟨2, 68, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[0]'(by decide)))
      (i := (sqrtCompiled.code[0]'(by decide)).repr.1)
      (o := ⟨r + k, r, k, some (r + k)⟩) (dstA := 67) (op0A := 72) (op1A := 1)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨3, 69, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[2]'(by decide)))
      (i := (sqrtCompiled.code[1]'(by decide)).repr.1)
      (o := ⟨r, pointer, r, some r⟩) (dstA := 72) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨4, 70, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[3]'(by decide)))
      (i := (sqrtCompiled.code[2]'(by decide)).repr.1)
      (o := ⟨r + k, pointer, r + k, some (r + k)⟩) (dstA := 67) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨5, 71, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[4]'(by decide)))
      (i := (sqrtCompiled.code[3]'(by decide)).repr.1)
      (o := ⟨r * r, r, r, some (r * r)⟩) (dstA := 68) (op0A := 72) (op1A := 72)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨6, 72, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[5]'(by decide)))
      (i := (sqrtCompiled.code[4]'(by decide)).repr.1)
      (o := ⟨x, d, r * r, some (d + r * r)⟩) (dstA := 65) (op0A := 69) (op1A := 68)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some lower) rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨7, 73, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[6]'(by decide)))
      (i := (sqrtCompiled.code[5]'(by decide)).repr.1)
      (o := ⟨d, pointer, d, some d⟩) (dstA := 69) (op0A := 64) (op1A := 130)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨8, 73, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[7]'(by decide)))
      (i := (sqrtCompiled.code[6]'(by decide)).repr.1)
      (o := ⟨r + r, r, r, some (r + r)⟩) (dstA := 70) (op0A := 72) (op1A := 72)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨9, 73, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[8]'(by decide)))
      (i := (sqrtCompiled.code[7]'(by decide)).repr.1)
      (o := ⟨r + r, e, d, some (e + d)⟩) (dstA := 70) (op0A := 71) (op1A := 69)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some upper) rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨10, 73, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf sqrtCompiled.code)[9]'(by decide)))
      (i := (sqrtCompiled.code[8]'(by decide)).repr.1)
      (o := ⟨e, pointer, e, some e⟩) (dstA := 71) (op0A := 64) (op1A := 131)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  exact .done _

end HairyCairoSpec.Refine
