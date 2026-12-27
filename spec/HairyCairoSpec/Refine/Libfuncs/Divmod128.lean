import HairyCairoSpec.Refine.Construct
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Refine.Libfuncs.Divmod

/-! # 128-bit and bounded division

The quotient and remainder each fit in a range-check cell. Checking one more
cell bounds either the divisor or the quotient by the chosen limit,
so their product cannot wrap in the field. For u128 the limit is
2^64. A bounded type can instead force a check on the quotient alone. The internal test is allowed to choose either
successful path, including when both factors are small. Both paths force
the same values for quotient and remainder.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The three initial checks and the two paths to the fourth one. -/
def splitDivBody (limit : Nat) (rc : CellRef) (k : Nat) (a b : CellRef) : Joined :=
  let q := tmp 5
  let r := tmp 6
  let fixer := DerefOrImm.imm (2 ^ 128 - (limit : Int))
  { pre := [atPtr q rc k true, atPtr r rc (k+1) true,
            plus (tmp 0) r (.imm 1), diff (tmp 1) b (.deref (tmp 0)),
            atPtr (tmp 1) rc (k+2) true]
    fork := ⟨tmp 2, true, [plus (tmp 3) b fixer], [plus (tmp 3) q fixer]⟩
    post := [atPtr (tmp 3) rc (k+3), times (tmp 4) b (.deref q) false,
             plus a (tmp 4) (.deref r) false]
    outs := [advance rc k 4, [.deref q], [.deref r]] }

/-- KnownSmallLhs. The comparison hint may select either small factor. -/
def splitDivImpl (limit : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    (splitDivBody limit rc k a b).build (some (rc, k)) 4
  | _ => none

theorem sub_add_restore (x y : Felt) : x = x - y + y := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_sub]
  have := x.isLt
  have := y.isLt
  simp only [PRIME_eq] at *
  omega

/-- A divisor may reach 2^128 when its declared upper bound is
2^128+1. An actual shifted range check still excludes it on this path. -/
theorem checkedFactor {x : Felt} {limit : Nat} (small : limit ≤ factorLimit)
    (hx : x.val ≤ 2 ^ 128)
    (hs : (x + Felt.ofInt (2 ^ 128 - (limit : Int))).val < 2 ^ 128) :
    x.val < limit := by
  have max : factorLimit ≤ 2 ^ 128 := by decide
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at hs
  simp only [PRIME_eq] at hs
  omega

theorem splitDivImpl_sound {N D limit : Nat} (hd : D ≤ 2 ^ 128 + 1)
    (bound : limit ≤ factorLimit) {ins : List RefExpr} {c : Compiled}
    (h : splitDivImpl limit ins = some c) : c.Implements (fourCheckDivmod N D) ins := by
  unfold splitDivImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, h⟩ := h
  apply Joined.sound (sem := fun _ => fourCheckDivmod N D) h
  intro mem s vs e pre fork post
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, _, rfl⟩ := inputCell hb h₂
  obtain ⟨_, _, _, he, -, smallY, -⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨q, hq⟩ := read_tmp s 5 e.total
  obtain ⟨r, hrem⟩ := read_tmp s 6 e.total
  obtain ⟨rq, rr, add, sub, rd, -⟩ := pre
  obtain ⟨rv, mul, sum, -⟩ := post
  have smallQ := check_bound e hp rq hq
  have smallR := check_bound e hp rr hrem
  have hinc := read_plus add hrem rfl
  rw [show Felt.ofInt 1 = 1 by decide] at hinc
  have difference := read_diff sub hy hinc
  have smallD := check_bound e hp rd difference
  have divisor : y.val ≤ 2 ^ 128 := by omega
  have factor : y.val < factorLimit ∨ (q.val < factorLimit ∧ y.val ≤ 2 ^ 128) := by
    rcases fork with ⟨-, checks⟩ | ⟨_, -, -, checks⟩
    · have small := checkedFactor bound divisor (check_bound e hp rv (read_plus checks.1 hy rfl))
      exact Or.inl (Nat.lt_of_lt_of_le small bound)
    · have small := checkedFactor bound (Nat.le_of_lt smallQ)
        (check_bound e hp rv (read_plus checks.1 hq rfl))
      exact Or.inr ⟨Nat.lt_of_lt_of_le small bound, divisor⟩
  have hprod := read_times mul hy hq
  have eq : x = y * q + r := Option.some.inj (hx.symm.trans (read_plus sum hprod hrem))
  have result := divmod_unique_factors factor smallR smallD smallQ (sub_add_restore _ _) eq
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 4], [q], [r]], ?_, rfl,
    p + Felt.ofInt k, x, y, q, r, rfl, rfl, result⟩
  simp [splitDivBody, evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, hq, hrem]


/-- KnownSmallQuotient. The fourth range check always covers the
quotient, so no internal branch or comparison hint is needed. -/
def quotientDivImpl (limit : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let q := tmp 4
    let rem := tmp 5
    linear [atPtr q rc k true, atPtr rem rc (k+1) true,
      plus (tmp 0) rem (.imm 1), diff (tmp 1) b (.deref (tmp 0)),
      atPtr (tmp 1) rc (k+2) true, plus (tmp 2) q (.imm (2 ^ 128 - (limit : Int))),
      atPtr (tmp 2) rc (k+3), times (tmp 3) b (.deref q) false,
      plus a (tmp 3) (.deref rem) false]
      [advance rc k 4, [.deref q], [.deref rem]] (some (rc, k)) 4
  | _ => none

theorem quotientDivImpl_sound {N D limit : Nat} (hd : D ≤ 2 ^ 128 + 1)
    (bound : limit ≤ factorLimit) {ins : List RefExpr} {c : Compiled}
    (h : quotientDivImpl limit ins = some c) : c.Implements (fourCheckDivmod N D) ins := by
  unfold quotientDivImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, h⟩ := h
  apply linear_sound (sem := fun _ => fourCheckDivmod N D) h
  intro mem s vs e checks
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, _, rfl⟩ := inputCell hb h₂
  obtain ⟨_, _, _, he, -, smallY, -⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨q, hq⟩ := read_tmp s 4 e.total
  obtain ⟨r, hrem⟩ := read_tmp s 5 e.total
  obtain ⟨rq, rr, add, sub, rd, fix, rv, mul, sum, -⟩ := checks
  have smallQ := check_bound e hp rq hq
  have smallR := check_bound e hp rr hrem
  have hinc := read_plus add hrem rfl
  rw [show Felt.ofInt 1 = 1 by decide] at hinc
  have smallD := check_bound e hp rd (read_diff sub hy hinc)
  have small := checkedFactor bound (Nat.le_of_lt smallQ)
    (check_bound e hp rv (read_plus fix hq rfl))
  have hprod := read_times mul hy hq
  have eq : x = y * q + r := Option.some.inj (hx.symm.trans (read_plus sum hprod hrem))
  have result := divmod_unique_factors (.inr ⟨Nat.lt_of_lt_of_le small bound, by omega⟩)
    smallR smallD smallQ (sub_add_restore _ _) eq
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 4], [q], [r]], ?_, rfl,
    p + Felt.ofInt k, x, y, q, r, rfl, rfl, result⟩
  simp [evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, hq, hrem]

/-- Both four-check algorithms implement the same relation. -/
def wideDivImpl (split : Bool) (limit : Nat) (ins : List RefExpr) : Option Compiled :=
  if split then splitDivImpl limit ins else quotientDivImpl limit ins

theorem wideDivImpl_sound {N D limit : Nat} {split : Bool} (hd : D ≤ 2 ^ 128 + 1)
    (bound : limit ≤ factorLimit) {ins : List RefExpr} {c : Compiled}
    (h : wideDivImpl split limit ins = some c) : c.Implements (fourCheckDivmod N D) ins := by
  cases split
  · exact quotientDivImpl_sound hd bound h
  · exact splitDivImpl_sound hd bound h

/-- The ordinary unsigned u128 case. -/
def uint128DivmodImpl (ins : List RefExpr) : Option Compiled := splitDivImpl (2 ^ 64) ins

theorem uint128DivmodImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : uint128DivmodImpl ins = some c) : c.Implements uint128Divmod ins :=
  splitDivImpl_sound (N := 2 ^ 128) (D := 2 ^ 128) (limit := 2 ^ 64) (by decide) (by decide) h

/-! ## Constructive execution of both 128-bit division paths -/

open LocalWitness

private def splitBias : Felt := Felt.ofInt (2^128 - 2^64)

private theorem splitBias_eq : splitBias = Felt.ofInt (2^128 - (2^64 : Nat)) := by decide

private theorem splitBound {z : Felt} (h : z.val < 2^64) : (z + splitBias).val < 2^128 := by
  have eq : splitBias.val = 2^128 - 2^64 := by decide
  have := two_pow_251_lt_PRIME
  rw [Felt.val_add_of_lt (by omega)]
  omega

/-- If the divisor does not fit into 64 bits, the quotient must fit.
The honest hint chooses the corresponding arm and the fourth range cell
checks the selected factor plus the encoded bias. -/
theorem uint128Divmod_constructed {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128)
    (pos : 0 < y.val) : ∃ c, uint128DivmodImpl binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  obtain ⟨q, r, d, hq, _, bq, br, bd, restore, product⟩ := divmod_advice hx hy pos
  -- Any flag whose arm checks the fourth cell will do.
  obtain ⟨flag, shifted, bs, arm⟩ : ∃ flag shifted : Felt, shifted.val < 2^128 ∧
      ((flag = 0 ∧ y + Felt.ofInt (2^128 - (2^64 : Nat)) = shifted) ∨
        (flag ≠ 0 ∧ q + Felt.ofInt (2^128 - (2^64 : Nat)) = shifted)) := by
    rw [← splitBias_eq]
    by_cases small : y.val < 2^64
    · exact ⟨0, _, splitBound small, .inl ⟨rfl, rfl⟩⟩
    · refine ⟨1, _, splitBound ?_, .inr ⟨by decide, rfl⟩⟩
      rw [hq, Nat.div_lt_iff_lt_mul pos]
      exact Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left (2^64) (Nat.le_of_not_lt small))
  have valid : (splitDivBody (2^64) ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩).code.all Instr.valid = true := by
    decide
  refine Joined.construct [x, y, r + 1, d, flag, shifted, y * q, q, r] [q, r, d, shifted] valid rfl
    (by simp [bq, br, bd, bs]) rfl ?_ ?_ ?_
  · exact ⟨checked rfl rfl, checked rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, congrArg some restore⟩,
      checked rfl rfl, trivial⟩
  · rcases arm with ⟨rfl, eq⟩ | ⟨nz, eq⟩
    · exact .inl ⟨rfl, ⟨_, rfl, congrArg some eq⟩, trivial⟩
    · exact .inr ⟨flag, rfl, nz, ⟨_, rfl, congrArg some eq⟩, trivial⟩
  · exact ⟨checked rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, congrArg some product⟩, trivial⟩

end HairyCairoSpec.Refine
