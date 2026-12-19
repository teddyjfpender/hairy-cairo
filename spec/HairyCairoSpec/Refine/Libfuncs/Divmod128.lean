import HairyCairoSpec.Refine.Join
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

private def splitCode := (splitDivBody (2^64) ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩).code
private def splitImage (x y q r d flag shifted : Felt) :=
  image splitCode [x, y, r + 1, d, flag, shifted, y * q, q, r] [q, r, d, shifted]

-- Both arms rejoin at word 14 with the same allocation pointer.
private theorem splitTail (x y q r d flag shifted : Felt) (product : y * q + r = x) :
    RunIn (splitImage x y q r d flag shifted) (InRange 0 17) 3 ⟨14, 74, 64⟩ ⟨17, 74, 64⟩ := by
  let mem := splitImage x y q r d flag shifted
  have fourth : Step mem ⟨14, 74, 64⟩ ⟨15, 74, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[14]) (i := splitCode[9].repr.1)
      (o := ⟨shifted, pointer, shifted, some shifted⟩) (dstA := 70) (op0A := 64) (op1A := 131)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have mul : Step mem ⟨15, 74, 64⟩ ⟨16, 74, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[15]) (i := splitCode[10].repr.1)
      (o := ⟨y * q, y, q, some (y * q)⟩) (dstA := 71) (op0A := 66) (op1A := 72)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have sum : Step mem ⟨16, 74, 64⟩ ⟨17, 74, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[16]) (i := splitCode[11].repr.1)
      (o := ⟨x, y * q, r, some (y * q + r)⟩) (dstA := 65) (op0A := 71) (op1A := 73)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some product) rfl rfl rfl
    all_goals rfl
  exact .step (by decide) fourth (.step (by decide) mul (.step (by decide) sum (.done _)))

private def splitBias : Felt := Felt.ofInt (2^128 - 2^64)

private theorem splitArms (x y q r d flag shifted : Felt) (product : y * q + r = x)
    (choice : (flag = 0 ∧ shifted = y + splitBias) ∨ (flag = 1 ∧ shifted = q + splitBias)) :
    ∃ n, RunIn (splitImage x y q r d flag shifted) (InRange 0 17) n
      ⟨if flag = 0 then 8 else 12, 73, 64⟩ ⟨17, 74, 64⟩ := by
  rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let mem := splitImage x y q r d 0 (y + splitBias)
    have left : Step mem ⟨8, 73, 64⟩ ⟨10, 74, 64⟩ := by
      refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[8]) (i := splitCode[6].repr.1)
        (o := ⟨y + splitBias, y, splitBias, some (y + splitBias)⟩)
        (dstA := 70) (op0A := 66) (op1A := 9)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    have skip : Step mem ⟨10, 74, 64⟩ ⟨14, 74, 64⟩ := by
      refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[10]) (i := splitCode[7].repr.1)
        (o := ⟨0, 0, 4, some 4⟩) (dstA := 63) (op0A := 63) (op1A := 11)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    exact ⟨5, .step (by decide) left (.step (by decide) skip (splitTail x y q r d 0 _ product))⟩
  · let mem := splitImage x y q r d 1 (q + splitBias)
    have right : Step mem ⟨12, 73, 64⟩ ⟨14, 74, 64⟩ := by
      refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[12]) (i := splitCode[8].repr.1)
        (o := ⟨q + splitBias, q, splitBias, some (q + splitBias)⟩)
        (dstA := 70) (op0A := 72) (op1A := 13)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    exact ⟨4, .step (by decide) right (splitTail x y q r d 1 _ product)⟩

private theorem splitTrace (x y q r d flag shifted : Felt) (restore : d + (r + 1) = y)
    (product : y * q + r = x)
    (choice : (flag = 0 ∧ shifted = y + splitBias) ∨ (flag = 1 ∧ shifted = q + splitBias)) :
    ∃ n, RunIn (splitImage x y q r d flag shifted) (InRange 0 17) n start ⟨17, 74, 64⟩ := by
  let mem := splitImage x y q r d flag shifted
  have quotCheck : Step mem start ⟨1, 68, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[0]) (i := splitCode[0].repr.1)
      (o := ⟨q, pointer, q, some q⟩) (dstA := 72) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have remCheck : Step mem ⟨1, 68, 64⟩ ⟨2, 69, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[1]) (i := splitCode[1].repr.1)
      (o := ⟨r, pointer, r, some r⟩) (dstA := 73) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have inc : Step mem ⟨2, 69, 64⟩ ⟨4, 70, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[2]) (i := splitCode[2].repr.1)
      (o := ⟨r + 1, r, 1, some (r + 1)⟩) (dstA := 67) (op0A := 73) (op1A := 3)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have gap : Step mem ⟨4, 70, 64⟩ ⟨5, 71, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[4]) (i := splitCode[3].repr.1)
      (o := ⟨y, d, r + 1, some (d + (r + 1))⟩) (dstA := 66) (op0A := 68) (op1A := 67)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some restore) rfl rfl rfl
    all_goals rfl
  have gapCheck : Step mem ⟨5, 71, 64⟩ ⟨6, 72, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[5]) (i := splitCode[4].repr.1)
      (o := ⟨d, pointer, d, some d⟩) (dstA := 68) (op0A := 64) (op1A := 130)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  have fork : Step mem ⟨6, 72, 64⟩ ⟨if flag = 0 then 8 else 12, 73, 64⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf splitCode)[6]) (i := splitCode[5].repr.1)
      (o := ⟨flag, 0, 6, none⟩) (dstA := 69) (op0A := 63) (op1A := 7)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
    all_goals rfl
  obtain ⟨n, arms⟩ := splitArms x y q r d flag shifted product choice
  exact ⟨n + 6, .step (by decide) quotCheck (.step (by decide) remCheck (.step (by decide) inc
    (.step (by decide) gap (.step (by decide) gapCheck (.step (by decide) fork arms)))))⟩

private theorem splitBound {z : Felt} (h : z.val < 2^64) : (z + splitBias).val < 2^128 := by
  have eq : splitBias.val = 2^128 - 2^64 := by decide
  have bound : z.val + splitBias.val < 2^128 := by omega
  rw [Felt.val_add_of_lt (Nat.lt_trans bound (by decide : 2^128 < PRIME))]
  exact bound

/-- If the divisor does not fit into 64 bits, the quotient must fit.
The honest hint chooses the corresponding arm and the fourth range cell
checks the selected factor plus the encoded bias. -/
theorem uint128Divmod_constructed {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128)
    (pos : 0 < y.val) : ∃ c, uint128DivmodImpl binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  obtain ⟨q, r, d, hq, _, bq, br, bd, restore, product⟩ := divmod_advice hx hy pos
  have pick : ∃ flag shifted : Felt, shifted.val < 2^128 ∧
      ((flag = 0 ∧ shifted = y + splitBias) ∨ (flag = 1 ∧ shifted = q + splitBias)) := by
    by_cases small : y.val < 2^64
    · exact ⟨0, _, splitBound small, .inl ⟨rfl, rfl⟩⟩
    · have smallQ : q.val < 2^64 := by
        rw [hq, Nat.div_lt_iff_lt_mul pos]
        exact Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left (2^64) (Nat.le_of_not_lt small))
      exact ⟨1, _, splitBound smallQ, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨flag, shifted, bs, choice⟩ := pick
  obtain ⟨n, trace⟩ := splitTrace x y q r d flag shifted restore product choice
  refine ⟨_, rfl, ?_⟩
  refine construct [x, y, r + 1, d, flag, shifted, y * q, q, r] [q, r, d, shifted]
    (by change (wordsOf splitCode).length ≤ 64; decide)
    (by intro b hb; simp only [List.mem_singleton] at hb; subst b; dsimp only [Compiled.size]; decide)
    rfl rfl (by simp [bq, br, bd, bs]) ?_
  exact ⟨⟨17, 74, 64⟩, n, trace, by dsimp only [Compiled.size]; decide⟩

end HairyCairoSpec.Refine
