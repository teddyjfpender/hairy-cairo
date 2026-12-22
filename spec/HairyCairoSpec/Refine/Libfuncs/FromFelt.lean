import HairyCairoSpec.Refine.Guarded
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Refine.LocalWitness
import HairyCairoSpec.Sierra.Libfuncs.FromFelt

/-! # Exact high and low limbs of a felt252

The canonical representative may be as large as PRIME - 1. The high
limb can therefore equal (PRIME - 1) / 2^128 only if the low limb is zero.
The two arms of an internal conditional establish this disjunction, and
the guarded exit forces a nonzero high limb.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The largest possible high limb. -/
abbrev top128 : Nat := 10633823966279327296825105735305134080

theorem exact_limbs {x hi lo : Felt} (h : hi.val < 2 ^ 128) (l : lo.val < 2 ^ 128)
    (eq : x = hi * Felt.ofInt (2 ^ 128) + lo)
    (bound : (hi + Felt.ofInt (-(top128 : Int)) = 0 ∧
        (lo + Felt.ofInt (2 ^ 128 - 1)).val < 2 ^ 128) ∨
      (hi + Felt.ofInt (-(top128 : Int)) ≠ 0 ∧
        (hi + Felt.ofInt (2 ^ 128 - (top128 : Int))).val < 2 ^ 128)) :
    x.val = hi.val * 2 ^ 128 + lo.val := by
  have nobig : hi.val * 2 ^ 128 + lo.val < PRIME := by
    rcases bound with ⟨cap, low⟩ | ⟨-, small⟩
    · have hcap := congrArg Fin.val cap
      have lz := shifted_bound (limit := 1) (by decide) l low
      rw [Felt.val_add, show (Felt.ofInt (-(top128 : Int))).val = PRIME - top128 by decide,
        show (0 : Felt).val = 0 by rfl] at hcap
      simp only [top128, PRIME_eq] at hcap ⊢
      omega
    · have hb := shifted_bound (limit := top128) (by decide) h small
      simp only [top128, PRIME_eq] at hb ⊢
      omega
  rw [eq, Felt.val_add, Felt.val_mul, show (Felt.ofInt (2 ^ 128)).val = 2 ^ 128 by decide,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) nobig), Nat.mod_eq_of_lt nobig]

/-- Full split fragment including the high-limb test. -/
def split128 (rc : CellRef) (k : Nat) (a : CellRef) : Guarded :=
  let hi := tmp 4
  let lo := tmp 5
  { flag := tmp 0
    ok := ⟨[atPtr a rc k], [advance rc k 1, [.deref a]]⟩
    pre := [atPtr hi rc k true, atPtr lo rc (k+1) true,
      times (tmp 1) hi (.imm (2 ^ 128)), plus a (tmp 1) (.deref lo),
      plus (tmp 2) hi (.imm (-(top128 : Int)))]
    middle := .fork ⟨tmp 2, false, [plus (tmp 3) lo (.imm (2 ^ 128 - 1)) false],
      [plus (tmp 3) hi (.imm (2 ^ 128 - (top128 : Int))) false]⟩
    fail := ⟨[atPtr (tmp 3) rc (k+2)], [advance rc k 3, [.deref hi], [.deref lo]]⟩
    guard := hi }

/-- The u128s_from_felt252 implementation. The path that finds the input below `2^128` checks
and hands on one cell. The path that splits the input checks three. -/
def uint128sFromFeltImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    (split128 rc k a).build T (some (rc, k)) (.test (tmp 0) 3 1)
  | _ => none

theorem uint128sFromFeltImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : uint128sFromFeltImpl T ins = some c) : c.Implements uint128sFromFelt ins := by
  unfold uint128sFromFeltImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  apply Guarded.sound (sem := fun _ => uint128sFromFelt) h
  intro mem s vs e
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  constructor
  · intro flag checks
    rw [RcUses.eval_nonzero (cell := tmp 0) flag] at e
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 1], [x]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inl ⟨rfl, rfl, check_bound e hp checks.1 hx⟩⟩
    simp [split128, evalRefs, eval_advance _ _ hp]
    simp [RefExpr.eval, CellExpr.eval, hx]
  · intro flag pre fork post nz
    rw [RcUses.eval_zero (cell := tmp 0) flag] at e
    obtain ⟨hi, hi₀⟩ := read_tmp s 4 e.total
    obtain ⟨lo, lo₀⟩ := read_tmp s 5 e.total
    obtain ⟨rhi, rlo, mul, sum, add, -⟩ := pre
    have eq := Option.some.inj (hx.symm.trans (read_plus sum (read_times mul hi₀ rfl) lo₀))
    have nonzero : hi.val ≠ 0 := fun h => nz (hi₀.trans (congrArg some (Fin.ext h)))
    have hhi := check_bound e hp rhi hi₀
    have hlo := check_bound e hp rlo lo₀
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3], [hi], [lo]], ?_, p + Felt.ofInt k, x, rfl,
      Or.inr ⟨rfl, hi, lo, rfl, nonzero, hlo, exact_limbs hhi hlo eq ?_⟩⟩
    · simp [split128, evalRefs, eval_advance _ _ hp]
      simp [RefExpr.eval, CellExpr.eval, hi₀, lo₀]
    · have flag := read_plus add hi₀ rfl
      rcases fork with ⟨zero, checks⟩ | ⟨v, hv, vn, checks⟩
      · exact Or.inl ⟨Option.some.inj (flag.symm.trans zero),
          check_bound e hp post.1 (read_plus checks.1 lo₀ rfl)⟩
      · exact Or.inr ⟨(Option.some.inj (flag.symm.trans hv)).symm ▸ vn,
          check_bound e hp post.1 (read_plus checks.1 hi₀ rfl)⟩

/-! ## A terminating execution for every canonical field element -/

open LocalWitness

private def limbsCompiled : Compiled := (uint128sFromFeltImpl 1000 unary).get (by decide)

/-- Small inputs fall through. Larger inputs split into two limbs and
the top high limb takes the additional low-limb check before rejoining. -/
theorem uint128sFromFelt_constructed (x : Felt) :
    ∃ c, uint128sFromFeltImpl 1000 unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  refine ⟨limbsCompiled, rfl, ?_⟩
  have outside : ∀ b ∈ limbsCompiled.branches,
      ¬ InRange start.pc limbsCompiled.size (b.exit.pc start.pc limbsCompiled.size) := by
    intro b hb
    cases hb with
    | head => decide
    | tail _ ht =>
      cases ht with
      | head => decide
      | tail _ he => cases he
  by_cases small : x.val < 2^128
  · refine construct [x, 0, 1] [x] (by decide) outside rfl rfl (by simpa using small) ?_
    refine ⟨⟨23, 68, 64⟩, 2, ?_, by decide⟩
    refine .step (t := ⟨22, 68, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[0]'(by decide)))
        (i := (limbsCompiled.code[0]'(by decide)).repr.1)
        (o := ⟨1, 0, Felt.ofInt 22, none⟩) (dstA := 67) (op0A := 63) (op1A := 1)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨23, 68, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[22]'(by decide)))
        (i := (limbsCompiled.code[13]'(by decide)).repr.1)
        (o := ⟨x, pointer, x, some x⟩) (dstA := 65) (op0A := 64) (op1A := 128)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    exact .done _
  have hp : 2^128 < PRIME := by decide
  obtain ⟨hi, lo, large, low, eq⟩ : ∃ hi lo : Felt,
      0 < hi.val ∧ lo.val < 2^128 ∧ hi.val * 2^128 + lo.val = x.val := by
    refine ⟨Felt.ofNat' (x.val / 2^128), Felt.ofNat' (x.val % 2^128), ?_⟩
    have hq := Nat.lt_of_le_of_lt (Nat.div_le_self x.val (2^128)) x.isLt
    have hl := Nat.mod_lt x.val (by decide : 0 < 2^128)
    rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (Nat.lt_trans hl hp)]
    exact ⟨Nat.div_pos (Nat.le_of_not_lt small) (by decide), hl, by rw [Nat.mul_comm, Nat.div_add_mod]⟩
  let m := Felt.ofInt (2^128)
  let t := hi + Felt.ofInt (-(top128 : Int))
  let l := Felt.ofInt (2^128 - 1)
  let h := Felt.ofInt (2^128 - (top128 : Int))
  have hx := x.isLt
  have big := two_pow_251_lt_PRIME
  have cap : hi.val ≤ top128 ∧ (hi.val = top128 → lo.val = 0) := by
    simp only [top128, PRIME_eq] at hx ⊢
    omega
  have hiBound := Nat.lt_of_le_of_lt cap.1 (by decide : top128 < 2^128)
  have nz : hi ≠ 0 := fun z => (Nat.ne_of_gt large) (congrArg Fin.val z)
  have reconstruct : hi * m + lo = x := by
    apply Fin.ext
    have hm : m.val = 2^128 := rfl
    rw [Felt.val_add, Felt.val_mul, hm, Nat.mod_eq_of_lt (by omega : hi.val * 2^128 < PRIME),
      eq, Nat.mod_eq_of_lt hx]
  have test : t = 0 ↔ hi.val = top128 := by
    rw [Fin.ext_iff]
    unfold t
    rw [Felt.val_add, show (Felt.ofInt (-(top128 : Int))).val = PRIME - top128 by decide,
      show (0 : Felt).val = 0 from rfl]
    simp only [top128, PRIME_eq] at cap ⊢
    omega
  have lowFits : t = 0 → (lo + l).val < 2^128 := by
    intro z
    have := cap.2 (test.mp z)
    have hl : l.val = 2^128 - 1 := by unfold l; decide
    rw [Felt.val_add_of_lt (by omega)]
    omega
  have highFits : t ≠ 0 → (hi + h).val < 2^128 := by
    intro ne
    have lt := Nat.lt_of_le_of_ne cap.1 (mt test.mpr ne)
    have hh : h.val = 2^128 - top128 := by unfold h; decide
    simp only [top128] at lt hh
    rw [Felt.val_add_of_lt (by omega)]
    omega
  obtain ⟨u, hu, zeroArm, nonzeroArm⟩ : ∃ u : Felt, u.val < 2^128 ∧
      (t = 0 → lo + l = u) ∧ (t ≠ 0 → hi + h = u) := by
    by_cases z : t = 0
    · exact ⟨lo + l, lowFits z, fun _ => rfl, fun ne => False.elim (ne z)⟩
    · exact ⟨hi + h, highFits z, fun eq => False.elim (z eq), fun _ => rfl⟩
  -- The indicator is zero. Cells 71 and 72 contain the high and low limbs.
  let cells := [x, 0, 0, hi * m, t, u, hi, lo]
  let checks := [hi, lo, u]
  refine construct cells checks (by decide) outside rfl rfl ?_ ?_
  · intro v hv
    simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hiBound
    · exact low
    · exact hu
  -- Both guarded paths meet at PC 17 before the external jump.
  have finish : RunIn (image limbsCompiled.code cells checks) (InRange start.pc limbsCompiled.size)
      2 ⟨17, 73, 64⟩ ⟨1000, 73, 64⟩ := by
    refine .step (t := ⟨18, 73, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[17]'(by decide)))
        (i := (limbsCompiled.code[10]'(by decide)).repr.1)
        (o := ⟨u, pointer, u, some u⟩) (dstA := 70) (op0A := 64) (op1A := 130)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨1000, 73, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[18]'(by decide)))
        (i := (limbsCompiled.code[11]'(by decide)).repr.1)
        (o := ⟨hi, 0, Felt.ofInt 982, none⟩) (dstA := 71) (op0A := 63) (op1A := 19)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial
          (by change some (if hi = 0 then 20 else 1000) = some 1000; rw [ite_eq_right nz]) rfl rfl
      all_goals rfl
    exact .done _
  refine ⟨⟨1000, 73, 64⟩, (if t = 0 then 5 else 4) + 6, ?_, by decide⟩
  refine .step (t := ⟨2, 68, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[0]'(by decide)))
      (i := (limbsCompiled.code[0]'(by decide)).repr.1)
      (o := ⟨0, 0, Felt.ofInt 22, none⟩) (dstA := 67) (op0A := 63) (op1A := 1)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨3, 69, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[2]'(by decide)))
      (i := (limbsCompiled.code[1]'(by decide)).repr.1)
      (o := ⟨hi, pointer, hi, some hi⟩) (dstA := 71) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨4, 70, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[3]'(by decide)))
      (i := (limbsCompiled.code[2]'(by decide)).repr.1)
      (o := ⟨lo, pointer, lo, some lo⟩) (dstA := 72) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨6, 71, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[4]'(by decide)))
      (i := (limbsCompiled.code[3]'(by decide)).repr.1)
      (o := ⟨hi * m, hi, m, some (hi * m)⟩) (dstA := 68) (op0A := 71) (op1A := 5)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨7, 72, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[6]'(by decide)))
      (i := (limbsCompiled.code[4]'(by decide)).repr.1)
      (o := ⟨x, hi * m, lo, some (hi * m + lo)⟩) (dstA := 65) (op0A := 68) (op1A := 72)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some reconstruct) rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨9, 73, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[7]'(by decide)))
      (i := (limbsCompiled.code[5]'(by decide)).repr.1)
      (o := ⟨t, hi, Felt.ofInt (-(top128 : Int)), some t⟩) (dstA := 69) (op0A := 71) (op1A := 8)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  by_cases ht : t = 0
  · rw [ite_eq_left ht]
    refine .step (t := ⟨11, 73, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[9]'(by decide)))
        (i := (limbsCompiled.code[6]'(by decide)).repr.1)
        (o := ⟨t, 0, Felt.ofInt 6, none⟩) (dstA := 69) (op0A := 63) (op1A := 10)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial
          (by change some (if t = 0 then 11 else 15) = some 11; rw [ite_eq_left ht]) rfl rfl
      all_goals rfl
    refine .step (t := ⟨13, 73, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[11]'(by decide)))
        (i := (limbsCompiled.code[7]'(by decide)).repr.1)
        (o := ⟨u, lo, l, some (lo + l)⟩) (dstA := 70) (op0A := 72) (op1A := 12)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some (zeroArm ht)) rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨17, 73, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[13]'(by decide)))
        (i := (limbsCompiled.code[8]'(by decide)).repr.1)
        (o := ⟨0, 0, Felt.ofInt 4, some (Felt.ofInt 4)⟩) (dstA := 63) (op0A := 63) (op1A := 14)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    exact finish
  · rw [ite_eq_right ht]
    refine .step (t := ⟨15, 73, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[9]'(by decide)))
        (i := (limbsCompiled.code[6]'(by decide)).repr.1)
        (o := ⟨t, 0, Felt.ofInt 6, none⟩) (dstA := 69) (op0A := 63) (op1A := 10)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial
          (by change some (if t = 0 then 11 else 15) = some 15; rw [ite_eq_right ht]) rfl rfl
      all_goals rfl
    refine .step (t := ⟨17, 73, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := Felt.ofInt ((wordsOf limbsCompiled.code)[15]'(by decide)))
        (i := (limbsCompiled.code[9]'(by decide)).repr.1)
        (o := ⟨u, hi, h, some (hi + h)⟩) (dstA := 70) (op0A := 71) (op1A := 16)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some (nonzeroArm ht)) rfl rfl rfl
      all_goals rfl
    exact finish

end HairyCairoSpec.Refine
