import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Sierra.Libfuncs.Signed

/-! # Signed differences, ranges and gas reserves

Upstream int/mod.rs, int/signed.rs, range.rs and gas_reserve.rs in
cairo-lang-sierra-to-casm 2.19.6. The signed and unsigned cases use the
same CASM comparison trick. A direct range check of the difference witnesses
the positive branch. A range check after adding 2^128 witnesses a strictly
negative difference. The proof derives the comparison from the asserted
cells alone and uses the signed interpretation of the input cells.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The unsigned and signed wide products share the deferred expression. -/
theorem intWideMulImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : uintWideMulImpl ins = some c) : c.Implements intWideMul ins := by
  unfold uintWideMulImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  apply implements_of_noCode
  intro mem s vs hvs _
  obtain ⟨x, vs, hx, h₁, rfl⟩ := inputCell ha hvs
  obtain ⟨y, vs, hy, h₂, rfl⟩ := inputOperand hb h₁
  cases h₂
  refine ⟨[[x * y]], ?_, rfl, x, y, rfl, by rw [asInt_mul]⟩
  simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy]

theorem diff_nonneg {x y : Felt} {L : Nat} (hL : L ≤ 2 ^ 128) (near : Near L x y)
    (hd : (x - y).val < 2 ^ 128) : asInt y ≤ asInt x ∧ x - y = Felt.ofInt (asInt x - asInt y) := by
  rw [asInt_sub, PRIME_eq] at hd
  unfold Near at near
  exact ⟨by omega, Fin.ext (by rw [asInt_sub, Felt.val_ofInt])⟩

theorem diff_neg {x y : Felt} {L : Nat} (hL : L ≤ 2 ^ 128) (near : Near L x y)
    (hd : (x - y + Felt.ofInt (2 ^ 128)).val < 2 ^ 128) :
    asInt x < asInt y ∧ x - y + Felt.ofInt L = Felt.ofInt (asInt x - asInt y + L) := by
  rw [Felt.val_add, asInt_sub, val_two128, PRIME_eq] at hd
  unfold Near at near
  refine ⟨by omega, Fin.ext ?_⟩
  rw [Felt.val_add, asInt_sub, Felt.val_ofInt, Felt.val_ofInt, PRIME_eq]
  omega

/-- In the 128-bit case the checked cell itself is the wrapped difference. -/
def negativeDiff (L : Nat) : CellExpr :=
  if L = 2 ^ 128 then .deref (tmp 2) else .binOp .add (tmp 1) (.imm L)

/-- The two paths of build_small_diff. -/
def intDiffImpl (L : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let test : Choice := ⟨[diff (tmp 1) a (.deref b)], tmp 0, true,
      ⟨[atPtr (tmp 1) rc k], [rcNext rc k, [.deref (tmp 1)]]⟩,
      ⟨[plus (tmp 2) (tmp 1) (.imm (2 ^ 128)), atPtr (tmp 2) rc k],
        [rcNext rc k, [negativeDiff L]]⟩⟩
    if L ≤ 2 ^ 128 then test.build T (some (rc, k)) 1 else none
  | _ => none

theorem intDiffImpl_sound {L : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : intDiffImpl L T ins = some c) : c.Implements (intDiff L) ins := by
  unfold intDiffImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hL
  apply Choice.sound (sem := fun _ => intDiff L) h
  intro mem s vs e holds _ _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, h₃, rfl⟩ := inputCell hb h₂
  cases h₃
  obtain ⟨_, _, _, he, near⟩ := e.typed
  simp only [List.cons.injEq, and_true, List.reverse_nil] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hd := read_diff holds.1 hx hy
  constructor
  · intro _ checks
    obtain ⟨le, val⟩ := diff_nonneg hL near (check_bound e hp checks.1 hd)
    refine ⟨[[p + Felt.ofInt k + 1], [x - y]], ?_, p + Felt.ofInt k, x, y, rfl,
      Or.inl ⟨rfl, le, by rw [val]⟩⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hd]
  · intro _ checks
    have hw := read_plus checks.1 hd rfl
    obtain ⟨lt, val⟩ := diff_neg hL near (check_bound e hp checks.2.1 hw)
    refine ⟨[[p + Felt.ofInt k + 1], [x - y + Felt.ofInt L]], ?_, p + Felt.ofInt k, x, y, rfl,
      Or.inr ⟨rfl, lt, by rw [val]⟩⟩
    simp [evalRefs, rcNext_eval hp]
    by_cases h128 : L = 2 ^ 128
    · subst L
      simp [negativeDiff, RefExpr.eval, CellExpr.eval, hw]
    · simp [negativeDiff, h128, RefExpr.eval, CellExpr.eval, hd, DerefOrImm.eval]

open LocalWitness

-- The standalone signed comparison and unsigned subtraction emit exactly
-- the same instructions, branches and width-dependent output references.
private theorem intDiff_eq_sub {L : Nat} (hL : L ≤ 2^128) :
    intDiffImpl L 1000 binary = uintOverflowingSubImpl L 1000 binary := by
  simp only [binary, intDiffImpl, hL, ite_eq_left, uintOverflowingSubImpl, RefExpr.asDeref,
    RefExpr.asBuffer, Option.bind_eq_bind, Option.bind_some, Choice.build]
  simp only [Choice.code, Choice.pre, Choice.bad, Choice.good, Choice.test, Choice.go, Choice.j, Choice.d]
  by_cases eq : L = 2^128 <;> simp only [negativeDiff, subOverflowOut, eq, ite_true, ite_false] <;> rfl

/-- Signed comparison has a standalone execution for every pair admitted
by the Sierra difference relation, including negative field representatives. -/
theorem intDiff_constructed {L : Nat} (hL : L ≤ 2^128) {x y : Felt} (near : Near L x y) :
    ∃ c, intDiffImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  rw [intDiff_eq_sub hL]
  apply sub_checked_constructed
  unfold Near at near
  rw [Felt.val_add, asInt_sub, val_two128, PRIME_eq]
  omega

/-- The range constructor computes end - start with the result below the flag. -/
def intRangeTryNewImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let test : Choice := ⟨[diff (tmp 0) b (.deref a)], tmp 1, true,
      ⟨[atPtr (tmp 0) rc k], [rcNext rc k, [.deref a, .deref b]]⟩,
      ⟨[plus (tmp 2) (tmp 0) (.imm (2 ^ 128)), atPtr (tmp 2) rc k],
        [rcNext rc k, [.deref b, .deref b]]⟩⟩
    test.build T (some (rc, k)) 1
  | _ => none

theorem intRangeTryNewImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : intRangeTryNewImpl T ins = some c) : c.Implements intRangeTryNew ins := by
  unfold intRangeTryNewImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, h⟩ := h
  apply Choice.sound (sem := fun _ => intRangeTryNew) h
  intro mem s vs e holds _ _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, h₃, rfl⟩ := inputCell hb h₂
  cases h₃
  obtain ⟨_, _, _, he, near⟩ := e.typed
  simp only [List.cons.injEq, and_true, List.reverse_nil] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hd := read_diff holds.1 hy hx
  constructor
  · intro _ checks
    have le := (diff_nonneg (Nat.le_refl _) near (check_bound e hp checks.1 hd)).1
    refine ⟨[[p + Felt.ofInt k + 1], [x, y]], ?_, p + Felt.ofInt k, x, y, rfl,
      Or.inl ⟨rfl, le, rfl⟩⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hx, hy]
  · intro _ checks
    have hw := read_plus checks.1 hd rfl
    have lt := (diff_neg (Nat.le_refl _) near (check_bound e hp checks.2.1 hw)).1
    refine ⟨[[p + Felt.ofInt k + 1], [y, y]], ?_, p + Felt.ofInt k, x, y, rfl,
      Or.inr ⟨rfl, lt, rfl⟩⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hy]

/-- Test the range endpoints before emitting the next range and its old head. -/
def intRangePopImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [arg] => do
    let (a, b) ← arg.asArray
    let test : Test := ⟨[diff (tmp 0) b (.deref a)], tmp 0, [],
      [[.binOp .add a (.imm 1), .deref b], [.deref a]]⟩
    test.build T
  | _ => none

theorem intRangePopImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : intRangePopImpl T ins = some c) : c.Implements intRangePop ins := by
  unfold intRangePopImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨a, b⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  apply Test.sound (sem := fun _ => intRangePop) h
  intro mem s vs e holds flag hf
  obtain ⟨x, y, vs, hx, hy, hvs, rfl⟩ := inputPair ha e.inputs
  cases hvs
  cases hf.symm.trans (read_diff holds.1 hy hx)
  constructor
  · exact fun z => ⟨[], rfl, x, y, rfl, Or.inl ⟨rfl, (delta_zero.mp z).symm, rfl⟩⟩
  · intro nz
    refine ⟨[[x + 1, y], [x]], ?_, x, y, rfl,
      Or.inr ⟨rfl, fun eq => nz (delta_zero.mpr eq.symm), rfl⟩⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy, DerefOrImm.eval,
      show Felt.ofInt 1 = 1 by decide]

/-- Reserve the requested amount only on the affordable branch. -/
def gasReserveCreateImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let test : Choice := ⟨[diff (tmp 1) a (.deref b)], tmp 0, true,
      ⟨[atPtr (tmp 1) rc k], [rcNext rc k, [.deref (tmp 1)], [.deref b]]⟩,
      ⟨[plus (tmp 2) (tmp 1) (.imm (2 ^ 128)), atPtr (tmp 2) rc k],
        [rcNext rc k, [.deref a]]⟩⟩
    test.build T (some (rc, k)) 1
  | _ => none

theorem gasReserveCreateImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : gasReserveCreateImpl T ins = some c) : c.Implements gasReserveCreate ins := by
  unfold gasReserveCreateImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, h⟩ := h
  apply Choice.sound (sem := fun _ => gasReserveCreate) h
  intro mem s vs e holds _ _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, h₃, rfl⟩ := inputCell hb h₂
  cases h₃
  obtain ⟨_, _, _, he, smallX, smallY⟩ := e.typed
  simp only [List.cons.injEq, and_true, List.reverse_nil] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have near : Near (2 ^ 128) x y := by
    simp [Near, asInt, smallX, smallY]
    omega
  have hd := read_diff holds.1 hx hy
  constructor
  · intro _ checks
    obtain ⟨le, val⟩ := diff_nonneg (Nat.le_refl _) near (check_bound e hp checks.1 hd)
    simp [asInt, smallX, smallY] at le val
    refine ⟨[[p + Felt.ofInt k + 1], [x - y], [y]], ?_, p + Felt.ofInt k, x, y, rfl,
      Or.inl ⟨rfl, le, ?_⟩⟩
    · simp [evalRefs, rcNext_eval hp]
      simp [RefExpr.eval, CellExpr.eval, hd, hy]
    · rw [← Felt.ofInt_natCast, Int.natCast_sub le, val]
  · intro _ checks
    have hw := read_plus checks.1 hd rfl
    have lt := (diff_neg (Nat.le_refl _) near (check_bound e hp checks.2.1 hw)).1
    simp [asInt, smallX, smallY] at lt
    refine ⟨[[p + Felt.ofInt k + 1], [x]], ?_, p + Felt.ofInt k, x, y, rfl,
      Or.inr ⟨rfl, lt, rfl⟩⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hx]

end HairyCairoSpec.Refine
