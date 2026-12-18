import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Sierra.Libfuncs.Index

/-! # Selector encoding and single-bound tests -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Upstream computes (2n - 1) / 2 in the field. For a long enum this
representative is (PRIME-1)/2 + n. -/
def selectorHalf (n : Nat) : Int := ((PRIME - 1) / 2 + n : Nat)

theorem selector_index {n : Nat} {x : Felt} (hn : n ≤ 127) (hx : x.val < n) :
    (x - Felt.ofInt (selectorHalf n)) * Felt.ofInt (-2) = Felt.ofInt (longSelector n x.val) := by
  rw [asInt_mul, asInt_ofInt (by decide) (by decide)]
  have m : (Felt.ofInt (selectorHalf n)).val = (PRIME - 1) / 2 + n := by
    rw [selectorHalf, Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (by simp only [PRIME_eq]; omega)]
  have ha : asInt (x - Felt.ofInt (selectorHalf n)) = (x.val : Int) - selectorHalf n := by
    unfold asInt
    rw [Felt.val_sub, m, Nat.mod_eq_of_lt (by simp only [PRIME_eq]; omega)]
    simp only [selectorHalf, PRIME_eq]
    split <;> omega
  rw [ha, show ((x.val : Int) - selectorHalf n) * -2 = longSelector n x.val + PRIME by
    simp only [longSelector, selectorHalf, PRIME_eq]; omega]
  apply Fin.ext
  rw [Felt.val_ofInt, Felt.val_ofInt, Int.add_emod_right]

/-- For long enums the multiplication by -2 is a deferred reference. -/
def indexEnumImpl (n : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let a ← r.asDeref
    if n ≤ 2 then linear [] [[.deref a]]
    else if n ≤ 127 then
      linear [diff (tmp 0) a (.imm (selectorHalf n))] [[.binOp .mul (tmp 0) (.imm (-2))]]
    else none
  | _ => none

theorem indexEnumImpl_sound {n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : indexEnumImpl n ins = some c) : c.Implements (indexEnum n) ins := by
  unfold indexEnumImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i small
    apply linear_sound (sem := fun _ => indexEnum n) h
    intro mem s vs e _
    obtain ⟨x, _, hx, tail, rfl⟩ := inputCell ha e.inputs
    cases tail
    exact ⟨[[x]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hx], rfl, x, rfl,
      by simp [small]⟩
  rename_i long
  split at h
  case isFalse => cases h
  rename_i hn
  apply linear_sound (sem := fun _ => indexEnum n) h
  intro mem s vs e checks
  obtain ⟨x, _, hx, tail, rfl⟩ := inputCell ha e.inputs
  cases tail
  obtain ⟨_, he, lt⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  subst he
  have diff₀ := read_diff checks.1 hx rfl
  refine ⟨[[Felt.ofInt (longSelector n x.val)]], ?_, rfl, x, rfl, by simp [long]⟩
  simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, diff₀, selector_index hn lt]

/-- Add a small signed shift, emitting no temporary if the shift is zero. -/
def shiftedCheck (rc : CellRef) (k : Nat) (a : CellRef) (shift : Int) : Checks :=
  if shift = 0 then [atPtr a rc k]
  else [plus (tmp 1) a (.imm shift), atPtr (tmp 1) rc k]

theorem shiftedCheck_bound {mem : Memory} {s : Registers} {sem : LibfuncSem} {ins : List RefExpr}
    {vs : List Value} {rc a : CellRef} {k : Nat} {p x : Felt} {shift : Int}
    (e : Entry mem s sem ins vs (some (rc, k)) 1) (hp : rc.read mem s = some p)
    (hx : a.read mem s = some x) (h : (shiftedCheck rc k a shift).Holds mem s) :
    (x + Felt.ofInt shift).val < 2 ^ 128 := by
  unfold shiftedCheck at h
  split at h
  · rename_i hz
    subst shift
    rw [show Felt.ofInt 0 = 0 by decide, Fin.add_zero]
    exact check_bound e hp h.1 hx
  · exact check_bound e hp h.2.1 (read_plus h.1 hx rfl)

/-- In the whole machine-integer range, a shifted range check certifies
the corresponding inequalities over integers, including negative values. -/
theorem range_shift {x : Felt} {d : Int} (typed : machineInteger x)
    (low : -(2 ^ 129) ≤ d) (high : d ≤ 2 ^ 129)
    (h : (x + Felt.ofInt d).val < 2 ^ 128) :
    0 ≤ asInt x + d ∧ asInt x + d < 2 ^ 128 := by
  have lt := x.isLt
  rw [Felt.val_add, Felt.val_ofInt] at h
  simp only [machineInteger, asInt, PRIME_eq] at typed h lt ⊢
  split at typed <;> split <;> omega

/-- Test against a boundary, keeping the original value on either side. -/
def constrainIntImpl (bound T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let outs := [rcNext rc k, [.deref a]]
    if -(2 ^ 128) ≤ bound ∧ bound ≤ 2 ^ 128 then
      (Choice.mk [] (tmp 0) true
        ⟨shiftedCheck rc k a (2 ^ 128 - bound), outs⟩
        ⟨shiftedCheck rc k a (-bound), outs⟩).build T (some (rc, k)) 1
    else none
  | _ => none

theorem constrainIntImpl_sound {bound T : Int} {ins : List RefExpr} {c : Compiled}
    (h : constrainIntImpl bound T ins = some c) : c.Implements (constrainInt bound) ins := by
  unfold constrainIntImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i limits
  apply Choice.sound (sem := fun _ => constrainInt bound) h
  intro mem s vs e _ _ _
  obtain ⟨p, _, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, _, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  obtain ⟨_, _, he, typed⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  have outputs : evalRefs mem s [rcNext rc k, [.deref a]] =
      some [[p + Felt.ofInt k + 1], [x]] := by
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hx]
  constructor
  · intro _ checks
    have h := range_shift (d := 2 ^ 128 - bound) typed (by omega) (by omega)
      (shiftedCheck_bound e hp hx checks)
    exact ⟨_, outputs, p + Felt.ofInt k, x, rfl, rfl, Or.inl ⟨rfl, by omega⟩⟩
  · intro _ checks
    have h := range_shift (d := -bound) typed (by omega) (by omega)
      (shiftedCheck_bound e hp hx checks)
    exact ⟨_, outputs, p + Felt.ofInt k, x, rfl, rfl, Or.inr ⟨rfl, by omega⟩⟩

/-- Only the lower boundary at zero can fail. -/
def downcastNonnegativeImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    (Choice.mk [] (tmp 0) true
      ⟨shiftedCheck rc k a 0, [rcNext rc k, [.deref a]]⟩
      ⟨shiftedCheck rc k a (2 ^ 128), [rcNext rc k]⟩).build T (some (rc, k)) 1
  | _ => none

theorem downcastNonnegativeImpl_sound (limit : Int) {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : downcastNonnegativeImpl T ins = some c) :
    c.Implements (downcastNonnegative limit) ins := by
  unfold downcastNonnegativeImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  apply Choice.sound (sem := fun _ => downcastNonnegative limit) h
  intro mem s vs e _ _ _
  obtain ⟨p, _, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, _, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  obtain ⟨_, _, he, typed, upper⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  constructor
  · intro _ checks
    have h := range_shift (d := 0) typed (by decide) (by decide) (shiftedCheck_bound e hp hx checks)
    refine ⟨[[p + Felt.ofInt k + 1], [x]], ?_, p + Felt.ofInt k, x, rfl,
      Or.inl ⟨rfl, by omega, upper, rfl⟩⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hx]
  · intro _ checks
    have h := range_shift (d := 2 ^ 128) typed (by decide) (by decide)
      (shiftedCheck_bound e hp hx checks)
    exact ⟨[[p + Felt.ofInt k + 1]], by simp [evalRefs, rcNext_eval hp],
      p + Felt.ofInt k, x, rfl, Or.inr ⟨rfl, by omega, rfl⟩⟩

end HairyCairoSpec.Refine
