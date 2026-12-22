import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Sierra.Libfuncs.FieldCast

/-! # General field downcasts

The two successful range checks establish membership after translation
by the lower endpoint. The failure arm uses the complementary interval
translated by the upper endpoint. Each of the three affine adjustments
is omitted by upstream when its constant is zero.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The strict guard for the two-limb complementary decomposition. -/
def fieldCastLimit : Nat := PRIME % (2 ^ 128 - 1)

/-- Corner cases where the shift is zero directly range check the input. -/
def adjustedCheck (rc : CellRef) (k : Nat) (a : CellRef) (i : Int) (slot : Nat) : Checks :=
  if i = 0 then [atPtr a rc k]
  else [plus (tmp slot) a (.imm i), atPtr (tmp slot) rc k]

variable {mem : Memory} {s : Registers} {vs : List Value} {ins : List RefExpr}
    {sem : LibfuncSem} {rc a : CellRef} {k j slot : Nat} {p x : Felt} {lo hi : Int}

theorem adjustedCheck_bound {i : Int} (e : Entry mem s sem ins vs (some (rc, k)) 2)
    (hp : rc.read mem s = some p) (hx : a.read mem s = some x)
    (h : (adjustedCheck rc j a i slot).Holds mem s) (lt : j < k + 2 := by omega) :
    (x + Felt.ofInt i).val < 2 ^ 128 := by
  unfold adjustedCheck at h
  split at h
  · rename_i zero
    rw [zero, show Felt.ofInt 0 = 0 by decide, Fin.add_zero]
    exact check_bound e hp h.1 hx lt
  exact check_bound e hp h.2.1 (read_plus h.1 hx rfl) lt

theorem fieldCast_success (pos : lo < hi) (small : (hi - lo).toNat < fieldCastLimit)
    (left : (x + Felt.ofInt (-lo)).val < 2 ^ 128)
    (right : (x + Felt.ofInt (2 ^ 128 - hi)).val < 2 ^ 128) :
    represents x lo hi := by
  have := two_pow_251_lt_PRIME
  have bound : fieldCastLimit < 2 ^ 128 := by decide
  apply (represents_iff (by omega)).mpr
  apply shifted_bound (by omega) left
  rw [Felt.add_assoc', show Felt.ofInt (-lo) + Felt.ofInt (2 ^ 128 - ((hi - lo).toNat : Int)) =
    Felt.ofInt (2 ^ 128 - hi) from ?_]
  · exact right
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofInt, Felt.val_ofInt, Felt.val_ofInt]
  simp only [PRIME_eq]
  omega

theorem fieldCast_failure (h : (x - Felt.ofInt hi).val < PRIME - (hi - lo).toNat) :
    ¬represents x lo hi := by
  rintro ⟨i, l, u, rfl⟩
  rw [Felt.val_sub, Felt.val_ofInt, Felt.val_ofInt] at h
  simp only [PRIME_eq] at h
  omega

/-- The two range checks on success, and the split with a guarded jump on failure. -/
def fieldCastBlock (rc : CellRef) (k : Nat) (a : CellRef) (lo hi : Int) : Guarded :=
  let limit := PRIME - (hi - lo).toNat
  let success := adjustedCheck rc k a (-lo) 1 ++
    adjustedCheck rc (k+1) a (2 ^ 128 - hi) (if lo = 0 then 1 else 2)
  { flag := tmp 0
    ok := ⟨success, [advance rc k 2, [.deref a]]⟩
    pre := if hi = 0 then splitTwo rc k a limit 1
           else diff (tmp 1) a (.imm hi) :: splitTwo rc k (tmp 1) limit 2
    middle := .empty
    fail := ⟨[], [advance rc k 3]⟩
    guard := if hi = 0 then tmp 5 else tmp 6 }

/-- Build a field downcast to the given half-open interval. Success checks two cells, failure
three. -/
def fieldDowncastImpl (lo hi : Int) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    if lo < hi ∧ (hi - lo).toNat < fieldCastLimit then
      (fieldCastBlock rc k a lo hi).build T (some (rc, k)) (.test (tmp 0) 3 2)
    else none
  | _ => none

theorem fieldDowncastImpl_sound {T : Int} {c : Compiled}
    (h : fieldDowncastImpl lo hi T ins = some c) :
    c.Implements (fieldDowncast lo hi) ins := by
  unfold fieldDowncastImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i limits
  apply Guarded.sound (sem := fun _ => fieldDowncast lo hi) h
  intro mem s vs e
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  constructor
  · intro flag checks
    rw [RcUses.eval_nonzero (cell := tmp 0) flag] at e
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 2], [x]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · simp [fieldCastBlock, evalRefs, eval_advance _ _ hp]
      simp [RefExpr.eval, CellExpr.eval, hx]
    · obtain ⟨left, right⟩ := Checks.holds_append checks
      exact fieldCast_success limits.1 limits.2
        (adjustedCheck_bound e hp hx left) (adjustedCheck_bound e hp hx right)
  · intro flag checks _ _ nz
    rw [RcUses.eval_zero (cell := tmp 0) flag] at e
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inr ⟨rfl, rfl, fieldCast_failure ?_⟩⟩
    · simp [fieldCastBlock, evalRefs, eval_advance _ _ hp]
    · by_cases zero : hi = 0
      · subst hi
        simp only [fieldCastBlock, ↓reduceIte] at checks nz
        rw [show x - Felt.ofInt 0 = x by
          apply Fin.ext
          rw [Felt.val_sub, show (Felt.ofInt 0).val = 0 by decide, Nat.sub_zero,
            Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]]
        exact splitTwo_bound e hp hx checks nz
      · simp only [fieldCastBlock, zero, ↓reduceIte] at checks nz
        exact splitTwo_bound e hp (read_diff checks.1 hx rfl) checks.2 nz

theorem fieldDowncastImpl_constrained {T : Int} {c : Compiled}
    (h : fieldDowncastImpl lo hi T ins = some c) :
    c.HintsConstrained (fieldDowncast lo hi) ins :=
  hintsConstrained (fieldDowncast_det lo hi) (fieldDowncastImpl_sound h)

end HairyCairoSpec.Refine
