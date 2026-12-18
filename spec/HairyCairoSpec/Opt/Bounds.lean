import HairyCairoSpec.Sierra.Libfuncs.Arith
import HairyCairoSpec.Sierra.Libfuncs.Uint
import HairyCairoSpec.Sierra.Libfuncs.Gas

/-! Local O1 proof rules. The source operation consumes a range-check cell.
The caller must separately transport the pointer and establish the operand bounds. -/

namespace HairyCairoSpec.Opt

open HairyCairoSpec.Sierra

/-- Inclusive bounds, checked against an exclusive unsigned limit. -/
def addFits (a b limit : Nat) : Bool := decide (a + b < limit ∧ limit ≤ PRIME)

/-- A successful interval check rules out the overflow edge and proves the
field expression computes exactly the checked integer result. -/
theorem addFits_sound {a b limit : Nat} {x y : Felt} (rc : Felt)
    (hx : x.val ≤ a) (hy : y.val ≤ b) (ok : addFits a b limit = true) :
    (uintOverflowingAdd limit).pre [[rc], [x], [y]] ∧
    ∀ br outs, (uintOverflowingAdd limit).rel br [[rc], [x], [y]] outs ↔
      br = 0 ∧ outs = [[rc + 1], [x + y]] := by
  simp only [addFits, decide_eq_true_eq] at ok
  have pre : (uintOverflowingAdd limit).pre [[rc], [x], [y]] :=
    ⟨rc, x, y, rfl, by omega, by omega⟩
  have good : (uintOverflowingAdd limit).rel 0 [[rc], [x], [y]] [[rc + 1], [x + y]] :=
    ⟨rc, x, y, x + y, rfl, rfl, Or.inl ⟨rfl, by omega, Felt.val_add_of_lt (by omega)⟩⟩
  refine ⟨pre, fun br outs => ⟨fun h => uintOverflowingAdd_det limit _ _ _ _ _ pre h good, ?_⟩⟩
  rintro ⟨rfl, rfl⟩
  exact good

/-- A downcast proven in range always takes the identity branch. -/
theorem downcastFits_sound {hi src dst : Nat} {x : Felt} (rc : Felt)
    (hx : x.val ≤ hi) (hs : hi < src) (hd : hi < dst) :
    ∀ br outs, (downcast src dst).rel br [[rc], [x]] outs ↔
      br = 0 ∧ outs = [[rc + 1], [x]] := by
  have pre : (downcast src dst).pre [[rc], [x]] := ⟨rc, x, rfl, by omega⟩
  have good : (downcast src dst).rel 0 [[rc], [x]] [[rc + 1], [x]] :=
    ⟨rc, x, rfl, Or.inl ⟨rfl, by omega, rfl⟩⟩
  intro br outs
  refine ⟨fun h => downcast_det src dst _ _ _ _ _ pre h good, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact good

/-- The producer's interval product must stay below both the destination and field limits. -/
theorem wideMulFits_sound {a b limit dst : Nat} {x y : Felt}
    (hx : x.val ≤ a) (hy : y.val ≤ b) (ha : a < limit) (hb : b < limit)
    (fit : a * b < dst) (field : dst ≤ PRIME) :
    (x * y).val < dst ∧ ∀ br outs, (uintWideMul limit).rel br [[x], [y]] outs ↔
      br = 0 ∧ outs = [[x * y]] := by
  have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hy) fit
  have eq : (x * y).val = x.val * y.val := by
    rw [Felt.val_mul, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small field)]
  have pre : (uintWideMul limit).pre [[x], [y]] := ⟨x, y, rfl, by omega, by omega⟩
  have good : (uintWideMul limit).rel 0 [[x], [y]] [[x * y]] :=
    ⟨rfl, x, y, x * y, rfl, rfl, eq⟩
  refine ⟨eq.symm ▸ small, fun br outs => ⟨fun h => uintWideMul_det limit _ _ _ _ _ pre h good, ?_⟩⟩
  rintro ⟨rfl, rfl⟩
  exact good

/-- Observable result of a sequence of plain withdrawals, including the
first unsuccessful iteration and its untouched gas balance. -/
def charges : Nat → List Nat → List (Bool × Nat)
  | _, [] => []
  | g, k :: ks => if k ≤ g then (true, g - k) :: charges (g - k) ks else [(false, g)]

/-- Each step of the trace agrees with the actual Sierra withdrawal relation. -/
theorem charges_step {k br : Nat} {rc g : Felt} {outs : List (List Felt)}
    (step : (withdrawGas k).rel br [[rc], [g]] outs) (ks : List Nat) :
    ∃ r : Felt, outs = [[rc + 1], [r]] ∧
      charges g.val (k :: ks) =
        (decide (br = 0), r.val) :: (if br = 0 then charges r.val ks else []) := by
  obtain ⟨rc', g', r, h, rfl, cases⟩ := step
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨r, rfl, ?_⟩
  rcases cases with ⟨rfl, ok, eq⟩ | ⟨rfl, low, rfl⟩
  · simp [charges, ok, eq]
  · simp [charges, Nat.not_le.mpr low]

/-- Regrouping iterations across a peeled prefix preserves *all* budget outcomes
provided their cost sequence is unchanged, including failure inside the prefix. -/
theorem charges_append (before after : List Nat) (g : Nat) :
    charges g (before ++ after) =
      charges g before ++ (if before.sum ≤ g then charges (g - before.sum) after else []) := by
  induction before generalizing g with
  | nil => simp [charges]
  | cons k ks ih =>
    simp only [List.cons_append, charges, List.sum_cons]
    by_cases h : k ≤ g
    · have equiv : k + ks.sum ≤ g ↔ ks.sum ≤ g - k := by omega
      simp only [h, ↓reduceIte, ih (g - k), List.cons_append, Nat.sub_sub, equiv]
    · simp [h, show ¬ k + ks.sum ≤ g by omega]

example : addFits 254 1 256 = true := by decide
example : addFits 255 1 256 = false := by decide
example : charges 6 [4, 3] = [(true, 2), (false, 2)] := by decide
example : charges 7 [4, 3] = [(true, 3), (true, 0)] := by decide

end HairyCairoSpec.Opt
