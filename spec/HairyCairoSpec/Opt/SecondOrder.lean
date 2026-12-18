import HairyCairoSpec.Felt

/-! # Eliminate the recursive call tree of a pure second-order recurrence

The two recursive calls consume the preceding two *natural* indices,
even though the arguments and results live in the Cairo field. The
canonical input is the bound. A subtraction always follows a nonzero
test, so the count reaches zero before it could wrap. -/

namespace HairyCairoSpec.Opt.SecondOrder

/-- The recurrence as evaluated with two recursive calls. -/
def tree (step : Felt → Felt → Felt) (first second : Felt) : Nat → Felt
  | 0 => first
  | 1 => second
  | n+2 => step (tree step first second (n+1)) (tree step first second n)

/-- Older and newer result at the loop head. -/
def rolling (step : Felt → Felt → Felt) (first second : Felt) : Nat → Felt × Felt
  | 0 => (first, second)
  | n+1 =>
    let (x, y) := rolling step first second n
    (y, step y x)

/-- The VM's field decrement agrees with natural subtraction on a taken back edge. -/
theorem decrement (count : Felt) (h : count ≠ 0) : (count - 1).val = count.val - 1 := by
  have nz : count.val ≠ 0 := fun he => h (Fin.ext he)
  have hv : (1 : Felt).val = 1 := by decide
  have lt := count.isLt
  rw [Felt.val_sub, hv, show PRIME - 1 + count.val = count.val - 1 + PRIME by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Induction invariant relating the two live cells to the original call tree. -/
theorem invariant (source target : Felt → Felt → Felt)
    (agree : ∀ x y, target x y = source x y) (first second : Felt) (n : Nat) :
    rolling target first second n =
      (tree source first second n, tree source first second (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rolling, ih, agree, tree]

/-- Zero returns directly. Every other input starts with the two bases and
performs precisely the remaining number of transitions. -/
def linear (step : Felt → Felt → Felt) (first second count : Felt) : Felt :=
  if count = 0 then first else (rolling step first second (count - 1).val).2

/-- Substituting any extensionally equal field transition preserves the result. -/
theorem linear_sound (source target : Felt → Felt → Felt)
    (agree : ∀ x y, target x y = source x y) (first second count : Felt) :
    linear target first second count = tree source first second count.val := by
  by_cases h : count = 0
  · subst count
    rfl
  · have nz : count.val ≠ 0 := fun he => h (Fin.ext he)
    rw [linear, ite_eq_right h, decrement count h, invariant source target agree]
    change tree source first second (count.val - 1 + 1) = _
    rw [Nat.sub_add_cancel (by omega)]

end HairyCairoSpec.Opt.SecondOrder
