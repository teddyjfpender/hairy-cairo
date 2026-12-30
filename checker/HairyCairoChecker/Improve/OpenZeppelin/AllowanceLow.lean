import HairyCairoChecker.Improve.OpenZeppelin.Relocate

/-! # Allowance case where the low limb differs from the maximum -/

namespace HairyCairoChecker.Improve.OpenZeppelin.Coverage

set_option Elab.async false
-- Rechecking all complementary paths can exceed the default elaboration budget.
set_option maxHeartbeats 2000000

/-- After the debit, partition the recipient credit and its early exits.
Only the scheduling depends on these addresses. Both branches of every
partition are required by `Partition.combine`. -/
def creditCut (i b : Nat) : Option Bool :=
  if i == 3439 then some (b == 0)
  else if b != 0 && (i == 3237 || i == 3245 || i == 3433) then some false
  else allowanceCut i b

/-- Allowance case where the low limb differs from the maximum. -/
theorem low_covers :
    Partition.batch transferFromOutline transferFromCode steps creditCut [true,true] = true := by
  -- Unequal high limbs with and without borrow, or equal limbs.
  refine Partition.combine (Partition.combine ?_ ?_) (Partition.combine ?_ (by decide +kernel))
  all_goals
    -- Allowance exits, then the same cases for the debit.
    refine Partition.combine ?_ (by decide +kernel)
    refine Partition.combine (Partition.combine ?_ ?_) (Partition.combine ?_ (by decide +kernel))
    all_goals apply Partition.combine <;> decide +kernel

end HairyCairoChecker.Improve.OpenZeppelin.Coverage
