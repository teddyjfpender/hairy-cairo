import HairyCairoChecker.Improve.OpenZeppelin.AllowanceLow

/-! # Allowance case where only the high limb differs from the maximum -/

namespace HairyCairoChecker.Improve.OpenZeppelin.Coverage

set_option Elab.async false
-- Rechecking all complementary paths can exceed the default elaboration budget.
set_option maxHeartbeats 2000000

/-- Allowance case where only the high limb differs from the maximum. -/
theorem high_covers :
    Partition.batch transferFromOutline transferFromCode steps creditCut [true,false,true] = true := by
  -- Unequal high limbs with and without borrow, or equal limbs.
  refine Partition.combine (Partition.combine ?_ ?_) (Partition.combine ?_ (by decide +kernel))
  all_goals
    -- Allowance exits, then the same cases for the debit.
    refine Partition.combine ?_ (by decide +kernel)
    refine Partition.combine (Partition.combine ?_ ?_) (Partition.combine ?_ (by decide +kernel))
    all_goals apply Partition.combine <;> decide +kernel

end HairyCairoChecker.Improve.OpenZeppelin.Coverage
