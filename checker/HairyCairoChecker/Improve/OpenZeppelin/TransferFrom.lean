import HairyCairoChecker.Improve.OpenZeppelin.AllowanceHigh

/-! # Path coverage of `transfer_from` -/

namespace HairyCairoChecker.Improve.OpenZeppelin.Coverage

set_option Elab.async false
-- Rechecking all complementary paths can exceed the default elaboration budget.
set_option maxHeartbeats 2000000

/-- All paths of `transfer_from` meet its outline. -/
theorem transferFrom_covers : transferFromOutline.covers transferFromCode steps = true := by
  apply Partition.covers (select := creditCut)
  -- Early exits, the two finite allowance cases and unlimited allowance.
  refine Partition.combine (Partition.combine low_covers (Partition.combine high_covers ?_)) (by decide +kernel)
  refine Partition.combine ?_ (by decide +kernel)
  refine Partition.combine (Partition.combine ?_ ?_) (Partition.combine ?_ (by decide +kernel))
  all_goals apply Partition.combine <;> decide +kernel

end HairyCairoChecker.Improve.OpenZeppelin.Coverage
