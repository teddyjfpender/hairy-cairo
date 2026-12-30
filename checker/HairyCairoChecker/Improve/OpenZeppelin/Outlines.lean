import HairyCairoSpec.Calls.Erc20
import HairyCairoChecker.Improve.OpenZeppelin.Code
import HairyCairoChecker.Improve.OpenZeppelin.Partition
import HairyCairoChecker.Improve.Steps

/-! # OpenZeppelin ERC20 call outlines and single-account entry points

The two transfer-from checks build on this module in sequence. This keeps
the large kernel reductions separate and lets Lake cache each result.
-/

namespace HairyCairoChecker.Improve.OpenZeppelin.Coverage

open HairyCairoChecker.Improve.Paths
open HairyCairoSpec.Calls.Erc20

/-! ## Outlines -/

private def nonzero (n : Num) (word : Nat) (next : Outline) : Outline := .need (.ne n (.lit 0)) word next

/-- The storage address of an account balance. -/
def balanceNum (who : Num) : Num := .base (.hash (.lit balancesName) who)

/-- The storage address for an owner and spender. -/
def allowanceNum (owner spender : Num) : Num := .base (.hash (.hash (.lit allowancesName) owner) spender)

/-- `move` after `k` system calls. The amount has the halves `lo` and `hi`. -/
def moveOutline (k : Nat) (sender recipient lo hi : Num) (next : Outline) : Outline :=
  nonzero sender transferFromZero <|
  nonzero recipient transferToZero <|
  .readAmount k (balanceNum sender) <|
  .subtract (.told k 0 0) (.told (k + 1) 0 0) lo hi poor fun lo' hi' =>
  .writeAmount (balanceNum sender) lo' hi' <|
  .readAmount (k + 4) (balanceNum recipient) <|
  .add (.told (k + 4) 0 0) (.told (k + 5) 0 0) lo hi addOverflow fun lo' hi' =>
  .writeAmount (balanceNum recipient) lo' hi' <|
  .ask emitCall [[.lit transferName, sender, recipient], [lo, hi]] next

/-- Write a new allowance and emit the approval event. -/
def allowOutline (owner spender lo hi : Num) (next : Outline) : Outline :=
  nonzero owner approveFromZero <|
  nonzero spender approveToZero <|
  .writeAmount (allowanceNum owner spender) lo hi <|
  .ask emitCall [[.lit approvalName, owner, spender], [lo, hi]] next

/-- The successful return value. -/
def yesOutline : Outline := .returns [.lit 1]

/-- The call sequence and arithmetic of `transfer`. -/
def transferOutline : Outline :=
  .gas <| .param 1 (2 ^ 251) 0 <| .amountParam 2 1 <| .last 3 <| .ask infoCall [] <|
  moveOutline 1 (.told 0 0 2) (.word 0) (.word 1) (.word 2) yesOutline

/-- The call sequence and arithmetic of `approve`. -/
def approveOutline : Outline :=
  .gas <| .param 1 (2 ^ 251) 0 <| .amountParam 2 1 <| .last 3 <| .ask infoCall [] <|
  allowOutline (.told 0 0 2) (.word 0) (.word 1) (.word 2) yesOutline

/-- The call sequence and arithmetic of both transfer-from selectors. -/
def transferFromOutline : Outline :=
  .gas <| .param 1 (2 ^ 251) 0 <| .param 2 (2 ^ 251) 1 <| .amountParam 3 2 <| .last 4 <| .ask infoCall [] <|
  .readAmount 1 (allowanceNum (.word 0) (.told 0 0 2)) <|
  .isMax (.told 1 0 0) (.told 2 0 0) (moveOutline 3 (.word 0) (.word 1) (.word 2) (.word 3) yesOutline) <|
  .subtract (.told 1 0 0) (.told 2 0 0) (.word 2) (.word 3) notAllowed fun lo hi =>
  allowOutline (.word 0) (.told 0 0 2) lo hi <|
  moveOutline 6 (.word 0) (.word 1) (.word 2) (.word 3) yesOutline

/-! ## The kernel compares them with all paths -/

/-- Enough steps for the longest path of the three. -/
def steps : Nat := 6000

-- Keep the kernel reductions sequential even in a parallel build.
set_option Elab.async false

-- Split the symbolic tree at the allowance and amount arithmetic. These
-- statement numbers affect peak memory only. The proof always needs both
-- sides of each cut, including the cases that return before reaching it.
private def amountCut (i b : Nat) : Option Bool :=
  if i == 3155 || i == 3188 then some (b == 0) else none

/-- Separate the exits prior to spending the allowance, then branch by
allowance first and amount second. These are scheduling hints only. -/
def allowanceCut (i b : Nat) : Option Bool :=
  if i == 3150 || i == 3752 || i == 3765 || i == 3775 || i == 3788 || i == 3821 then some (b == 0)
  else if i == 991 then (if b == 0 then some false else none)
  -- Early failures of the calldata, approval or balance checks.
  else if b != 0 && (i ≤ 1009 || i == 4005 || i == 4013 || i == 4026 || i == 3142) then some false
  else if b == 0 && (i == 3948 || i == 3966 || i == 1052 || i == 2962) then some false
  else amountCut i b

/-- All paths of `approve` meet the outline. -/
theorem approve_covers : approveOutline.covers approveCode steps = true := by decide +kernel

/-- All paths of `transfer` meet the outline. -/
theorem transfer_covers : transferOutline.covers transferCode steps = true := by
  apply Partition.covers (select := amountCut)
  apply Partition.combine
  · apply Partition.combine <;> decide +kernel
  · decide +kernel

end HairyCairoChecker.Improve.OpenZeppelin.Coverage
