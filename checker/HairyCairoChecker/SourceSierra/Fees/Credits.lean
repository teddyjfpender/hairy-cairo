import HairyCairoChecker.SourceSierra.Fees.Handlers

/-!
# The last two range checks

Both lowerings credit the recipient before the collector. On failure they
share one error word, so the range-check stop distinguishes these paths.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open CairoFee128 (Request Word Policy Outcome)
open HairyCairoSpec
open Transfer (context cell)

/-- Increment a range-check pointer once per attempted operation. -/
def advance (rc : Felt) : Nat → Felt
  | 0 => rc
  | i+1 => advance rc i + 1

/-- One complete execution with the stated output. Every returning run
must advance the range-check pointer by the stated number of cells. -/
def CheckedRoute (P : Nat → Option Refine.PStmt) (i : Nat) (V : Refine.Env Sierra.Value)
    (base : Felt) : Outcome → Prop
  | .paid [x,y,z] =>
    Route P (context 0) i V (advance base 4) [0,Felt.ofNat' x,Felt.ofNat' y,Felt.ofNat' z]
  | .panic n [word] =>
    Route P (context (Felt.ofNat' word)) i V (advance base n) [1,0,100,101]
  | _ => False

/-- The result after the new payer balance and net amount are known. -/
def credits (r : Request) (balance net : Word) : Outcome :=
  if 2^128 ≤ r.recipient.val + net.val then .panic 3 [CairoFee128.credit]
  else if 2^128 ≤ r.collector.val + r.fee.val then .panic 4 [CairoFee128.credit]
  else .paid [balance.val,r.recipient.val+net.val,r.collector.val+r.fee.val]

/-- The two entries hold the pending payer balance and net amount in
different variables just before the first credit. -/
def pending (k : Policy) (base : Felt) (r : Request) (balance net : Word) : Refine.Env Sierra.Value :=
  let shared := [(3,[cell r.collector]),(2,[cell r.recipient])]
  let rc := (12,[base+1+1])
  let fee := (5,[cell r.fee])
  match k with
  | .split => (13,[cell net]) :: rc :: fee :: (8,[cell balance]) :: shared
  | .surcharge => (13,[cell balance]) :: rc :: fee :: (4,[cell net]) :: shared

/-- The net transfer can overflow even with a funded payer. -/
private theorem recipient (P : Nat → Option Refine.PStmt) (k : Policy)
    (rc : Felt) (r : Request) (balance net : Word) (full : 2^128 ≤ r.recipient.val + net.val) :
    Route (code k P) (context Transfer.credit) 5 (pending k rc r balance net) (rc+1+1+1)
      [1,0,100,101] := by
  cases k <;> refine .step Step.align rfl rfl rfl rfl ?_
  all_goals
    refine .step (Step.overflow (rc+1+1) full) rfl rfl rfl rfl ?_
    refine .step Step.align rfl rfl rfl rfl ?_
    refine .step (Step.drop _) rfl rfl rfl rfl ?_
    refine .step (Step.drop _) rfl rfl rfl rfl ?_
    refine .step (Step.drop _) rfl rfl rfl rfl ?_
    refine .step (Step.drop _) rfl rfl rfl rfl ?_
    refine .step (Step.store _) rfl rfl rfl rfl ?_
  · exact splitFull P _
  exact .step Step.align rfl rfl rfl rfl (surchargeFull P _)

/-- The collector's credit is the last operation. -/
private theorem collector (P : Nat → Option Refine.PStmt) (k : Policy)
    (rc : Felt) (r : Request) (balance net : Word) (room : r.recipient.val + net.val < 2^128)
    (full : 2^128 ≤ r.collector.val + r.fee.val) :
    Route (code k P) (context Transfer.credit) 5 (pending k rc r balance net) (rc+1+1+1+1)
      [1,0,100,101] := by
  cases k <;> refine .step Step.align rfl rfl rfl rfl ?_
  all_goals
    refine .step (Step.add (rc+1+1) room) rfl rfl rfl rfl ?_
    refine .step Step.align rfl rfl rfl rfl ?_
    refine .step (Step.overflow (rc+1+1+1) full) rfl rfl rfl rfl ?_
    refine .step Step.align rfl rfl rfl rfl ?_
    refine .step (Step.drop _) rfl rfl rfl rfl ?_
    refine .step (Step.drop _) rfl rfl rfl rfl ?_
    refine .step (Step.drop _) rfl rfl rfl rfl ?_
    refine .step (Step.store _) rfl rfl rfl rfl ?_
    refine .step Step.align rfl rfl rfl rfl ?_
  · exact splitFull P _
  exact surchargeFull P _

private theorem paid (P : Nat → Option Refine.PStmt) (k : Policy)
    (rc : Felt) (r : Request) (balance net : Word) (room : r.recipient.val + net.val < 2^128)
    (fits : r.collector.val + r.fee.val < 2^128) :
    Route (code k P) (context 0) 5 (pending k rc r balance net) (rc+1+1+1+1)
      [0,cell balance,Felt.ofNat' (r.recipient.val + net.val),
        Felt.ofNat' (r.collector.val + r.fee.val)] := by
  cases k <;> refine .step Step.align rfl rfl rfl rfl ?_
  all_goals
    refine .step (Step.add (rc+1+1) room) rfl rfl rfl rfl ?_
    refine .step Step.align rfl rfl rfl rfl ?_
    refine .step (Step.add (rc+1+1+1) fits) rfl rfl rfl rfl ?_
    refine .step Step.align rfl rfl rfl rfl ?_
    refine .step (Step.tuple _) rfl rfl rfl rfl ?_
    refine .step (Step.tuple _) rfl rfl rfl rfl ?_
    refine .step (Step.paid _) rfl rfl rfl rfl ?_
    refine .step (Step.store _) rfl rfl rfl rfl ?_
    refine .step (Step.store _) rfl rfl rfl rfl ?_
    exact .ret rfl rfl

/-- Discharge the common suffix for either policy and all pending amounts. -/
theorem credited (P : Nat → Option Refine.PStmt) (k : Policy)
    (rc : Felt) (r : Request) (balance net : Word) :
    CheckedRoute (code k P) 5 (pending k rc r balance net) rc (credits r balance net) := by
  unfold credits
  split
  · next full => exact recipient P k rc r balance net full
  · next ok =>
    split
    · next full => exact collector P k rc r balance net (Nat.lt_of_not_ge ok) full
    · next fits => exact paid P k rc r balance net (Nat.lt_of_not_ge ok) (Nat.lt_of_not_ge fits)

end HairyCairoChecker.V1.SourceSierra.Fees
