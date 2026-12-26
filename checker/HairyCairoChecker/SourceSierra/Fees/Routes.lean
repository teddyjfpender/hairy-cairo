import HairyCairoChecker.SourceSierra.Fees.Credits

/-!
# Exact attempted operations of each payment

The first two steps distinguish the policies. Each successful prefix
reaches the common credit proof with the right pair of pending values.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open CairoFee128 (Request Word Policy Outcome expected)
open HairyCairoSpec
open Transfer (context cell debit credit)

/-- The original six parameters in argument order, including the implicit builtin. -/
def arguments (rc : Felt) (r : Request) : List Sierra.Value :=
  [[rc],[cell r.payer],[cell r.recipient],[cell r.collector],[cell r.amount],[cell r.fee]]

/-- The Sierra variable bindings of the checked entry. -/
def initial (rc : Felt) (r : Request) : Refine.Env Sierra.Value :=
  Refine.Env.ofList [0,1,2,3,4,5] (arguments rc r)

private theorem before {P : Nat → Option Refine.PStmt} {i : Nat} {V : Refine.Env Sierra.Value}
    {rc : Felt} {o : Outcome} {sem : Sierra.LibfuncSem} {ins outs : List Sierra.Value} {b t : Nat}
    {args xs : List Nat} {brs : List (Nat × List Nat)} (op : Step sem ins b outs)
    (pc : P i = some (.invoke (fun _ => sem) args brs)) (inputs : V.get args = some ins)
    (branch : brs[b]? = some (t,xs)) (arity : outs.length = xs.length)
    (next : CheckedRoute P t ((V.drop args).setAll xs outs) rc o) : CheckedRoute P i V rc o := by
  unfold CheckedRoute at next ⊢
  split at next <;> first | exact False.elim next | exact Route.step op pc inputs branch arity next

variable (P : Nat → Option Refine.PStmt) (rc : Felt) (r : Request)

private theorem splitFunds (low : r.payer.val < r.amount.val) :
    Route (code .split P) (context debit) 0 (initial rc r) (rc+1) [1,0,100,101] := by
  refine .step (Step.dup _) rfl rfl rfl rfl ?_
  refine .step (Step.underflow rc low) rfl rfl rfl rfl ?_
  refine .step Step.align rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  exact .step (Step.store _) rfl rfl rfl rfl (splitLow P _)

private theorem splitDiscard (left residual : Felt) :
    Route (code .split P) (context debit) 33
      [(15,[residual]),(14,[rc]),(5,[cell r.fee]),(8,[left]),
        (3,[cell r.collector]),(2,[cell r.recipient])] rc [1,0,100,101] := by
  refine .step Step.align rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  exact .step Step.align rfl rfl rfl rfl (splitLow P _)

private theorem splitFee (funds : r.amount.val ≤ r.payer.val) (excess : r.amount.val < r.fee.val) :
    Route (code .split P) (context debit) 0 (initial rc r) (rc+1+1) [1,0,100,101] := by
  refine .step (Step.dup _) rfl rfl rfl rfl ?_
  refine .step (Step.sub rc funds) rfl rfl rfl rfl ?_
  refine .step Step.align rfl rfl rfl rfl ?_
  refine .step (Step.dup _) rfl rfl rfl rfl ?_
  refine .step (Step.underflow (rc+1) excess) rfl rfl rfl rfl ?_
  exact splitDiscard P (rc+1+1) r _ _

private theorem splitRun :
    CheckedRoute (code .split P) 0 (initial rc r) rc (expected .split r) := by
  simp only [expected]
  split
  · next low => exact splitFunds P rc r low
  · next enough =>
    have funds := Nat.le_of_not_lt enough
    split
    · next excess => exact splitFee P rc r funds excess
    · next ok =>
      let left : Word := ⟨r.payer.val-r.amount.val,by omega⟩
      let net : Word := ⟨r.amount.val-r.fee.val,by omega⟩
      refine before (Step.dup _) rfl rfl rfl rfl ?_
      refine before (Step.sub rc funds) rfl rfl rfl rfl ?_
      refine before Step.align rfl rfl rfl rfl ?_
      refine before (Step.dup _) rfl rfl rfl rfl ?_
      refine before (Step.sub (rc+1) (Nat.le_of_not_lt ok)) rfl rfl rfl rfl ?_
      exact credited P .split rc r left net

private theorem grossFull (full : 2^128 ≤ r.amount.val + r.fee.val) :
    Route (code .surcharge P) (context credit) 0 (initial rc r) (rc+1) [1,0,100,101] := by
  refine .step (Step.dup _) rfl rfl rfl rfl ?_
  refine .step (Step.dup _) rfl rfl rfl rfl ?_
  refine .step (Step.overflow rc full) rfl rfl rfl rfl ?_
  refine .step Step.align rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  exact .step (Step.store _) rfl rfl rfl rfl (surchargeFull P _)

private theorem grossFunds (room : r.amount.val + r.fee.val < 2^128)
    (low : r.payer.val < r.amount.val + r.fee.val) :
    Route (code .surcharge P) (context debit) 0 (initial rc r) (rc+1+1) [1,0,100,101] := by
  let gross : Word := ⟨r.amount.val+r.fee.val,room⟩
  refine .step (Step.dup _) rfl rfl rfl rfl ?_
  refine .step (Step.dup _) rfl rfl rfl rfl ?_
  refine .step (Step.add rc room) rfl rfl rfl rfl ?_
  refine .step Step.align rfl rfl rfl rfl ?_
  refine .step (Step.underflow (y := gross) (rc+1) low) rfl rfl rfl rfl ?_
  refine .step Step.align rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  refine .step (Step.drop _) rfl rfl rfl rfl ?_
  exact .step (Step.drop _) rfl rfl rfl rfl (surchargeLow P _)

private theorem surchargeRun :
    CheckedRoute (code .surcharge P) 0 (initial rc r) rc (expected .surcharge r) := by
  simp only [expected]
  split
  · next full => exact grossFull P rc r full
  · next fits =>
    have room := Nat.lt_of_not_ge fits
    split
    · next low => exact grossFunds P rc r room low
    · next enough =>
      let gross : Word := ⟨r.amount.val+r.fee.val,room⟩
      let left : Word := ⟨r.payer.val-gross.val,by omega⟩
      refine before (Step.dup _) rfl rfl rfl rfl ?_
      refine before (Step.dup _) rfl rfl rfl rfl ?_
      refine before (Step.add rc room) rfl rfl rfl rfl ?_
      refine before Step.align rfl rfl rfl rfl ?_
      refine before (Step.sub (y := gross) (rc+1) (Nat.le_of_not_lt enough)) rfl rfl rfl rfl ?_
      exact credited P .surcharge rc r left r.amount

/-- On the recognized program itself, without a precondition on actual heap contents. -/
theorem routes {k : Policy} {p : V1.Sierra} (ok : recognizes k p = true) :
    CheckedRoute (recorded True p {}) 0 (initial rc r) rc (expected k r) := by
  rw [← code_eq ok]
  cases k
  · exact splitRun _ rc r
  · exact surchargeRun _ rc r

end HairyCairoChecker.V1.SourceSierra.Fees
