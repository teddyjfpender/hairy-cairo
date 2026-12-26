import HairyCairoChecker.SourceSierra.Fees.Checks
import HairyCairoChecker.SourceSierra.Fees.Code

/-!
# The two panic helpers and the returned range-check stop

Build the one-cell array on a witness heap. The proof of the stop works
even if a different array is allocated during another returning run.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open HairyCairoSpec
open HairyCairoSpec.Refine (Returns)
open Transfer (debit credit context)
open CairoFee128 (Policy)

variable (P : Nat → Option Refine.PStmt)

private theorem array (k : Policy) (word : Felt) :
    Returns (code k P) (context word) 61 (Refine.Env.ofList [0] [[word]]) [[100,101]] := by
  cases k <;> refine .invoke (b := 0) rfl rfl rfl ⟨rfl,rfl,100,rfl⟩ rfl rfl ?_
  all_goals
    refine .invoke (b := 0) (outs := [[100,101]]) rfl rfl
      ⟨_,_,_,rfl⟩ ⟨⟨rfl,_,_,_,rfl,rfl⟩,fun _ a e v same => ?_⟩ rfl rfl ?_
    · cases same; rfl
    refine .invoke (b := 0) rfl rfl trivial ⟨rfl,rfl⟩ rfl rfl ?_
    refine .invoke (b := 0) rfl rfl trivial ⟨rfl,rfl⟩ rfl rfl ?_
    refine .invoke (b := 0) rfl rfl ⟨_,rfl⟩ ⟨rfl,_,rfl,rfl⟩ rfl rfl ?_
    exact .ret rfl rfl

private theorem first (k : Policy) :
    Returns (code k P) (context (if k = .split then credit else debit)) 53 [] [[100,101]] := by
  cases k <;> refine .invoke (b := 0) rfl rfl rfl ⟨rfl,rfl,rfl⟩ rfl rfl ?_
  all_goals
    refine .invoke (b := 0) rfl rfl ⟨_,rfl⟩ ⟨rfl,_,rfl,rfl⟩ rfl rfl ?_
    exact .call rfl rfl (array P _ _) rfl (.ret rfl rfl)

private theorem second (k : Policy) :
    Returns (code k P) (context (if k = .split then debit else credit)) 57 [] [[100,101]] := by
  cases k <;> refine .invoke (b := 0) rfl rfl rfl ⟨rfl,rfl,rfl⟩ rfl rfl ?_
  all_goals
    refine .invoke (b := 0) rfl rfl ⟨_,rfl⟩ ⟨rfl,_,rfl,rfl⟩ rfl rfl ?_
    exact .call rfl rfl (array P _ _) rfl (.ret rfl rfl)

/-- Either credit of a split payment failed. -/
theorem splitFull (rc : Felt) :
    Route (code .split P) (context credit) 28 [(27,[rc])] rc [1,0,100,101] := by
  refine .call (fun v => 1 :: 0 :: v) (first P .split) rfl (fun v => ?_)
  refine .step (Step.failed v) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  exact .ret rfl rfl

/-- Either debit of a split payment failed. -/
theorem splitLow (rc : Felt) :
    Route (code .split P) (context debit) 48 [(30,[rc])] rc [1,0,100,101] := by
  refine .call (fun v => 1 :: 0 :: v) (second P .split) rfl (fun v => ?_)
  refine .step (Step.failed v) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  exact .ret rfl rfl

/-- The payer cannot fund the amount with the surcharge. -/
theorem surchargeLow (rc : Felt) :
    Route (code .surcharge P) (context debit) 35 [(14,[rc])] rc [1,0,100,101] := by
  refine .call (fun v => 1 :: 0 :: v) (first P .surcharge) rfl (fun v => ?_)
  refine .step (Step.failed v) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  exact .ret rfl rfl

/-- The gross amount or either new balance overflows. -/
theorem surchargeFull (rc : Felt) :
    Route (code .surcharge P) (context credit) 48 [(27,[rc])] rc [1,0,100,101] := by
  refine .call (fun v => 1 :: 0 :: v) (second P .surcharge) rfl (fun v => ?_)
  refine .step (Step.failed v) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  refine .step (Step.store _) rfl rfl rfl rfl ?_
  exact .ret rfl rfl

end HairyCairoChecker.V1.SourceSierra.Fees
