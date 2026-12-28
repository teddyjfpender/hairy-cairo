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

private theorem initial_eq (rc : Felt) (r : Request) : initial rc r = [(5,[cell r.fee]),(4,[cell r.amount]),
    (3,[cell r.collector]),(2,[cell r.recipient]),(1,[cell r.payer]),(0,[rc])] := rfl

variable (P : Nat → Option Refine.PStmt) (rc : Felt) (r : Request)

private theorem splitFunds (low : r.payer.val < r.amount.val) :
    Route (code .split P) (context debit) 0 (initial rc r) (rc+1) [1,0,100,101] := by
  rw [initial_eq]
  follow [.dup _, .underflow rc low, .align, .drop _, .drop _, .drop _, .drop _, .drop _, .store _]
  exact splitLow P _

private theorem splitDiscard (left residual : Felt) :
    Route (code .split P) (context debit) 33
      [(15,[residual]),(14,[rc]),(5,[cell r.fee]),(8,[left]),
        (3,[cell r.collector]),(2,[cell r.recipient])] rc [1,0,100,101] := by
  follow [.align, .drop _, .drop _, .drop _, .drop _, .drop _, .store _, .align]
  exact splitLow P _

private theorem splitFee (funds : r.amount.val ≤ r.payer.val) (excess : r.amount.val < r.fee.val) :
    Route (code .split P) (context debit) 0 (initial rc r) (rc+1+1) [1,0,100,101] := by
  rw [initial_eq]
  follow [.dup _, .sub rc funds, .align, .dup _, .underflow (rc+1) excess]
  exact splitDiscard P (rc+1+1) r _ _

private theorem splitRun :
    CheckedRoute (code .split P) 0 (initial rc r) rc (expected .split r) := by
  rw [initial_eq]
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
      follow [.dup _, .sub rc funds, .align, .dup _, .sub (rc+1) (Nat.le_of_not_lt ok)]
      exact credited P .split rc r left net

private theorem grossFull (full : 2^128 ≤ r.amount.val + r.fee.val) :
    Route (code .surcharge P) (context credit) 0 (initial rc r) (rc+1) [1,0,100,101] := by
  rw [initial_eq]
  follow [.dup _, .dup _, .overflow rc full, .align, .drop _, .drop _, .drop _, .drop _, .drop _, .drop _,
    .store _]
  exact surchargeFull P _

private theorem grossFunds (room : r.amount.val + r.fee.val < 2^128)
    (low : r.payer.val < r.amount.val + r.fee.val) :
    Route (code .surcharge P) (context debit) 0 (initial rc r) (rc+1+1) [1,0,100,101] := by
  rw [initial_eq]
  let gross : Word := ⟨r.amount.val+r.fee.val,room⟩
  follow [.dup _, .dup _, .add rc room, .align, .underflow (y := gross) (rc+1) low, .align, .drop _,
    .drop _, .drop _, .drop _, .drop _]
  exact surchargeLow P _

private theorem surchargeRun :
    CheckedRoute (code .surcharge P) 0 (initial rc r) rc (expected .surcharge r) := by
  rw [initial_eq]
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
      follow [.dup _, .dup _, .add rc room, .align, .sub (y := gross) (rc+1) (Nat.le_of_not_lt enough)]
      exact credited P .surcharge rc r left r.amount

/-- On the recognized program itself, without a precondition on actual heap contents. -/
theorem routes {k : Policy} {p : V1.Sierra} (ok : recognizes k p = true) :
    CheckedRoute (recorded True p {}) 0 (initial rc r) rc (expected k r) := by
  rw [← code_eq ok]
  cases k
  · exact splitRun _ rc r
  · exact surchargeRun _ rc r

end HairyCairoChecker.V1.SourceSierra.Fees
