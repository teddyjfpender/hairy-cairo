import HairyCairoChecker.SourceSierra.Fees.Observation

/-!
# Consumer controls for both fee policies

Each sample exhibits an actual recorded return. Negative controls rule out
the same word at a different operation, surplus words and a different fee
policy on the same image.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open CairoFee128 (Word Request Outcome debit credit)

variable {src : ByteArray} {p : V1.Sierra}

/-- Both subtractions can underflow and both credits can overflow.
Check the actual failure index as well as the error word. -/
theorem Exact.split_examples (ok : Exact .split src p) (base : Fin (2^63)) :
    let m : Word := ⟨2^128-1,by decide⟩
    let view := SierraView p base
    view ⟨65,23,0,30,4⟩ (.paid [35,49,4]) ∧
    view ⟨0,0,0,m,1⟩ (.panic 1 [debit]) ∧
    view ⟨5,0,0,1,2⟩ (.panic 2 [debit]) ∧
    view ⟨2,m,m,2,1⟩ (.panic 3 [credit]) ∧
    view ⟨1,0,m,1,1⟩ (.panic 4 [credit]) ∧
    ¬view ⟨5,0,0,1,2⟩ (.panic 1 [debit]) ∧
    ¬view ⟨2,m,m,2,1⟩ (.panic 4 [credit]) ∧
    ¬view ⟨0,0,0,m,1⟩ (.panic 1 [credit]) := by
  intro m view
  have hit : ∀ r o, view r o ↔ o = CairoFee128.expected .split r := ok.sierra_view base
  rw [hit,hit,hit,hit,hit,hit,hit,hit]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- The same sample payment has a different outcome under a surcharge.
Overflow in the gross amount takes priority over insufficient funds. -/
theorem Exact.surcharge_examples (ok : Exact .surcharge src p) (base : Fin (2^63)) :
    let m : Word := ⟨2^128-1,by decide⟩
    let view := SierraView p base
    view ⟨65,23,0,30,4⟩ (.paid [31,53,4]) ∧
    view ⟨0,0,0,m,1⟩ (.panic 1 [credit]) ∧
    view ⟨1,0,0,1,1⟩ (.panic 2 [debit]) ∧
    view ⟨2,m,m,1,1⟩ (.panic 3 [credit]) ∧
    view ⟨1,0,m,0,1⟩ (.panic 4 [credit]) ∧
    ¬view ⟨0,0,0,m,1⟩ (.panic 2 [debit]) ∧
    ¬view ⟨2,m,m,1,1⟩ (.panic 3 [credit,0]) ∧
    ¬view ⟨1,0,m,0,1⟩ (.panic 3 [credit]) := by
  intro m view
  have hit : ∀ r o, view r o ↔ o = CairoFee128.expected .surcharge r := ok.sierra_view base
  rw [hit,hit,hit,hit,hit,hit,hit,hit]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- No second set of source bytes can certify the other fee policy on
the same Sierra program. -/
theorem different_programs {other : ByteArray} (split : Exact .split src p) :
    ¬Exact .surcharge other p := by
  intro surcharge
  have paid : SierraView p 0 ⟨65,23,0,30,4⟩ (.paid [35,49,4]) := (split.split_examples 0).1
  have same := (surcharge.sierra_view 0 _ _).mp paid
  exact absurd same (by decide +kernel)

end HairyCairoChecker.V1.SourceSierra.Fees
