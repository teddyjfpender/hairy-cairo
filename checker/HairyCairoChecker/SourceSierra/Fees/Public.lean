import Init

/-!
# Which fee did the caller agree to?

The policies have identical signatures. Keep the first failing arithmetic
operation and all public words in the result. A consumer can use this file
independently in another Lean project.
-/

namespace CairoFee128

/-- A fee inside the amount, or a fee on top of it. -/
inductive Policy where
  /-- Deduct the fee from the amount. -/
  | split
  /-- Charge the payer the additional fee. -/
  | surcharge
  deriving DecidableEq, Repr

/-- The unsigned domain of each argument. -/
abbrev Word := Fin (2^128)

/-- The five positional arguments to a payment. -/
structure Request where
  /-- Balance charged for the payment. -/
  payer : Word
  /-- Balance credited for the sale. -/
  recipient : Word
  /-- Balance credited with the fee. -/
  collector : Word
  /-- Amount stated by the user. -/
  amount : Word
  /-- The fee, expressed in the same units. -/
  fee : Word

/-- Keep the entire return list or the one-based failing operation and
the entire panic array. Ill-shaped lists can be stated and excluded. -/
inductive Outcome where
  /-- The balances in argument order. -/
  | paid (balances : List Nat)
  /-- The check that failed and its complete data. -/
  | panic (index : Nat) (words : List Nat)
  deriving DecidableEq, Repr

/-- Every attempted arithmetic operation consumes one range check. -/
def Outcome.checks : Outcome → Nat
  | .paid _ => 4
  | .panic i _ => i

/-- The word for `u128_sub Overflow`. -/
def debit : Nat := 39878429859763533771555484554338820190071

/-- The word for `u128_add Overflow`. -/
def credit : Nat := 39878429859757942499084499860145094553463

/-- Split subtracts the fee from the amount. Surcharge adds the fee
before checking funds. The first failing check determines the error. -/
def expected (policy : Policy) (r : Request) : Outcome :=
  let x := r.payer.val
  let y := r.recipient.val
  let z := r.collector.val
  let a := r.amount.val
  let b := r.fee.val
  match policy with
  | .split =>
    if x < a then .panic 1 [debit]
    else if a < b then .panic 2 [debit]
    else if 2^128 ≤ y + (a-b) then .panic 3 [credit]
    else if 2^128 ≤ z + b then .panic 4 [credit]
    else .paid [x-a,y+(a-b),z+b]
  | .surcharge =>
    if 2^128 ≤ a + b then .panic 1 [credit]
    else if x < a + b then .panic 2 [debit]
    else if 2^128 ≤ y + a then .panic 3 [credit]
    else if 2^128 ≤ z + b then .panic 4 [credit]
    else .paid [x-(a+b),y+a,z+b]

/-- Complete and unique public observations of this policy. -/
def Meets (k : Policy) (seen : Request → Outcome → Prop) : Prop :=
  ∀ r o, seen r o ↔ o = expected k r

variable {seen : Request → Outcome → Prop} {k : Policy}

/-- Every request has exactly one observable result. -/
theorem Meets.unique (ok : Meets k seen) (r : Request) :
    ∃ o, seen r o ∧ ∀ other, seen r other → other = o :=
  ⟨expected k r, (ok r _).mpr rfl, fun y => (ok r y).mp⟩

/-- Exactly three balance outputs, each in range, preserve the total. -/
theorem Meets.balances (ok : Meets k seen) {r : Request} {xs : List Nat} (paid : seen r (.paid xs)) :
    ∃ x y z, xs = [x,y,z] ∧ x < 2^128 ∧ y < 2^128 ∧ z < 2^128 ∧
      x+y+z = r.payer.val + r.recipient.val + r.collector.val := by
  have eq := (ok r _).mp paid
  have bound := r.payer.isLt
  cases k <;> simp only [expected] at eq <;>
    (repeat' split at eq) <;> cases eq <;> exact ⟨_,_,_,rfl,by omega,by omega,by omega,by omega⟩

end CairoFee128
