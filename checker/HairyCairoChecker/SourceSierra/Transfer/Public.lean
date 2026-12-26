import Init

/-!
# A public result for the unmetered u128 transfer

This file uses Lean's initial environment. It is shared verbatim by the
source and VM consumers. A relation supplies its own notion of execution.
The accepted observations preserve every output cell and its order.
-/

namespace CairoTransfer128

/-- A balance or amount in the caller's unsigned domain. -/
abbrev Word := Fin (2^128)

/-- The source argument order. -/
structure Request where
  /-- The balance to debit. -/
  payer : Word
  /-- The balance to credit. -/
  payee : Word
  /-- The quantity to transfer. -/
  amount : Word

/-- Preserve the status and complete list of natural words. Even an
ill-shaped list is expressible here, so the statement must rule it out. -/
inductive Observation where
  /-- Normal return data in order. -/
  | returned (data : List Nat)
  /-- The contents of the panic array. -/
  | panicked (data : List Nat)
  deriving DecidableEq, Repr

/-- The big-endian word for `u128_sub Overflow`. -/
def debit : Nat := 39878429859763533771555484554338820190071

/-- The big-endian word for `u128_add Overflow`. -/
def credit : Nat := 39878429859757942499084499860145094553463

/-- Unsigned arithmetic with debit failure taking priority. -/
def expected (r : Request) : Observation :=
  if r.payer.val < r.amount.val then .panicked [debit]
  else if 2^128 ≤ r.payee.val + r.amount.val then .panicked [credit]
  else .returned [r.payer.val - r.amount.val, r.payee.val + r.amount.val]

/-- A complete public result for each input, including exact failure data. -/
def Meets (seen : Request → Observation → Prop) : Prop :=
  ∀ r o, seen r o ↔ o = expected r

variable {seen other : Request → Observation → Prop}

/-- The observation is inhabited and unique. -/
theorem Meets.unique (ok : Meets seen) (r : Request) :
    ∃ o, seen r o ∧ ∀ y, seen r y → y = o :=
  ⟨expected r, (ok r _).mpr rfl, fun y => (ok r y).mp⟩

/-- Two implementations satisfying this contract agree on every observation. -/
theorem Meets.agree (left : Meets seen) (right : Meets other) (r : Request) (o : Observation) :
    seen r o ↔ other r o :=
  (left r o).trans (right r o).symm

/-- A successful payment has exactly two u128 balances and preserves their sum. -/
theorem Meets.balances (ok : Meets seen) {r : Request} {xs : List Nat}
    (paid : seen r (.returned xs)) :
    ∃ a b, xs = [a,b] ∧ a < 2^128 ∧ b < 2^128 ∧ a + b = r.payer.val + r.payee.val := by
  have h := (ok r _).mp paid
  unfold expected at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      have bound := r.payer.isLt
      exact ⟨_,_,rfl,by omega,by omega,by omega⟩

/-- The two one-word panic cases are disjoint, including the equality
case where credit first reaches the u128 limit. -/
theorem Meets.panic (ok : Meets seen) (r : Request) (xs : List Nat) :
    seen r (.panicked xs) ↔
      (r.payer.val < r.amount.val ∧ xs = [debit]) ∨
      (r.amount.val ≤ r.payer.val ∧ 2^128 ≤ r.payee.val + r.amount.val ∧ xs = [credit]) := by
  rw [ok]
  by_cases low : r.payer.val < r.amount.val
  · simp [expected,low,Nat.not_le_of_lt low]
  · by_cases full : 2^128 ≤ r.payee.val + r.amount.val <;>
      simp [expected,low,Nat.le_of_not_lt low,full]

/-- In particular, a second failure never masks insufficient funds. -/
theorem Meets.debitFirst (ok : Meets seen) {r : Request} (low : r.payer.val < r.amount.val) :
    seen r (.panicked [debit]) ∧ ¬seen r (.panicked [credit]) := by
  rw [ok,ok]
  simp [expected,low,debit,credit]

/-- A payment, the two distinct failures and their overlap. The negative
controls exclude a substituted panic word and an extra array element. -/
theorem Meets.examples (ok : Meets seen) :
    let m : Word := ⟨2^128 - 1, by decide⟩
    seen ⟨9,7,3⟩ (.returned [6,10]) ∧
    seen ⟨2,7,3⟩ (.panicked [debit]) ∧
    seen ⟨1,m,1⟩ (.panicked [credit]) ∧
    seen ⟨0,m,1⟩ (.panicked [debit]) ∧
    ¬seen ⟨0,m,1⟩ (.panicked [credit]) ∧
    ¬seen ⟨0,m,1⟩ (.panicked [debit,0]) := by
  intro m
  rw [ok,ok,ok,ok,ok,ok]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro h
    cases h
  · intro h
    cases h

end CairoTransfer128
