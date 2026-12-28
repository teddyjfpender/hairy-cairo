import HairyCairoSpec.Host.CallJournal

/-! # A postcondition of one spending call

A postcondition on a concrete frame. It reads the prestate independently
of the contract's own tests. It need not know where any branch occurred.
-/

namespace HairyCairoSpec.Host.Spending

open CallJournal

/-- Public storage keys and the event selector. -/
structure Layout where
  /-- Payer balance. -/
  payer : Nat
  /-- Recipient balance. -/
  recipient : Nat
  /-- Allowance remaining. -/
  grant : Nat
  /-- Authorized caller. -/
  spender : Nat
  /-- Transfer notification. -/
  topic : Nat

/-- A legal spend cannot move more than the prestate allowance or balance. -/
def authorized (l : Layout) (w : World) (caller amount : Nat) : Bool :=
  decide (caller = get w l.spender ∧ amount ≤ get w l.grant ∧ amount ≤ get w l.payer ∧
          get w l.recipient + amount < 2^128)

/-- Expected writes in reverse chronological order. Earlier storage is preserved. -/
def paid (l : Layout) (w : World) (amount : Nat) : World :=
  ⟨(l.grant,get w l.grant - amount) :: (l.recipient,get w l.recipient + amount) ::
     (l.payer,get w l.payer - amount) :: w.cells, w.events ++ [([l.topic],[amount])]⟩

/-- Monitor a transfer. Accept a failure only with full rollback. A success must
also have the specified balances and grant as observable under storage lookup. -/
def check (l : Layout) (s t : World) (caller amount : Nat) (o : CallABI.Outcome) : Bool :=
  if o.panic then decide (t = s)
  else authorized l s caller amount && decide (o.words = [] ∧ t = paid l s amount ∧
    get t l.payer = get s l.payer - amount ∧ get t l.recipient = get s l.recipient + amount ∧
    get t l.grant = get s l.grant - amount ∧ get t l.spender = get s l.spender)

variable {l : Layout} {s t : World} {who n : Nat} {o : CallABI.Outcome}

/-- Even a successful transfer that conserves balances must fail the monitor
if the caller is wrong or the allowance is insufficient. -/
theorem denied (ok : check l s t who n o = true)
    (bad : who ≠ get s l.spender ∨ get s l.grant < n) : o.panic = true ∧ t = s := by
  cases h : o.panic with
  | true => exact ⟨rfl, by simpa [check,h] using ok⟩
  | false =>
    simp only [check,h,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,authorized,decide_eq_true_eq] at ok
    exact False.elim (bad.elim (fun ne => ne ok.1.1) (fun lt => Nat.not_lt_of_ge ok.1.2.1 lt))

/-- Supply, the exact delegated debit and the publication. -/
theorem settled (ok : check l s t who n o = true) (success : o.panic = false) :
    who = get s l.spender ∧ n ≤ get s l.grant ∧ get t l.grant + n = get s l.grant ∧
    get t l.payer + get t l.recipient = get s l.payer + get s l.recipient ∧
    t.events = s.events ++ [([l.topic],[n])] ∧ o.words = [] := by
  simp only [check,success,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,authorized,decide_eq_true_eq] at ok
  obtain ⟨⟨caller,grant,balance,_⟩,empty,world,debit,credit,charge,_⟩ := ok
  refine ⟨caller,grant,?_,?_,by rw [world]; rfl,empty⟩
  · rw [charge,Nat.sub_add_cancel grant]
  · rw [debit,credit]
    omega

/-- No other key can change on either branch. -/
theorem frame (ok : check l s t who n o = true) (k : Nat)
    (p : k ≠ l.payer) (r : k ≠ l.recipient) (g : k ≠ l.grant) : get t k = get s k := by
  cases h : o.panic with
  | true =>
    have same : t = s := by simpa [check,h] using ok
    rw [same]
  | false =>
    simp only [check,h,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.2.2.1]
    have hp : (k == l.payer) = false := by simpa using p
    have hr : (k == l.recipient) = false := by simpa using r
    have hg : (k == l.grant) = false := by simpa using g
    simp [paid,CallJournal.get,List.lookup,hp,hr,hg]

end HairyCairoSpec.Host.Spending
