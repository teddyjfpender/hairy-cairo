import MeteredPaymentLifecycle
import MeteredPaymentConstructor
import MeteredPaymentBalances

/-! Application-level conditions for the complete Payment interface. A client
supplies natural numbers. The wrapper fixes the ABI, selector, argument order
and deployment policy. A private trace cannot choose any of these fields. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment
open MeteredHistory MeteredPayment.Progress MeteredPayment.History

namespace MeteredPayment.API
set_option maxRecDepth 4096

abbrev Dispatch := MeteredHistory.Table

/-- Input-independent structural requirements. No receipt or hint is supplied. -/
structure Rules (cls : Class) (table : Dispatch) : Prop where
  funded : target table cls
  transfer : recognized cls
  other : Entries.covered cls

inductive Method where
  | deploy (spender payer grant : Nat)
  | transferFrom (amount : Nat)
  | balances

structure Message where
  caller : Nat
  budget : Nat
  limit : Nat
  method : Method

def Method.entry : Method → Entry
  | .deploy .. => constructorEntry
  | .transferFrom _ => transfer
  | .balances => getterEntry

def Method.args : Method → Array Felt
  | .deploy u y z => #[Felt.ofNat u,Felt.ofNat y,Felt.ofNat z]
  | .transferFrom a => #[Felt.ofNat a]
  | .balances => #[]

/-- Check before embedding in the field. Otherwise a natural congruent to a
small felt could be used as the claimed debit or initial endowment. -/
def Method.typed : Method → Bool
  | .deploy u y z => u < 2^251 && y < B && z < B
  | .transferFrom a => a < B
  | .balances => true

def Method.live : Method → Bool
  | .deploy .. => false
  | _ => true

def Message.input (m : Message) : Input :=
  ⟨m.caller,m.method.entry.kind,m.method.entry.selector,m.method.args,m.budget,m.limit,false⟩

/-- A response carries no claimant-controlled version of the request. -/
structure Reply where
  result : Receipt
  witness : Witness

def Message.action (m : Message) (a : Reply) : Action :=
  ⟨m.input,m.method.entry,a.result,a.witness⟩

def Message.accept (m : Message) (cls : Class) (table : Dispatch)
    (owner : Nat) (s : World) (a : Reply) :=
  m.method.typed && one cls table owner s (m.action a)

def Message.bill (m : Message) (n : Nat) : Bill := ⟨m.caller,n,m.budget,m.limit⟩

/-- Independent application policy, evaluated against the actual pre-state. -/
def Message.Allowed (m : Message) (s : World) : Prop :=
  match m.method with
  | .transferFrom n => Permitted (host s) m.caller n
  | _ => True

def Message.next (m : Message) (s : World) : World :=
  match m.method with
  | .deploy u y z =>
    ⟨(layout.grant,z)::(layout.payer,y)::(layout.spender,u)::s.cells,s.events⟩
  | .transferFrom n => advance s (m.bill n)
  | .balances => s

def Message.words (m : Message) (s : World) : List Nat :=
  match m.method with
  | .balances => [s.get layout.payer,s.get layout.recipient,s.get layout.grant]
  | _ => []

structure Safe (m : Message) (s : World) (a : Reply) : Prop where
  rollback : a.result.outcome.panic = true → a.result.after = s
  success : a.result.outcome.panic = false → m.Allowed s ∧
    a.result.after = m.next s ∧ a.result.outcome.words = m.words s

variable {cls : Class} {table : Dispatch} {owner : Nat} {s : World} {m : Message} {a b : Reply}

private theorem embedding {n : Nat} (small : n < feltModulus) : (Felt.ofNat n).val = n :=
  Nat.mod_eq_of_lt small

-- The constructor and transfer unification together exceed 200000 (v4.23.0-rc2).
set_option maxHeartbeats 600000 in
/-- Safety requires neither a healthy initial state nor a sufficient budget.
The response may be from any producer. The panic tag is read from the VM. -/
theorem Rules.safe (rules : Rules cls table) (h : m.accept cls table owner s a) : Safe m s a := by
  obtain ⟨typed,step⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,⟨mem,cert⟩,_⟩ := MeteredHistory.sound step
  refine ⟨fun failed => (cert.onPanic failed).1,?_⟩
  intro success
  have checked := (Bool.and_eq_true_iff.mp step).2
  rcases m with ⟨c,g,l,op⟩
  cases op with
  | balances =>
    have actual := Entries.balances_all rules.other checked
    exact ⟨trivial,actual.1,(actual.2 success).2.2.2.1⟩
  | deploy u y z =>
    simp only [Method.typed,Bool.and_eq_true,decide_eq_true_eq] at typed
    obtain ⟨⟨small,balance⟩,grant⟩ := typed
    have fact := Entries.constructor_all (u := Felt.ofNat u) (y := Felt.ofNat y)
      (z := Felt.ofNat z) rules.other rfl checked
    rcases fact with ⟨bad,_⟩ | ⟨_,_,_,_,none,after,_⟩
    · exact Bool.noConfusion (bad.symm.trans success)
    · rw [embedding (small.trans (by decide)),embedding (balance.trans (by decide)),
          embedding (grant.trans (by decide))] at after
      exact ⟨trivial,after,none⟩
  | transferFrom n =>
    have small : n < B := of_decide_eq_true typed
    obtain ⟨_,empty,decisionOk,_⟩ := MeteredPayment.success (a := Felt.ofNat n)
      rules.transfer rfl cert success
    change decision (host s) c (Felt.ofNat n).val = some (host a.result.after) at decisionOk
    rw [embedding (small.trans (by decide))] at decisionOk
    refine ⟨(decision_iff.mp decisionOk).1,?_,empty⟩
    simp only [Message.next,Message.bill,advance,decisionOk]
    rfl

/-- A rejected business request cannot acquire an alternative successful witness. -/
theorem Safe.denied (law : Safe m s a) (bad : ¬m.Allowed s) :
    a.result.outcome.panic = true ∧ a.result.after = s := by
  cases tag : a.result.outcome.panic with
  | false => exact (bad (law.success tag).1).elim
  | true => exact ⟨rfl,law.rollback tag⟩

/-- Uniqueness of the public state given the tag. The exact successful return
also agrees. This does not assert gas, private memory or panic-data uniqueness. -/
theorem Safe.agree (h : Safe m s a) (k : Safe m s b)
    (tag : a.result.outcome.panic = b.result.outcome.panic) :
    a.result.after = b.result.after ∧
    (a.result.outcome.panic = false → a.result.outcome.words = b.result.outcome.words) := by
  constructor
  · cases actual : a.result.outcome.panic with
    | false => exact (h.success actual).2.1.trans (k.success (tag.symm.trans actual)).2.1.symm
    | true => exact (h.rollback actual).trans (k.rollback (tag.symm.trans actual)).symm
  · exact fun ok => (h.success ok).2.2.trans (k.success (tag.symm.trans ok)).2.2.symm

#print axioms Rules.safe
#print axioms Safe.denied
#print axioms Safe.agree
end MeteredPayment.API
