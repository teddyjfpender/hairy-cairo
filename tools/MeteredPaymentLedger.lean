import MeteredPaymentProgress
import MeteredHistory

/-! Economic invariants for any finite accepted history of transfer calls.
No witness from our constructor is required. Recover the paid amounts in
chronological order from the public request and actual observed panic tag.
Repeated equal charges are distinct and discarded events are excluded. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment
open MeteredHistory

namespace MeteredPayment.History
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Credit := Nat × Nat

def Transfers (xs : List Action) :=
  ∀ a ∈ xs, a.entry = transfer ∧ ∃ u, a.input.args = #[u]

def credited (xs : List Action) : List Credit :=
  xs.filterMap fun a =>
    if a.result.outcome.panic then none
    else some (a.input.caller,(a.input.args[0]?.getD 0).val)

def total (xs : List Credit) := (xs.map Prod.snd).sum

def log (xs : List Credit) : List (List Nat × List Nat) :=
  xs.map fun a => ([layout.topic],[a.2])

/-- Exact debit, credit, publication and caller invariants. A payment
history cannot authorize a later transfer by changing the spender slot. -/
structure Settled (s t : World) (xs : List Credit) : Prop where
  authorized : ∀ a ∈ xs, a.1 = s.get layout.spender
  spender : t.get layout.spender = s.get layout.spender
  grant : t.get layout.grant + total xs = s.get layout.grant
  payer : t.get layout.payer + total xs = s.get layout.payer
  recipient : t.get layout.recipient = s.get layout.recipient + total xs
  published : t.events = s.events ++ log xs
  frame : ∀ k, k ≠ layout.payer → k ≠ layout.recipient → k ≠ layout.grant → t.get k = s.get k

variable {s t u : World} {xs : List Credit} {who amount : Nat}
  {cls : Class} {table : MeteredHistory.Table} {owner : Nat}

/-- Direct audit result without a second sum over stale or reverted rows. -/
theorem Settled.bounds (h : Settled s t xs) :
    total xs ≤ s.get layout.grant ∧ total xs ≤ s.get layout.payer ∧
    t.get layout.payer + t.get layout.recipient = s.get layout.payer + s.get layout.recipient ∧
    t.events.length = s.events.length + xs.length := by
  obtain ⟨_,_,grant,payer,credit,published,_⟩ := h
  exact ⟨by omega,by omega,by omega,by simp [published,log]⟩

private theorem paid (ok : decision (host s) who amount = some (host u))
    (tail : Settled u t xs) : Settled s t ((who,amount)::xs) := by
  have spender : who = s.get layout.spender := (decision_iff.mp ok).1.2.1
  have state : u.get layout.payer + amount = s.get layout.payer ∧
      u.get layout.recipient = s.get layout.recipient + amount ∧
      u.get layout.grant + amount = s.get layout.grant ∧
      u.get layout.spender = s.get layout.spender ∧
      u.events = s.events ++ [([layout.topic],[amount])] := effects ok
  obtain ⟨a,b,c,d,e⟩ := state
  have stable : ∀ k, k ≠ layout.payer → k ≠ layout.recipient → k ≠ layout.grant →
      u.get k = s.get k :=
    Spending.frame (Payment.monitor ok)
  have sum : total ((who,amount)::xs) = amount + total xs := by simp [total]
  obtain ⟨calls,w,g,y,r,p,keep⟩ := tail
  refine ⟨?_,w.trans d,by rw [sum]; omega,by rw [sum]; omega,by rw [sum]; omega,?_,?_⟩
  · intro entry mem
    rcases List.mem_cons.mp mem with rfl | p
    · exact spender
    · exact (calls _ p).trans d
  · simp [log,p,e]
  · exact fun key h i j => (keep key h i j).trans (stable key h i j)

/-- For every accepted trace history of transfer calls the total amount
credited is exactly the total allowance consumed. Payer and recipient move
by that amount. Even an untyped prestate cannot bypass the caller rule. -/
theorem all_histories {as : List Action} (recognizedClass : recognized cls) (calls : Transfers as)
    (executed : run cls table owner s as = some t) : Settled s t (credited as) := by
  induction as generalizing s with
  | nil =>
    have eq : s = t := Option.some.inj executed
    subst t
    exact ⟨by simp [credited],rfl,rfl,rfl,rfl,by simp [credited,log],fun _ _ _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨entry,f,args⟩ := calls a List.mem_cons_self
    have restCalls : Transfers rest := fun b h => calls b (List.mem_cons_of_mem _ h)
    rw [run] at executed
    split at executed <;> try contradiction
    rename_i checked
    have later := ih restCalls executed
    obtain ⟨_,⟨m,cert⟩,_⟩ := MeteredHistory.sound checked
    rw [entry] at cert
    cases tag : a.result.outcome.panic with
    | true =>
      rw [(cert.onPanic tag).1] at later
      simpa [credited,tag] using later
    | false =>
      have actual : decision (host s) a.input.caller f.val = some (host a.result.after) :=
        (MeteredPayment.success (q := a.input.request cls owner s) (a := f) recognizedClass args cert tag).2.2.1
      have eq : credited (a::rest) = (a.input.caller,f.val)::credited rest := by
        simp [credited,tag,args]
      rw [eq]
      exact paid actual later

#print axioms Settled.bounds
#print axioms all_histories
end MeteredPayment.History
