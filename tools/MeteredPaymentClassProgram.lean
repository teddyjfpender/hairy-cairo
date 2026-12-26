import MeteredPaymentClassHistory

/-! Funded programs can observe balances anywhere in a payment sequence.
A denial is a completed response, and the next row sees the old state.
The debit sequence is computed by the independent host decision function. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment
open MeteredHistory MeteredPayment.Progress MeteredPayment.History

namespace MeteredPayment.API

def schedule (cls : Class) (owner : Nat) : World → List Message → List Row
  | _, [] => []
  | s, m::ms => (m,m.propose cls owner s) :: schedule cls owner (m.next s) ms

def bills (ms : List Message) : List Bill :=
  ms.filterMap fun m => match m.method with
    | .transferFrom n => some (m.bill n)
    | _ => none

def ready (ms : List Message) := ms.all (fun m => m.method.live && m.funded)

variable {cls : Class} {table : Dispatch} {owner : Nat} {s t : World}
  {m : Message} {a : Reply} {rows : List Row} {ms : List Message}

private theorem prepend (external : m.method.live)
    (step : m.accept cls table owner s a)
    (rest : replayLive cls table owner a.result.after rows = some t) :
    replayLive cls table owner s ((m,a)::rows) = some t := by
  unfold replayLive at *
  split at rest <;> try contradiction
  rename_i valid
  obtain ⟨typed,checked⟩ := Bool.and_eq_true_iff.mp step
  have shape : ((m,a)::rows).all (fun r => r.1.method.live && r.1.method.typed) := by
    rw [List.all_cons]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨external,typed⟩,valid⟩
  rw [if_pos shape,List.map_cons,run,if_pos (show one cls table owner s (emitted (m,a)) from checked)]
  exact rest

private theorem count {tail : List Action} {n : Nat}
    (kind : m.method = .transferFrom n) (funded : m.funded) (ok : Expected m s a) :
    credited (emitted (m,a)::tail) =
      if Permitted (host s) m.caller n then (m.caller,n)::credited tail else credited tail := by
  have enough : n < feltModulus := by
    simp only [Message.funded,kind,Method.typed,Bool.and_eq_true,decide_eq_true_eq] at funded
    exact funded.1.1.1.1.trans (by decide)
  have tag := ok.policy
  simp only [Message.Allowed,kind] at tag
  cases panic : a.result.outcome.panic with
  | false =>
    simp [tag.mp panic,credited,emitted,Message.action,Message.input,Method.args,
      kind,panic,Felt.ofNat,Nat.mod_eq_of_lt enough]
  | true =>
    have bad := mt tag.mpr (by rw [panic]; decide)
    simp [bad,credited,emitted,Message.action,panic]

/-- Generated program is bound to exactly the requested messages. -/
theorem requested (ms : List Message) :
    (schedule cls owner s ms).map Prod.fst = ms := by
  induction ms generalizing s with
  | nil => rfl
  | cons m tail ih => simp only [schedule,List.map_cons,ih]

/-- Replay of a program constructed solely from its inputs. The precise
result at each read or denial is indexed by that row's actual pre-state. -/
theorem Rules.schedule_ok (rules : Rules cls table) (addr : owner < 2^251)
    (valid : Healthy s) (ok : ready ms) :
    let rows := schedule cls owner s ms
    replayLive cls table owner s rows = some (closing s (bills ms)) ∧
    Each Expected s rows ∧ credited (payments rows) = charges s (bills ms) := by
  induction ms generalizing s with
  | nil => exact ⟨rfl,trivial,rfl⟩
  | cons m ms ih =>
    obtain ⟨⟨live,funded⟩,later⟩ :=
      (show (m.method.live = true ∧ m.funded = true) ∧ ready ms by
        simpa only [ready,List.all_cons,Bool.and_eq_true] using ok)
    obtain ⟨step,answer⟩ := rules.progress addr valid funded
    have kept : Healthy (m.next s) := by
      unfold Message.next
      split <;> first | exact valid | exact preserved valid _ | simp_all [Method.live]
    obtain ⟨ran,rest,credits⟩ := ih kept later
    let a := m.propose cls owner s
    let tail := schedule cls owner (m.next s) ms
    have closes : closing s (bills (m::ms)) = closing (m.next s) (bills ms) := by
      cases kind : m.method with
      | deploy => simp [kind,Method.live] at live
      | balances | transferFrom => simp [bills,kind,Message.next,closing]
    rw [schedule,closes]
    refine ⟨prepend live step ?_,⟨answer,?_⟩,?_⟩
    · rw [answer.completed]
      exact ran
    · rw [answer.completed]
      exact rest
    · change credited (payments ((m,a)::tail)) = charges s (bills (m::ms))
      cases kind : m.method with
      | deploy => simp [kind,Method.live] at live
      | balances =>
        have stationary : m.next s = s := by simp only [Message.next,kind]
        change credited (payments tail) = charges (m.next s) (bills ms) at credits
        rw [stationary] at credits
        simpa [payments,bills,kind] using credits
      | transferFrom n =>
        have paid : m.next s = advance s (m.bill n) := by simp only [Message.next,kind]
        change credited (payments tail) = charges (m.next s) (bills ms) at credits
        rw [paid] at credits
        have action : payments ((m,a)::tail) = emitted (m,a)::payments tail := by
          simp [payments,kind]
        have nextBill : bills (m::ms) = m.bill n::bills ms := by simp [bills,kind]
        rw [action,nextBill,count kind funded answer,credits,charges]
        rfl

#print axioms requested
#print axioms Rules.schedule_ok
end MeteredPayment.API
