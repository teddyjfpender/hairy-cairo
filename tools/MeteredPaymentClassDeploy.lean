import MeteredPaymentClassProgram

/-! One successful deployment, followed by any number of metered payments
and observations. The constructor is only called on a blank contract. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host.Payment
open MeteredHistory MeteredPayment.Progress MeteredPayment.History

namespace MeteredPayment.API

structure Deployment where
  deployer : Nat
  spender : Nat
  payer : Nat
  grant : Nat
  budget : Nat
  limit : Nat

def Deployment.message (d : Deployment) : Message :=
  ⟨d.deployer,d.budget,d.limit,.deploy d.spender d.payer d.grant⟩

def Deployment.initial (d : Deployment) : World := d.message.next blank

/-- A constructor panic is a valid single-call outcome but does not create
a contract. Only an accepted successful installation unlocks the live API. -/
def Deployment.check (d : Deployment) (cls : Class) (table : Dispatch) (owner : Nat)
    (a : Reply) (rows : List Row) : Option World :=
  if d.message.accept cls table owner blank a && !a.result.outcome.panic then
    replayLive cls table owner a.result.after rows
  else none

variable {cls : Class} {table : Dispatch} {owner : Nat} {t : World}
  {d : Deployment} {a : Reply} {rows : List Row} {ms : List Message}

private theorem initialized (typedArgs : d.message.method.typed) :
    Healthy d.initial ∧ d.initial.get layout.payer = d.payer ∧
    d.initial.get layout.recipient = 0 ∧ d.initial.get layout.grant = d.grant ∧
    d.initial.get layout.spender = d.spender := by
  simp only [Deployment.message,Method.typed,Bool.and_eq_true,decide_eq_true_eq] at typedArgs
  obtain ⟨⟨who,payer⟩,grant⟩ := typedArgs
  have vals : d.initial.get layout.payer = d.payer ∧
      d.initial.get layout.recipient = 0 ∧ d.initial.get layout.grant = d.grant ∧
      d.initial.get layout.spender = d.spender := by
    have pg : (layout.payer == layout.grant) = false := by decide
    have rp : (layout.recipient == layout.payer) = false := by decide
    have rg : (layout.recipient == layout.grant) = false := by decide
    have rs : (layout.recipient == layout.spender) = false := by decide
    have sg : (layout.spender == layout.grant) = false := by decide
    have sp : (layout.spender == layout.payer) = false := by decide
    simp [Deployment.initial,Deployment.message,Message.next,blank,World.get,List.lookup,
      pg,rp,rg,rs,sg,sp]
  refine ⟨⟨?_,?_⟩,vals⟩
  · obtain ⟨p,r,g,w⟩ := vals
    simp only [typed,p,r,g,w,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨who,payer⟩,by decide⟩,grant⟩
  · simp only [Deployment.initial,Deployment.message,Message.next,blank,List.all_cons,
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by decide,grant.trans (by decide)⟩,⟨by decide,payer.trans (by decide)⟩,
      ⟨by decide,who.trans (by decide)⟩,rfl⟩

/-- A complete audit for an arbitrary successfully deployed history. This
includes any rollbacks after deployment. The public ledger records zero and
duplicate successes in order, excluding reads and failed attempts. -/
structure Installed (cls : Class) (table : Dispatch) (owner : Nat)
    (d : Deployment) (a : Reply) (rows : List Row) (t : World) : Prop where
  execution : run cls table owner blank (d.message.action a :: rows.map emitted) = some t
  created : a.result.outcome.panic = false ∧ a.result.outcome.words = [] ∧
    a.result.after = d.initial
  calls : Audited cls table owner d.initial rows t
  authorized : ∀ p ∈ credited (payments rows), p.1 = d.spender
  accounting :
    let xs := credited (payments rows)
    let n := total xs
    t.get layout.payer + n = d.payer ∧ t.get layout.recipient = n ∧
    t.get layout.grant + n = d.grant ∧ t.get layout.spender = d.spender ∧ t.events = log xs

theorem Rules.installed (rules : Rules cls table) (ok : d.check cls table owner a rows = some t) :
    Installed cls table owner d a rows t := by
  unfold Deployment.check at ok
  split at ok <;> try contradiction
  rename_i enter
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at enter
  obtain ⟨first,tag⟩ := enter
  obtain ⟨_,start,words⟩ := (rules.safe first).success tag
  change a.result.after = d.initial at start
  rw [start] at ok
  obtain ⟨typedArgs,checked⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨state,p,r,g,w⟩ := initialized (d := d) typedArgs
  have audited := rules.audit state ok
  have settled := audited.settlement
  refine ⟨?_,⟨tag,words,start⟩,audited,fun _ mem => (settled.authorized _ mem).trans w,?_⟩
  · rw [run,if_pos checked]
    change run cls table owner a.result.after (rows.map emitted) = some t
    rw [start]
    exact audited.executed
  · exact ⟨settled.payer.trans p,by simpa [r] using settled.recipient,settled.grant.trans g,
      settled.spender.trans w,settled.published⟩

private theorem started (rules : Rules cls table) (ok : d.check cls table owner a rows = some t) :
    replayLive cls table owner d.initial rows = some t := by
  have state := (rules.installed ok).created.2.2
  unfold Deployment.check at ok
  split at ok <;> try contradiction
  rwa [state] at ok

/-- Two accepted deployments with the same messages and tags have exactly
the same final cells and events, even with unrelated private witnesses. -/
theorem Rules.final_unique (rules : Rules cls table) {b : Reply} {other : List Row} {u : World}
    (left : d.check cls table owner a rows = some t)
    (right : d.check cls table owner b other = some u)
    (tags : rows.map observed = other.map observed) : t = u :=
  rules.same_state (started rules left) (started rules right) tags

/-- Nothing is postulated about a trace, memory, opening result or any
intermediate world. The public program may even consist of just a constructor. -/
theorem Rules.deploy (rules : Rules cls table) (addr : owner < 2^251)
    (paid : d.message.funded) (calls : ready ms) :
    let a := d.message.propose cls owner blank
    let rows := schedule cls owner d.initial ms
    let t := closing d.initial (bills ms)
    d.check cls table owner a rows = some t ∧ Installed cls table owner d a rows t ∧
    rows.map Prod.fst = ms ∧ Each Expected blank ((d.message,a)::rows) ∧
    credited (payments rows) = charges d.initial (bills ms) := by
  have vacant : Healthy blank := by
    constructor
    · decide
    · rfl
  obtain ⟨enter,first⟩ := rules.progress addr vacant paid
  have typed := (Bool.and_eq_true_iff.mp enter).1
  have healthy := (initialized (d := d) typed).1
  obtain ⟨executed,exactCalls,ledger⟩ := rules.schedule_ok addr healthy calls
  have live := first.policy.mpr trivial
  have complete : d.check cls table owner (d.message.propose cls owner blank)
      (schedule cls owner d.initial ms) = some (closing d.initial (bills ms)) := by
    unfold Deployment.check
    rw [if_pos (Bool.and_eq_true_iff.mpr ⟨enter,by rw [live]; rfl⟩),first.completed]
    exact executed
  refine ⟨complete,rules.installed complete,requested ms,⟨first,?_⟩,ledger⟩
  rw [first.completed]
  exact exactCalls

#print axioms Rules.installed
#print axioms Rules.final_unique
#print axioms Rules.deploy
end MeteredPayment.API
