import MeteredPaymentClassCall

/-! Exact funded progress for the three ABI methods. The grant and the
chosen panic path are functions of the public message and state. These
are existence results. An adversarial response uses Rules.safe instead. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment
open MeteredHistory MeteredPayment.Progress MeteredPayment.History

namespace MeteredPayment.API
set_option maxRecDepth 4096

def Method.bounds : Method → Nat × Nat
  | .deploy .. => (52620,73)
  | .transferFrom _ => (145500,176)
  | .balances => (53920,70)

def Message.funded (m : Message) :=
  m.method.typed && m.caller < 2^251 && m.method.bounds.1 ≤ m.budget &&
    m.budget < 2^64 && m.method.bounds.2 ≤ m.limit

def Message.call (m : Message) (owner : Nat) (s : World) : Progress.Call :=
  ⟨s,m.caller,owner,m.budget,m.limit⟩

def Message.route (m : Message) (s : World) : Path :=
  match m.method with
  | .deploy .. => .init
  | .transferFrom n => Path.select ((m.call 0 s).read n)
  | .balances => .balances

def Message.evidence (m : Message) (cls : Class) (owner : Nat) (s : World) : Evidence :=
  let c := m.call owner s
  match m.method with
  | .deploy u y z => createPayment cls c u y z
  | .transferFrom n => pay cls c n
  | .balances => Progress.balances cls c

def Message.propose (m : Message) (cls : Class) (owner : Nat) (s : World) : Reply :=
  let ev := m.evidence cls owner s
  ⟨ev.result,ev.witness⟩

/-- The four denial routes carry distinct panic words, step counts, gas
and range-check usage. Only this constructed route promises the complete tuple. -/
structure Expected (m : Message) (s : World) (a : Reply) : Prop where
  completed : a.result.after = m.next s
  policy : a.result.outcome.panic = false ↔ m.Allowed s
  payload : a.result.outcome.words =
    if a.result.outcome.panic then (m.route s).error else m.words s
  steps : a.result.steps = (m.route s).steps
  gas : a.result.remaining = m.budget - (m.route s).cost
  rangeCheck : a.result.used = [(m.route s).used]

variable {cls : Class} {table : Dispatch} {owner : Nat} {s : World} {m : Message} {a : Reply}

private theorem submitted (ok : accepted table (m.evidence cls owner s)) :
    one cls table owner s (m.action (m.propose cls owner s)) := by
  have frame : (m.action (m.propose cls owner s)).input.request cls owner s =
      (m.evidence cls owner s).request ∧
      (m.action (m.propose cls owner s)).entry = (m.evidence cls owner s).entry := by
    rcases m with ⟨c,g,l,op⟩
    cases op with
    | deploy | balances => exact ⟨rfl,rfl⟩
    | transferFrom n =>
      let x : Message := ⟨c,g,l,.transferFrom n⟩
      change x.input.request cls owner s = (x.evidence cls owner s).request ∧
        x.method.entry = (x.evidence cls owner s).entry
      have path := transfer_path ((x.call owner s).read n)
      simp only [Message.evidence,pay,build,x] at *
      generalize Path.select (((⟨c,g,l,.transferFrom n⟩ : Message).call owner s).read n) = p at *
      obtain ⟨ext,sent⟩ := path
      cases p <;> first | contradiction | exact ⟨rfl,rfl⟩
  unfold one
  rw [frame.1,frame.2]
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1,
    (Bool.and_eq_true_iff.mp ok).1⟩

private theorem price :
    let a := m.propose cls owner s
    a.result.steps = (m.route s).steps ∧
    a.result.remaining = m.budget - (m.route s).cost ∧ a.result.used = [(m.route s).used] := by
  rcases m with ⟨c,g,l,op⟩
  cases op <;> exact ⟨rfl,rfl,rfl⟩

/-- One and the same producer realizes the policy for arbitrary typed
inputs. It produces a real checked VM panic on every business denial. -/
theorem Rules.progress (rules : Rules cls table) (addr : owner < 2^251) (valid : Healthy s)
    (funded : m.funded) :
    let a := m.propose cls owner s
    m.accept cls table owner s a ∧ Expected m s a := by
  simp only [Message.funded,Bool.and_eq_true,decide_eq_true_eq] at funded
  obtain ⟨⟨⟨⟨typed,caller⟩,gas⟩,cap⟩,length⟩ := funded
  have paid : (m.call owner s).funded m.method.bounds.1 m.method.bounds.2 := by
    simp only [Message.call,Call.funded,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨caller,addr⟩,gas⟩,cap⟩,length⟩,valid.2⟩
  obtain ⟨steps,cost,used⟩ := price (m := m) (cls := cls) (owner := owner) (s := s)
  suffices result : accepted table (m.evidence cls owner s) ∧
      (m.propose cls owner s).result.after = m.next s ∧
      ((m.propose cls owner s).result.outcome.panic = false ↔ m.Allowed s) ∧
      (m.propose cls owner s).result.outcome.words =
        (if (m.propose cls owner s).result.outcome.panic then (m.route s).error else m.words s) by
    obtain ⟨ok,after,tag,payload⟩ := result
    exact ⟨Bool.and_eq_true_iff.mpr ⟨typed,submitted ok⟩,after,tag,payload,steps,cost,used⟩
  rcases m with ⟨c,g,l,op⟩
  cases op with
  | deploy u y z =>
    simp only [Method.typed,Bool.and_eq_true,decide_eq_true_eq] at typed
    obtain ⟨⟨spender,payer⟩,grant⟩ := typed
    obtain ⟨ok,_,_,_,_,_,state⟩ := constructor_progress rules.funded paid spender payer grant
    exact ⟨ok,state,iff_of_true rfl trivial,rfl⟩
  | balances =>
    obtain ⟨ok,_,_,_,_,_,state⟩ := getter_progress rules.funded paid valid.1
    exact ⟨ok,state,iff_of_true rfl trivial,rfl⟩
  | transferFrom n =>
    have size : n < B := of_decide_eq_true typed
    obtain ⟨ok,_,_,observed⟩ := transfer_progress rules.funded paid valid.1 size
    let x : Message := ⟨c,g,l,.transferFrom n⟩
    let a := x.propose cls owner s
    change (if Permitted (host s) c n then _ else _) at observed
    refine ⟨ok,?_⟩
    change a.result.after = x.next s ∧ (a.result.outcome.panic = false ↔ x.Allowed s) ∧
      a.result.outcome.words = (if a.result.outcome.panic then (x.route s).error else x.words s)
    split at observed
    · rename_i legal
      obtain ⟨out,_,_,decisionOk⟩ := observed
      change decision (host s) c n = some (host a.result.after) at decisionOk
      change a.result.outcome = ⟨false,[]⟩ at out
      refine ⟨?_,iff_of_true (congrArg Outcome.panic out) legal,by rw [out]; rfl⟩
      simp only [x,Message.next,Message.bill,advance,decisionOk]
      rfl
    · rename_i bad
      obtain ⟨tag,state,words⟩ := observed
      change a.result.outcome.panic = true at tag
      have denied : decision (host s) c n = none := by simp [decision,bad]
      refine ⟨?_,iff_of_false (fun h => Bool.noConfusion (tag.symm.trans h)) bad,?_⟩
      · simp only [x,Message.next,Message.bill,advance,denied]
        exact state
      · rw [if_pos tag]
        exact words

/-- Exact public success domain. This existential equivalence makes no
uniqueness claim about an accepted execution's choice of panic tag. -/
theorem Rules.successful_iff (rules : Rules cls table) (addr : owner < 2^251)
    (valid : Healthy s) (funded : m.funded) :
    (∃ a, m.accept cls table owner s a ∧ a.result.outcome.panic = false) ↔ m.Allowed s := by
  obtain ⟨ok,exactResult⟩ := rules.progress addr valid funded
  exact ⟨fun ⟨_,checked,successful⟩ => ((rules.safe checked).success successful).1,
    fun allowed => ⟨_,ok,exactResult.policy.mpr allowed⟩⟩

/-- Universal denial, plus a funded witness. Denial here excludes nonadmission. -/
theorem Rules.denial (rules : Rules cls table) (addr : owner < 2^251)
    (valid : Healthy s) (funded : m.funded) (bad : ¬m.Allowed s) :
    (∃ a, m.accept cls table owner s a ∧ Expected m s a ∧
       a.result.outcome.panic = true ∧ a.result.after = s) ∧
    ∀ a, m.accept cls table owner s a → a.result.outcome.panic = true ∧ a.result.after = s := by
  obtain ⟨ok,exactResult⟩ := rules.progress addr valid funded
  exact ⟨⟨_,ok,exactResult,(rules.safe ok).denied bad⟩,fun _ h => (rules.safe h).denied bad⟩

#print axioms Rules.progress
#print axioms Rules.successful_iff
#print axioms Rules.denial
end MeteredPayment.API
