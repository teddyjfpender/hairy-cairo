import MeteredOZApprovalFrame

/-! A single static approval plan for the payer and spender. All u256
values, admitted sparse prestates, contract addresses and budgets in the
stated interval are quantified after the plan has been checked. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress
open MeteredOZ.Spend (Account Amount Table data approveEntry grant setPair logEvent approved)

namespace MeteredOZ.Approval
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def certified (table : Table) (cls : Class) (a : Actors) : Bool :=
  Spend.target table cls && a.payer.val != 0 && a.spender.val != 0 &&
    (Plan.mk a false).confirms cls && (Plan.mk a true).confirms cls

structure Query where
  before : World
  address : Account
  amount : Amount
  budget : Nat
  limit : Nat

def Query.valid (q : Query) :=
  75440 ≤ q.budget && q.budget ≤ 2^63 && 158 ≤ q.limit &&
    q.before.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)

def Query.late (q : Query) := decide (q.budget < 76440)
def Query.plan (q : Query) (a : Actors) : Plan := ⟨a,q.late⟩

/-- Here the two symbolic numeric registers are the independent u128
words of the amount. The selected path makes no comparison between them. -/
def Query.params (q : Query) (a : Actors) : Data :=
  ⟨0,q.address.val,0,q.amount.lo.val,q.amount.hi.val,0,0,q.budget+(q.plan a).shift⟩

def Query.request (q : Query) (a : Actors) (cls : Class) : Request :=
  ⟨.cairoTesting222,cls,.external,⟨a.payer.val,q.address.val,approveEntry.selector,false⟩,
    data a.spender.val q.amount,q.budget,q.before,q.limit⟩

def Query.after (q : Query) (a : Actors) :=
  if q.late then q.before else
    logEvent (setPair q.before (grant a.payer.val a.spender.val) q.amount.value)
      approved a.payer.val a.spender.val q.amount.value

def build (cls : Class) (a : Actors) (q : Query) : Evidence :=
  let p := q.plan a
  let x := q.params a
  ⟨q.request a cls,approveEntry,p.receipt q.before x,p.witness cls q.before x q.limit⟩

variable {table : Table} {cls : Class} {a : Actors} {q : Query}

theorem static (both : certified table cls a) (late : Bool) :
    Spend.target table cls ∧ (Plan.mk a late).confirms cls := by
  simp only [certified,Bool.and_eq_true] at both
  obtain ⟨⟨⟨⟨image,_⟩,_⟩,paid⟩,low⟩ := both
  exact ⟨image,by cases late; exact paid; exact low⟩

private theorem prepared (a : Actors) (funded : q.valid) :
    (q.plan a).Funded (q.params a) ∧ (q.plan a).steps ≤ q.limit := by
  simp only [Query.valid,Bool.and_eq_true,decide_eq_true_eq] at funded
  obtain ⟨⟨⟨low,cap⟩,limit⟩,_⟩ := funded
  have late : (q.plan a).late = true ↔ q.budget < 76440 := decide_eq_true_iff
  have amount := q.amount.hi.isLt
  have gas : (q.params a).budget < 2^64 ∧ 145500 ≤ (q.params a).budget := by
    change q.budget + (q.plan a).shift < 2^64 ∧ 145500 ≤ q.budget + (q.plan a).shift
    by_cases h : q.budget < 76440 <;>
      simp only [Plan.shift,Plan.floor,Query.plan,Query.late,decide_eq_true_eq,h,↓reduceIte] <;> omega
  have branch : Path.success = Path.select (q.params a) := by
    simp [Path.select,Query.params,Nat.not_le.mpr amount]
  have length : (q.plan a).steps ≤ 158 := by
    unfold Plan.steps
    cases (q.plan a).late <;> cases (q.plan a).short <;> decide
  have zero : 0 < MeteredPayment.B := by decide
  refine ⟨⟨⟨by change 0 < 2^251; decide,q.address.isLt,by change 0 < 2^251; decide,
    q.amount.lo.isLt,q.amount.hi.isLt,zero,zero,gas.1,gas.2,.inr (.inr branch)⟩,?_⟩,length.trans limit⟩
  intro h
  change q.budget + (q.plan a).shift - (q.plan a).shift < 76440
  rw [Nat.add_sub_cancel]
  exact late.mp h

/-- Existence on the complete supported funding range, with exact CPU
steps, return data, charge and state for the constructed witness. -/
theorem progress (both : certified table cls a) (funded : q.valid) :
    let ev := build cls a q
    MeteredABI.accepts table (q.request a cls) approveEntry ev.result ev.witness ∧
    Metered.check (q.request a cls) approveEntry ev.result ev.witness ∧
    ev.result.outcome = ⟨q.late,[if q.late then ascii "Syscall out of gas" else 1]⟩ ∧
    ev.result.after = q.after a ∧ ev.result.steps = (q.plan a).steps ∧
    ev.result.remaining = q.budget - (if q.late then 75440 else 76430) := by
  obtain ⟨image,plans⟩ := static both q.late
  obtain ⟨ready,length⟩ := prepared a funded
  have init := (Bool.and_eq_true_iff.mp funded).2
  let p := q.plan a
  let x := q.params a
  have full : Metered.check (p.request cls q.before x q.limit) approveEntry
      (p.receipt q.before x) (p.witness cls q.before x q.limit) :=
    Plan.complete plans ready init length
  have req : p.request cls q.before x q.limit = q.request a cls := by
    simp [p,x,Plan.request,Plan.ctx,Query.plan,Query.params,Query.request,data]
  rw [req] at full
  simp only [Spend.target,Bool.and_eq_true] at image
  have frame := (Bool.and_eq_true_iff.mp full).2
  refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr image.1.1.1.1,frame⟩,
    full,rfl,?_,rfl,?_⟩
  · rw [Query.after,logEvent,setPair,q.amount.hi_eq,q.amount.lo_eq,
      ← show p.key = grant a.payer.val a.spender.val from p.key_eq]
    rfl
  · change q.budget + p.shift - (p.shift + p.cost) = q.budget - p.cost
    rw [← Nat.sub_sub,Nat.add_sub_cancel]

/-- With fuel for the event, there exists a successful metered execution.
Every accepted alternative must either supply genuine rollback evidence
or agree on its result words and complete world. No premise equates
private memory, execution length, gas consumption or branch choices. -/
theorem funded_outcomes (both : certified table cls a) (valid : q.valid)
    (gas : 76440 ≤ q.budget) :
    let req := q.request a cls
    let c := Spend.Command.approve a.spender q.amount
    let ev := build cls a q
    (MeteredABI.accepts table req approveEntry ev.result ev.witness ∧
      ev.result.outcome.panic = false) ∧
    ∀ r w, MeteredABI.accepts table req approveEntry r w →
      Spend.RolledBack req c r w ∨
        (r.outcome.panic = false ∧ r.outcome.words = [1] ∧ r.after = ev.result.after) := by
  have image := (static both false).1
  have ok := progress both valid
  have success : (build cls a q).result.outcome.panic = false := by
    change q.late = false
    exact decide_eq_false (Nat.not_lt.mpr gas)
  let c := Spend.Command.approve a.spender q.amount
  have dec := (Spend.successful (q := q.request a cls) (c := c) image rfl ok.1 success).2
  refine ⟨⟨ok.1,success⟩,?_⟩
  intro r w accepted
  rcases Spend.all_witnesses (q := q.request a cls) (c := c) image rfl accepted with
      failed | ⟨no,words,after⟩
  · exact .inl failed
  exact .inr ⟨no,words,Option.some.inj (after.symm.trans dec)⟩

/-- The constructed low-budget panic happens after two provisional
writes. The explicit failed event is the last attempted operation. -/
theorem event_failure (both : certified table cls a) (valid : q.valid)
    (low : q.budget < 76440) :
    let req := q.request a cls
    let ev := build cls a q
    let key := grant a.payer.val a.spender.val
    MeteredABI.accepts table req approveEntry ev.result ev.witness ∧
    Spend.RolledBack req (.approve a.spender q.amount) ev.result ev.witness ∧
    ev.result.ops = [
      .info (q.budget-64440) a.payer.val q.address.val approveEntry.selector,
      .write (q.budget-65440) key q.amount.lo.val,
      .write (q.budget-70440) (key+1) q.amount.hi.val,
      .eventFailure (q.budget-75440) [approved,a.payer.val,a.spender.val]
        [q.amount.lo.val,q.amount.hi.val]] := by
  have image := (static both true).1
  have ok := (progress both valid).1
  have late : q.late = true := decide_eq_true low
  refine ⟨ok,?_,?_⟩
  · rcases Spend.all_witnesses (q := q.request a cls) (c := .approve a.spender q.amount)
        image rfl ok with failed | ⟨no,_⟩
    · exact failed
    exact Bool.noConfusion (late.symm.trans no)
  · simp only [build,Plan.receipt,Plan.ops,Plan.gas,Query.params,Query.plan,Plan.keys,late,
      ↓reduceIte,← Nat.sub_sub,Nat.add_sub_cancel,Plan.key_eq]

#print axioms event_failure
#print axioms funded_outcomes
#print axioms static
#print axioms progress
end MeteredOZ.Approval
