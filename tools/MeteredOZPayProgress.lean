import MeteredOZPayFrame
import MeteredOZPaySelection

/-! The public metered transfer theorem. A finite set of symbolic plans
is checked on the original image before the user chooses transfer mode,
amount, balances, grant or past events. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment.Progress MeteredOZ.Spend

namespace MeteredOZ.Pay
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The index holds no public caller or deployment information. These
are bound by the caller of the theorem, together with the class. -/
structure Sketch where
  rows : List Registers
  cols : Int → Array Cell

abbrev Index := List (Branch × Sketch)

def sketch (p : Plan) : Sketch := ⟨p.rows,p.cols⟩

def pick (a : Actors) (xs : Index) (b : Branch) : Plan :=
  let shape := (xs.lookup b).getD ⟨[], fun _ => #[]⟩
  ⟨a,b,shape.rows,shape.cols⟩

def certified (table : Table) (cls : Class) (a : Actors) (xs : Index) :=
  Spend.target table cls && a.separate && branches.all fun b => (pick a xs b).checked cls

def build (cls : Class) (a : Actors) (xs : Index) (q : Query) : Evidence :=
  let p := pick a xs (q.branch a)
  let x := q.values a
  ⟨q.request a cls,(q.command a).entry,p.receipt q.before x,p.witness cls q.before x q.limit⟩

variable {table : Table} {cls : Class} {a : Actors} {xs : Index} {q : Query}

theorem static (ok : certified table cls a xs) (q : Query) :
    Spend.target table cls ∧ a.separate ∧ (pick a xs (q.branch a)).checked cls := by
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨⟨image,apart⟩,plans⟩ := ok
  exact ⟨image,apart,List.all_eq_true.mp plans _ (q.listed a)⟩

theorem request_eq (a : Actors) (cls : Class) (xs : Index) (q : Query) :
    let p := pick a xs (q.branch a)
    p.b.route.entry = (q.command a).entry ∧
    p.request cls q.before (q.values a) q.limit = q.request a cls := by
  have direction := (q.selected a).1
  simp only [pick,Plan.request,Route.context,Plan.args,Query.request,Query.command,Route.entry,
    Query.branch,direction]
  cases q.delegated <;> exact ⟨rfl,rfl⟩

/-- For every admitted opening, a concrete checked witness exists, with
the certified registers and the exact result and charge for this path. -/
theorem progress (ok : certified table cls a xs) (valid : q.valid a) :
    let ev := build cls a xs q
    let p := pick a xs (q.branch a)
    MeteredABI.accepts table (q.request a cls) (q.command a).entry ev.result ev.witness ∧
    Metered.check (q.request a cls) (q.command a).entry ev.result ev.witness ∧
    ev.result.outcome = ⟨(q.route a).panic,[(q.route a).answer]⟩ ∧
    ev.result.remaining = (q.branch a).remaining ∧ ev.result.steps = p.count ∧
    ev.result.ops = p.ops (q.values a) := by
  obtain ⟨image,_,checked⟩ := static ok q
  obtain ⟨fit,given,limit⟩ := Query.prepare valid
  obtain ⟨entry,req⟩ := request_eq a cls xs q
  have full := Plan.complete checked fit given limit
  rw [entry,req] at full
  simp only [Spend.target,Bool.and_eq_true] at image
  exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr image.1.1.1.1,
    (Bool.and_eq_true_iff.mp full).2⟩,full,rfl,rfl,rfl,rfl⟩

/-- No proposal or hint equality is needed to reason about another
accepted witness. Every success agrees with the same ledger function. -/
theorem alternatives (ok : certified table cls a xs) {r : Receipt} {w : Witness}
    (accepted : MeteredABI.accepts table (q.request a cls) (q.command a).entry r w) :
    RolledBack (q.request a cls) (q.command a) r w ∨
    (r.outcome.panic = false ∧ r.outcome.words = [1] ∧
      (q.command a).decision q.before (q.request a cls).ctx.caller = some r.after) :=
  all_witnesses (q := q.request a cls) (c := q.command a) (static ok q).1 rfl accepted

theorem success (ok : certified table cls a xs) (valid : q.valid a)
    (paid : (q.route a).panic = false) :
    let req := q.request a cls
    let ev := build cls a xs q
    MeteredABI.accepts table req (q.command a).entry ev.result ev.witness ∧
    ev.result.outcome.panic = false ∧ ev.result.outcome.words = [1] ∧
    (q.command a).decision q.before req.ctx.caller = some ev.result.after ∧
    ∀ r w, MeteredABI.accepts table req (q.command a).entry r w →
      RolledBack req (q.command a) r w ∨
        (r.outcome.panic = false ∧ r.outcome.words = [1] ∧ r.after = ev.result.after) := by
  have ev := (progress ok valid).1
  have yes := successful (q := q.request a cls) (c := q.command a) (static ok q).1 rfl ev paid
  refine ⟨ev,paid,yes.1,yes.2,?_⟩
  intro r w accepted
  rcases alternatives ok accepted with rollback | ⟨no,words,after⟩
  · exact .inl rollback
  exact .inr ⟨no,words,Option.some.inj (after.symm.trans yes.2)⟩

#print axioms static
#print axioms request_eq
#print axioms progress
#print axioms alternatives
#print axioms success
end MeteredOZ.Pay
