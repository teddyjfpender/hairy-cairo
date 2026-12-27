import MeteredOZWideFrame

/-! An actor and full-image certificate is independent of balances, grant
and amount. Instantiating it provides concrete VM acceptance and the
attempted effects, even when later arithmetic forces a panic. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredOZ.Pay (Actors)
open MeteredOZ.Spend

namespace MeteredOZ.Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def Packet.key : Packet → Option Nat
  | .access true _ k _ => some k
  | _ => none

def Packet.event : Packet → Option (List Nat)
  | .log _ _ topic sender target .. => some [topic,sender,target]
  | _ => none

def Branch.writes (a : Actors) (b : Branch) :=
  (if b.gate.charges then [a.authority,a.authority+1] else []) ++
  (if b.debit.denied then [] else [a.source,a.source+1]) ++
  (if b.panic then [] else [a.sink,a.sink+1])

def Branch.events (a : Actors) (b : Branch) :=
  (if b.gate.charges then [[approved,a.payer.val,a.spender.val]] else []) ++
  (if b.panic then [] else [[sent,a.payer.val,a.recipient.val]])

def Plan.ordered (p : Plan) :=
  decide (p.packets.filterMap Packet.key = p.b.writes p.a ∧
    p.packets.filterMap Packet.event = p.b.events p.a)

def topics (op : Op) := op.publication.map Prod.fst

theorem Plan.attempt {p : Plan} (ord : p.ordered) (x : Data) :
    (p.ops x).filterMap Op.key = p.b.writes p.a ∧
    (p.ops x).filterMap topics = p.b.events p.a := by
  obtain ⟨keys,events⟩ := of_decide_eq_true ord
  rw [← keys,← events,ops,List.filterMap_map,List.filterMap_map]
  have same (w : Packet) :
      Op.key (w.eval (p.b.context p.a) x) = w.key ∧
      topics (w.eval (p.b.context p.a) x) = w.event := by
    cases w with
    | access w _ _ _ => cases w <;> exact ⟨rfl,rfl⟩
    | _ => exact ⟨rfl,rfl⟩
  exact ⟨congrArg (fun f => p.packets.filterMap f) (funext fun w => (same w).1),
    congrArg (fun f => p.packets.filterMap f) (funext fun w => (same w).2)⟩

abbrev Index := List (Branch × Sketch)

def pick (a : Actors) (xs : Index) (b : Branch) : Plan :=
  ⟨(xs.lookup b).getD ⟨[],fun _ => #[],[],0⟩,a,b⟩

def certified (table : Table) (cls : Class) (a : Actors) (xs : Index) :=
  Spend.target table cls && a.separate && branches.all fun b =>
    let p := pick a xs b
    p.ordered && p.checked cls

def build (cls : Class) (a : Actors) (xs : Index) (q : Query) : Evidence :=
  let p := pick a xs (q.branch a)
  let x := q.data a
  ⟨q.request a cls,(q.command a).entry,p.receipt q.before x,p.witness cls q.before x q.limit⟩

variable {table : Table} {cls : Class} {a : Actors} {xs : Index} {q : Query}

theorem static (ok : certified table cls a xs) (q : Query) :
    let p := pick a xs (q.branch a)
    Spend.target table cls ∧ a.separate ∧ p.ordered ∧ p.checked cls := by
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨⟨image,apart⟩,plans⟩ := ok
  have small : (q.data a).amount.small := ⟨q.amount.lo.isLt,q.amount.hi.isLt⟩
  exact ⟨image,apart,Bool.and_eq_true_iff.mp (List.all_eq_true.mp plans _ (listed small q.delegated))⟩

theorem request_eq (a : Actors) (cls : Class) (xs : Index) (q : Query) :
    let p := pick a xs (q.branch a)
    p.b.entry = (q.command a).entry ∧
    p.request cls q.before (q.data a) q.limit = q.request a cls := by
  simp only [pick,Plan.request,Branch.context,Plan.args,Query.request,Query.command,
    Branch.entry,Query.branch,direct]
  cases q.delegated <;> exact ⟨rfl,rfl⟩

theorem progress (ok : certified table cls a xs) (valid : q.valid a) :
    let ev := build cls a xs q
    let b := q.branch a
    let p := pick a xs b
    MeteredABI.accepts table (q.request a cls) (q.command a).entry ev.result ev.witness ∧
    Metered.check (q.request a cls) (q.command a).entry ev.result ev.witness ∧
    ev.result.outcome = ⟨b.panic,[b.answer]⟩ ∧
    ev.result.remaining = p.remaining ∧ ev.result.steps = p.count ∧
    ev.result.ops = p.ops (q.data a) ∧
    ev.result.ops.filterMap Op.key = b.writes a ∧ ev.result.ops.filterMap topics = b.events a := by
  obtain ⟨image,_,ord,checked⟩ := static ok q
  obtain ⟨fit,given,limit⟩ := prepare valid
  obtain ⟨entry,req⟩ := request_eq a cls xs q
  have full := Plan.complete checked fit given limit
  rw [entry,req] at full
  simp only [Spend.target,Bool.and_eq_true] at image
  exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr image.1.1.1.1,
    (Bool.and_eq_true_iff.mp full).2⟩,full,rfl,rfl,rfl,rfl,Plan.attempt ord (q.data a)⟩

#print axioms Plan.attempt
#print axioms static
#print axioms request_eq
#print axioms progress
end MeteredOZ.Wide
