import MeteredOZMixed

/-! Build live metered histories including reapproval. A simple predictor
reads only the public calls and the three opening amounts. Its success
bits are guaranteed for the constructed history alone. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredHistory (Action one run fromEvidence)
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors)
open MeteredOZ.Wide (Live Order Index)

namespace MeteredOZ.Mixed

/-- Pay and approval certificates for exactly the same token, payer and spender. -/
def certified (table : Table) (cls : Class) (a : Actors) (xs : Index) : Bool :=
  Wide.certified table cls a xs && Approval.certified table cls (Approval.Actors.make a.payer a.spender)

/-- Only approvals have a variable budget. -/
def supported : Call → Bool
  | .approve _ gas => 75440 ≤ gas && gas ≤ 2^63
  | .pay _ => true

/-- The late approval path has both tentative writes but no committed event. -/
def expected (f : Funds) (c : Call) : Bool :=
  match c with
  | .approve _ gas => decide (76440 ≤ gas)
  | .pay _ => allowed f c

/-- Forecast a whole sequence, including repeated substitutions of the grant. -/
def forecast : Funds → List Call → List Bool
  | _, [] => []
  | f, c::cs =>
    let b := expected f c
    b :: forecast (if b then update f c else f) cs

/-- Construct a single metered receipt and witness at the current state. -/
def propose (cls : Class) (a : Actors) (xs : Index) (s : World) : Call → Action
  | .approve n gas => fromEvidence (Approval.build cls (Approval.Actors.make a.payer a.spender)
      ⟨s,a.token,n,gas,1024⟩)
  | .pay o => fromEvidence (Wide.build cls a xs (o.query s))

/-- A later proposal starts in the complete poststate, including earlier events. -/
def generate (cls : Class) (a : Actors) (xs : Index) : World → List Call → List Action
  | _, [] => []
  | s, c::cs =>
    let r := propose cls a xs s c
    r :: generate cls a xs r.result.after cs

variable {table : Table} {cls : Class} {a : Actors} {xs : Index} {s : World}
  {r : Action} {c : Call} {cs : List Call}

/-- Extract the weaker hypotheses needed to check arbitrary witnesses. -/
theorem static (cert : certified table cls a xs) : target table cls ∧ a.separate :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1

/-- A refusal for arithmetic reasons forces complete rollback on every
accepted witness, even if the source of its panic differs. -/
theorem denied (ok : Effect a s c r) (impossible : allowed (observe a s) c = false) :
    r.result.outcome.panic = true ∧ r.result.after = s := by
  cases panic : r.result.outcome.panic with
  | true => exact ⟨rfl,ok.rollback panic⟩
  | false =>
    have valid := (ok.paid panic).2.1
    rw [impossible] at valid
    contradiction

/-- An original accepted action exists with exactly the predicted status. -/
theorem single (cert : certified table cls a xs) (start : Live a s) (ready : supported c) :
    let r := propose cls a xs s c
    c.matches a r ∧ one cls table a.token.val s r ∧
    committed r = expected (observe a s) c := by
  obtain ⟨payments,grants⟩ := Bool.and_eq_true_iff.mp cert
  cases c with
  | approve n gas =>
    let q : Approval.Query := ⟨s,a.token,n,gas,1024⟩
    have valid : q.valid := by
      simp only [Approval.Query.valid,Bool.and_eq_true,decide_eq_true_eq,q]
      simp only [supported,Bool.and_eq_true,decide_eq_true_eq] at ready
      exact ⟨⟨ready,by decide⟩,start.cells⟩
    have done := Approval.progress grants valid
    refine ⟨⟨rfl,rfl⟩,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp done.2.1).1,done.1⟩,?_⟩
    change (!q.late) = decide (76440 ≤ gas)
    by_cases enough : 76440 ≤ gas
    · simp [q,Approval.Query.late,enough,Nat.not_lt.mpr enough]
    · simp [q,Approval.Query.late,enough,Nat.lt_of_not_ge enough]
  | pay o =>
    have valid := Wide.valid (q := o.query s) start (Nat.le_refl _)
    have done := Wide.progress payments valid
    refine ⟨⟨rfl,rfl⟩,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp done.2.1).1,done.1⟩,?_⟩
    change (!(o.query s |>.branch a).panic) = allowed (observe a s) (.pay o)
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',allowed,decide_eq_true_eq]
    exact Wide.funded_iff valid

private theorem next (effect : Effect a s c r) :
    observe a r.result.after =
      if committed r then update (observe a s) c else observe a s := by
  cases panic : r.result.outcome.panic with
  | false => simpa [committed,panic] using (effect.paid panic).2.2
  | true => simp [committed,panic,effect.rollback panic]

private theorem construct (cert : certified table cls a xs) (start : Live a s)
    (ready : cs.all supported) :
    let rows := generate cls a xs s cs
    List.Forall₂ (Call.matches a) cs rows ∧
    rows.map committed = forecast (observe a s) cs ∧
    ∃ t, run cls table a.token.val s rows = some t := by
  induction cs generalizing s with
  | nil => exact ⟨.nil,rfl,s,rfl⟩
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ready
    let r := propose cls a xs s c
    obtain ⟨match_,checked,status⟩ := single cert start ready.1
    obtain ⟨image,apart⟩ := static cert
    have effect := step image apart start match_ checked
    obtain ⟨bindings,bits,t,tail⟩ := ih effect.live ready.2
    refine ⟨.cons match_ bindings,?_,t,?_⟩
    · change List.map committed (r :: generate cls a xs r.result.after cs) = _
      rw [List.map_cons,forecast,bits,next effect,status]
    · change run cls table a.token.val s (r :: _) = _
      rwa [run,if_pos checked]

/-- Every supported mixed schedule has a checked execution. Its exact
success bits, both balances, active grant and failure rollbacks are derived. -/
theorem progress (cert : certified table cls a xs) (start : Live a s)
    (ready : cs.all supported) :
    let rows := generate cls a xs s cs
    List.Forall₂ (Call.matches a) cs rows ∧
    rows.map committed = forecast (observe a s) cs ∧
    ∃ t, run cls table a.token.val s rows = some t ∧ Live a t ∧ Steps a s cs rows ∧
      fold (observe a s) cs (forecast (observe a s) cs) = some (observe a t) ∧
      amountAt t a.source + amountAt t a.sink = amountAt s a.source + amountAt s a.sink := by
  obtain ⟨matching,bits,t,checked⟩ := construct cert start ready
  obtain ⟨image,apart⟩ := static cert
  obtain ⟨live,steps,agree,total⟩ := history image apart start matching checked
  rw [bits] at agree
  exact ⟨matching,bits,t,checked,live,steps,agree,total⟩

#print axioms static
#print axioms denied
#print axioms single
#print axioms progress
end MeteredOZ.Mixed
