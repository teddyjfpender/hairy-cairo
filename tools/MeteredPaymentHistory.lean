import MeteredPaymentLedger

/-! The public call list alone determines the funded history and its final
state. Each step uses the previous committed state. A denial leaves the
visible grant and all events available to the next call. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment
open MeteredHistory MeteredPayment.Progress

namespace MeteredPayment.History
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

structure Bill where
  caller : Nat
  amount : Nat
  budget : Nat
  limit : Nat

def Bill.valid (b : Bill) : Bool :=
  b.caller < 2^251 && b.amount < B && 145500 ≤ b.budget && b.budget < 2^64 && 176 ≤ b.limit

def Bill.call (b : Bill) (owner : Nat) (s : World) : Progress.Call :=
  ⟨s,b.caller,owner,b.budget,b.limit⟩

def Bill.entry (b : Bill) (cls : Class) (owner : Nat) (s : World) :=
  fromEvidence (Progress.pay cls (b.call owner s) b.amount)

def advance (s : World) (b : Bill) : World :=
  match decision (host s) b.caller b.amount with
  | some next => ⟨next.cells,next.events⟩
  | none => s

def closing : World → List Bill → World
  | s, [] => s
  | s, b :: rest => closing (advance s b) rest

def actions (cls : Class) (owner : Nat) : World → List Bill → List Action
  | _, [] => []
  | s, b :: rest => b.entry cls owner s :: actions cls owner (advance s b) rest

def charges : World → List Bill → List Credit
  | _, [] => []
  | s, b :: rest =>
    let tail := charges (advance s b) rest
    if Permitted (host s) b.caller b.amount then (b.caller,b.amount)::tail else tail

def Healthy (s : World) := typed s ∧
  s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus) = true

variable {s : World} {cls : Class} {table : MeteredHistory.Table} {owner : Nat} {b : Bill}

theorem preserved (valid : Healthy s) (b : Bill) : Healthy (advance s b) := by
  unfold advance
  cases h : decision (host s) b.caller b.amount with
  | none => exact valid
  | some t =>
    obtain ⟨legal,eq⟩ := decision_iff.mp h
    let u : World := ⟨t.cells,t.events⟩
    have facts : u.get layout.payer + b.amount = s.get layout.payer ∧
        u.get layout.recipient = s.get layout.recipient + b.amount ∧
        u.get layout.grant + b.amount = s.get layout.grant ∧
        u.get layout.spender = s.get layout.spender ∧ u.events =
          s.events ++ [([layout.topic],[b.amount])] := effects h
    obtain ⟨py,credit,grant,spender,_⟩ := facts
    obtain ⟨domain,cells⟩ := valid
    have fits : s.get layout.recipient + b.amount < B := legal.2.2.2.2.2.2
    simp only [typed,Bool.and_eq_true,decide_eq_true_eq] at domain
    change Healthy u
    constructor
    · simp only [typed,Bool.and_eq_true,decide_eq_true_eq]
      omega
    · have max : B < feltModulus := by decide
      have g : layout.grant < 2^251 := by decide
      have r : layout.recipient < 2^251 := by decide
      have p : layout.payer < 2^251 := by decide
      have entry : u.cells = (layout.grant,s.get layout.grant-b.amount)::
          (layout.recipient,s.get layout.recipient+b.amount)::
          (layout.payer,s.get layout.payer-b.amount)::s.cells := by
        unfold u
        rw [eq]
        rfl
      rw [entry]
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨g,by omega⟩,⟨r,by omega⟩,⟨p,by omega⟩,cells⟩

/-- Typed initial values stay typed for *every* accepted transfer history,
including when some executions were produced by a different witness builder.
Apply the same theorem to any accepted prefix for its intermediate state. -/
theorem healthy_after {t : World} {as : List Action}
    (recognizedClass : recognized cls) (valid : Healthy s) (calls : Transfers as)
    (executed : run cls table owner s as = some t) : Healthy t := by
  induction as generalizing s with
  | nil => exact (Option.some.inj executed) ▸ valid
  | cons a rest ih =>
    obtain ⟨entry,f,args⟩ := calls a List.mem_cons_self
    have restCalls : Transfers rest := fun b h => calls b (List.mem_cons_of_mem _ h)
    rw [run] at executed
    split at executed <;> try contradiction
    rename_i checked
    apply ih _ restCalls executed
    obtain ⟨_,⟨m,cert⟩,_⟩ := MeteredHistory.sound checked
    rw [entry] at cert
    cases tag : a.result.outcome.panic with
    | true => rwa [(cert.onPanic tag).1]
    | false =>
      have actual : decision (host s) a.input.caller f.val = some (host a.result.after) :=
        (MeteredPayment.success (q := a.input.request cls owner s) (a := f)
          recognizedClass args cert tag).2.2.1
      have next := preserved valid ⟨a.input.caller,f.val,a.input.budget,a.input.limit⟩
      simp only [advance,actual] at next
      exact next

private theorem next (compiled : target table cls) (addr : owner < 2^251)
    (valid : Healthy s) (ok : b.valid) :
    let a := b.entry cls owner s
    one cls table owner s a ∧ a.entry = transfer ∧ a.input.args = #[Felt.ofNat b.amount] ∧
    a.input.caller = b.caller ∧ a.result.after = advance s b ∧
    (a.result.outcome.panic = false ↔ Permitted (host s) b.caller b.amount) := by
  simp only [Bill.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨who,amount⟩,paid⟩,gas⟩,steps⟩ := ok
  have funded : (b.call owner s).funded 145500 176 := by
    simp only [Bill.call,Call.funded,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨who,addr⟩,paid⟩,gas⟩,steps⟩,valid.2⟩
  obtain ⟨accepted,entry,args,behavior⟩ := transfer_progress compiled funded valid.1 amount
  obtain ⟨typedFrame,checked⟩ := Bool.and_eq_true_iff.mp accepted
  refine ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp checked).1,typedFrame⟩,entry,args,rfl,?_⟩
  change (if Permitted (host s) b.caller b.amount then _ else _) at behavior
  split at behavior
  · rename_i yes
    obtain ⟨out,_,_,approved⟩ := behavior
    change decision (host s) b.caller b.amount = some _ at approved
    exact ⟨by unfold advance; rw [approved]; rfl,iff_of_true (congrArg Outcome.panic out) yes⟩
  · rename_i no
    obtain ⟨failed,after,_⟩ := behavior
    have denied : decision (host s) b.caller b.amount = none := by simp [decision,no]
    refine ⟨by unfold advance; rw [denied]; exact after,iff_of_false ?_ no⟩
    exact fun ok => Bool.noConfusion (ok.symm.trans failed)

private theorem generate (compiled : target table cls) (addr : owner < 2^251)
    (valid : Healthy s) {bs : List Bill} (ok : ∀ b ∈ bs, b.valid) :
    let rows := actions cls owner s bs
    run cls table owner s rows = some (closing s bs) ∧ Transfers rows ∧
    credited rows = charges s bs ∧ Healthy (closing s bs) := by
  induction bs generalizing s with
  | nil => exact ⟨rfl,by simp [Transfers,actions],rfl,valid⟩
  | cons b rest ih =>
    have admissible := ok b List.mem_cons_self
    have amount : b.amount < feltModulus := by
      simp only [Bill.valid,Bool.and_eq_true,decide_eq_true_eq] at admissible
      exact admissible.1.1.1.2.trans (by decide)
    obtain ⟨step,entry,args,who,settled,emitted⟩ := next compiled addr valid admissible
    obtain ⟨later,shape,ledger,final⟩ := ih (preserved valid b)
      (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    simp only [actions,closing]
    refine ⟨?_,?_,?_,final⟩
    · rw [run,if_pos step,settled]
      exact later
    · rintro a mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨entry,_,args⟩
      · exact shape _ h
    · rw [charges,← ledger]
      cases failed : (b.entry cls owner s).result.outcome.panic with
      | true =>
        have no : ¬ Permitted (host s) b.caller b.amount :=
          fun yes => Bool.noConfusion (failed.symm.trans (emitted.mpr yes))
        simp [credited,failed,no]
      | false =>
        simp [credited,failed,emitted.mp failed,args,who,Felt.ofNat,Nat.mod_eq_of_lt amount]

/-- No history, private memories or intermediate stores are hypotheses.
A public list of any length is executed against the very same class and
typed dispatch. Its actual success subsequence equals the host decision
sequence, and its cumulative settlement is exact. -/
theorem funded_history (compiled : target table cls) (recognizedClass : recognized cls)
    (addr : owner < 2^251) (valid : Healthy s) (bs : List Bill) (ok : ∀ b ∈ bs, b.valid) :
    let rows := actions cls owner s bs
    run cls table owner s rows = some (closing s bs) ∧
    credited rows = charges s bs ∧ Healthy (closing s bs) ∧
    Settled s (closing s bs) (charges s bs) := by
  obtain ⟨run,shape,ledger,final⟩ := generate compiled addr valid ok
  exact ⟨run,ledger,final,ledger ▸ all_histories recognizedClass shape run⟩

/-- A repeated charge, a denial during the caller check, a late denial
after tentative effects, and a zero-amount event. Reusing the checked
suffix on the wrong state must fail the VM's history check. -/
def controls (table : MeteredHistory.Table) (cls : Class) : Except String Nat := do
  let initial : World := ⟨[(layout.spender,33),(layout.payer,100),(layout.grant,10)],
    [([layout.topic],[5])]⟩
  let calls : List Bill :=
    [⟨33,5,145500,176⟩,⟨44,1,145500,176⟩,⟨33,6,145500,176⟩,⟨33,5,145500,176⟩,⟨33,0,145500,176⟩]
  let rows := actions cls 77 initial calls
  let some after := run cls table 77 initial rows | throw "funded history rejected"
  unless decide (after = closing initial calls) &&
      rows.map (·.result.outcome.panic) == [false,true,true,false,false] &&
      credited rows == [(33,5),(33,5),(33,0)] && charges initial calls == credited rows &&
      after.get layout.payer == 90 && after.get layout.recipient == 10 &&
      after.get layout.grant == 0 && after.events == initial.events ++ log (credited rows) do
    throw "history lost a charge, leaked a reverted event or changed settlement order"
  if (run cls table 77 initial rows.tail).isSome then
    throw "accepted a history suffix with stale prestate"
  return rows.length

#print axioms preserved
#print axioms healthy_after
#print axioms funded_history
end MeteredPayment.History
