import MeteredCounterReadback
import MeteredCounterIncreaseResult
import MeteredCounterDecreaseProgress

/-! A finite list of typed public requests for the original counter.
Every argument, budget, caller and step limit is independently chosen.
The testing host has no deployed callee for the decrease callback. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredSchedule

namespace MeteredCounter.Policy

inductive Operation where
  | get
  | create (initial : Amount) (other : AddressValue)
  | increase (amount : Amount)
  | decrease (amount : Amount)

structure Command where
  limits : Limits
  operation : Operation

def plus (i : Limits) (n : Amount) : MeteredSchedule.Call :=
  ⟨⟨i.caller.val,external112.kind,external112.selector,Update.calldata n.val,
      i.gas.val,i.steps,false⟩,
    external112,fun s => Increase.result s n.val i.gas.val⟩

def minus (i : Limits) (n : Amount) : MeteredSchedule.Call :=
  ⟨⟨i.caller.val,external228.kind,external228.selector,Update.calldata n.val,
      i.gas.val,i.steps,true⟩,
    external228,fun s => Decrease.result s n.val i.gas.val⟩

def Command.call (c : Command) : MeteredSchedule.Call :=
  match c.operation with
  | .get => read c.limits
  | .create n other => create c.limits n other
  | .increase n => plus c.limits n
  | .decrease n => minus c.limits n

/-- Coverage of the actual dispatch list. The reverse implication prevents
a client constructing a command for a different entry. -/
theorem dispatch (e : Entry) :
    e ∈ contract.entries ↔ ∃ c : Command, c.call.entry = e := by
  let i : Limits := ⟨0,0,0⟩
  constructor
  · intro mem
    change e ∈ [external228,external112,entry,constructorEntry] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨⟨i,.decrease 0⟩,rfl⟩
    · exact ⟨⟨i,.increase 0⟩,rfl⟩
    · exact ⟨⟨i,.get⟩,rfl⟩
    · exact ⟨⟨i,.create 0 0⟩,rfl⟩
  · rintro ⟨⟨l,op⟩,rfl⟩
    cases op with
    | get => exact .tail _ (.tail _ (.head _))
    | create => exact .tail _ (.tail _ (.tail _ (.head _)))
    | increase => exact .tail _ (.head _)
    | decrease => exact .head _

/-- Success extends the sparse store and appends precisely one event.
All denials, even after a successful storage write, publish nothing. -/
theorem plus_valid (i : Limits) (n : Amount) {s : World} (valid : Valid s) :
    Valid ((plus i n).result s).after := by
  change Valid (Increase.result s n.val i.gas.val).after
  cases panic : (Increase.result s n.val i.gas.val).outcome.panic with
  | true => rw [Increase.rollback _ _ _ panic]; exact valid
  | false =>
    rw [Increase.commits _ _ _ panic]
    have fits := ((Increase.commits_iff s n.val i.gas.val).mp panic).2
    obtain ⟨counter,other,_⟩ := Increase.after_cells s n.val
    constructor
    · intro kv mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨show key < 2^251 by decide,fits.trans (by decide)⟩
      · exact valid.store kv tail
    · rw [counter]
      exact fits
    · rw [other]
      exact valid.other

variable {table : MeteredClass.Table}

theorem minus_exact (typed : MeteredABI.validate table)
    (rows : contract.entries = table.map Prod.fst) (address : AddressValue) (i : Limits)
    (n : Amount) : Exact contract table address.val Valid (minus i n) := by
  constructor
  · intro s valid r
    have req : (Decrease.invoke i.caller.val address.val s n.val i.gas.val).valid external228 :=
      (Decrease.valid_iff ..).mpr ⟨i.caller.isLt,address.isLt,i.gas.isLt,valid.store⟩
    exact (Decrease.exact_decrease (r := r) typed rows req n.isLt valid.other i.steps).trans
      and_assoc.symm
  · exact fun s _ => Decrease.closed s n.val i.gas.val
  · intro s valid
    change Valid (Decrease.result s n.val i.gas.val).after
    rw [(Decrease.rollback ..).1]
    exact valid
  · exact fun s _ _ => (Decrease.rollback s n.val i.gas.val).1

#print axioms dispatch
#print axioms plus_valid
#print axioms minus_exact
end MeteredCounter.Policy
