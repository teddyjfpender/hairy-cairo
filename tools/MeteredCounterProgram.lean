import MeteredCounterCommands

/-! The public proof interface for the counter binds dispatch, requests,
arbitrary private witnesses, receipts, rollback and the resulting world.
No theorem here uses a particular class supplied by the client until its
image, typed entry table and entry laws have been checked. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredSchedule

namespace MeteredCounter.Policy

/-- Exactly the order of invocations, including caller and testing gas. -/
def schedule (cs : List Command) := cs.map Command.call

def ExactCommands (cls : Class) (table : MeteredClass.Table) : Prop :=
  ∀ (address : AddressValue) (c : Command), Exact cls table address.val Valid c.call

/-- This is a constructive statement. The model has no private inputs.
Every model result entails the existence of accepting witnesses. -/
def Histories (cls : Class) (table : MeteredClass.Table) : Prop :=
  ∀ (address : AddressValue) (s : World) (cs : List Command) (rs : List Receipt) (t : World),
    Valid s →
      (observed cls table address.val s (schedule cs) rs t ↔ model s (schedule cs) = some (rs,t)) ∧
      (observed cls table address.val s (schedule cs) rs t → Valid t)

/-- A proof of the class must cover both directions of dispatch and give
a model for an arbitrary typed list, including failed calls. -/
structure Whole (cls : Class) (table : MeteredClass.Table) : Prop where
  image : cls = contract
  typed : MeteredABI.validate table
  entries : cls.entries = table.map Prod.fst
  coverage : ∀ e, e ∈ cls.entries ↔ ∃ c : Command, c.call.entry = e
  single : ExactCommands cls table
  many : Histories cls table

variable {cls : Class} {table : MeteredClass.Table}

theorem histories (single : ExactCommands cls table) : Histories cls table := by
  intro address s cs rs t valid
  have laws : ∀ c ∈ schedule cs, Exact cls table address.val Valid c := by
    intro c mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact single address x
  exact ⟨MeteredSchedule.history laws valid,MeteredSchedule.invariant laws valid⟩

/-- The model, and hence every checked request list, has at most one
complete list of receipts and resulting world. -/
theorem deterministic (many : Histories cls table) (address : AddressValue) (cs : List Command)
    {s t u : World} {rs qs : List Receipt} (valid : Valid s)
    (left : observed cls table address.val s (schedule cs) rs t)
    (right : observed cls table address.val s (schedule cs) qs u) :
    rs = qs ∧ t = u := by
  have a := (many address s cs rs t valid).1.mp left
  have b := (many address s cs qs u valid).1.mp right
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

theorem atomic (single : ExactCommands cls table) (address : AddressValue)
    (c : Command) {s : World} (valid : Valid s) {r : Receipt} {w : Witness}
    (ok : MeteredABI.accepts table (c.call.input.request cls address.val s) c.call.entry r w)
    (panic : r.outcome.panic = true) : r.after = s := by
  have law := single address c
  obtain ⟨_,rfl⟩ := (law.receipt s valid r).mp ⟨w,ok⟩
  exact law.rollback s valid panic

/-- Assemble the four independent proofs without altering the original
ABI, execution policy, or receipt specification of any entry. -/
theorem combine (typed : MeteredABI.validate table)
    (rows : contract.entries = table.map Prod.fst)
    (add : ∀ (a : AddressValue) (i : Limits) (n : Amount),
      Exact contract table a.val Valid (plus i n)) : Whole contract table := by
  have single : ExactCommands contract table := by
    rintro a ⟨i,op⟩
    cases op with
    | get => exact read_exact typed rows a i
    | create n other => exact initialize_exact typed rows a i n other
    | increase n => exact add a i n
    | decrease n => exact minus_exact typed rows a i n
  exact ⟨rfl,typed,rows,dispatch,single,histories single⟩

#print axioms histories
#print axioms deterministic
#print axioms atomic
#print axioms combine
end MeteredCounter.Policy
