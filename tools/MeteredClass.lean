import MeteredResult
import MeteredHistory

/-! The claims instantiated by check_metered_class.py. The supplied class
includes every word, dispatch row and normalized system hint. No witness
or progress hypothesis is supplied to either theorem. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredClass

abbrev Table := List (Entry × MeteredABI.Signature)

def call (cls : Class) (e : Entry) (caller owner : Nat) (s : World) (args : Array Felt)
    (budget limit : Nat) : Request :=
  ⟨.cairoTesting222,cls,e.kind,⟨caller,owner,e.selector,false⟩,args,budget,s,limit⟩

def Representable (s : World) :=
  ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus

/-- Includes below-precharge, panic and all step limits. The spec determines
every component of the receipt, including the complete host transcript. -/
def Single (cls : Class) (table : Table) (e : Entry) : Prop :=
  ∀ caller owner s (data : Array Felt) budget limit r,
    caller < 2^251 → owner < 2^251 → Representable s → budget < 2^64 →
    data.size < 2^64 →
    let q := call cls e caller owner s data budget limit
    (MeteredResult.possible q limit r ↔ ∃ w, MeteredABI.accepts table q e r w)

/-- Constructive runs for arbitrary finite lists of representable funded
calls and state preservation even for noncanonical private witnesses. -/
def History (cls : Class) (table : Table) : Prop :=
  (∀ owner s, owner < 2^251 → Representable s → ∀ calls : List MeteredHistory.Paid,
    MeteredHistory.run cls table owner s
      (calls.map (MeteredHistory.Paid.action owner s)) = some s) ∧
  (∀ owner s actions t, MeteredHistory.run cls table owner s actions = some t → t = s)

variable {cls : Class} {table : Table} {e : Entry}

theorem minimal (image : cls = Minimal.contract) (selected : e = Minimal.entry)
    (typed : MeteredABI.validate table) (rows : cls.entries = table.map Prod.fst) :
    Single cls table e ∧ History cls table := by
  subst cls e
  constructor
  · intro caller owner s data budget limit r callerFits addr store gas span
    let q := Minimal.request caller owner s data budget
    have valid : q.valid Minimal.entry :=
      (Minimal.valid_iff ..).mpr ⟨callerFits,addr,gas,store⟩
    have target : MeteredABI.minimalTarget q Minimal.entry := by
      simp [MeteredABI.minimalTarget,q,Minimal.request,Minimal.contract]
    exact MeteredResult.possible_iff target typed rows valid span limit
  · exact ⟨fun _ _ addr store calls => MeteredHistory.minimal typed rows.symm addr store calls,
      fun _ _ _ _ accepted => MeteredHistory.inert accepted rfl⟩

#print axioms minimal
end MeteredClass
