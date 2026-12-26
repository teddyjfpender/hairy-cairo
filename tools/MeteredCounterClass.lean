import MeteredCounterProgram
import MeteredCounterIncreaseProgress

/-! Discharge the last entry law. Whole includes dispatch coverage,
witness existence and uniqueness of the public outcome at every admitted
budget, rollback, and preservation of the typed store across histories. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredSchedule

namespace MeteredCounter.Policy

variable {table : MeteredClass.Table}

theorem plus_exact (typed : MeteredABI.validate table)
    (rows : contract.entries = table.map Prod.fst) (address : AddressValue) (i : Limits)
    (n : Amount) : Exact contract table address.val Valid (plus i n) := by
  constructor
  · intro s valid r
    have req : (Increase.invoke i.caller.val address.val s n.val i.gas.val).valid external112 :=
      (Increase.valid_iff ..).mpr ⟨i.caller.isLt,address.isLt,i.gas.isLt,valid.store⟩
    exact (Increase.exact_increase (r := r) typed rows req n.isLt valid.counter i.steps).trans
      and_assoc.symm
  · exact fun s _ => Increase.closed s n.val i.gas.val
  · exact fun _ valid => plus_valid i n valid
  · exact fun s _ => Increase.rollback s n.val i.gas.val

theorem whole {cls : Class} (image : cls = contract) (typed : MeteredABI.validate table)
    (rows : cls.entries = table.map Prod.fst) : Whole cls table := by
  subst cls
  exact combine typed rows (plus_exact typed rows)

#print axioms plus_exact
#print axioms whole
end MeteredCounter.Policy
