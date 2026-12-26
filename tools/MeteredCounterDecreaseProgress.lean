import MeteredCounterDecreasePlan
import MeteredCounterEarly
import MeteredCounterGetter

/-! Exact public behavior of decrease_counter when the testing runner
starts with an explicitly empty deployment registry. Even the fully
funded case panics, leaving the entire public world unchanged. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter.Decrease

variable {caller owner amount budget : Nat} {s : World}
local notation "query" => invoke caller owner s amount budget

def proposal (caller owner : Nat) (s : World) (amount budget : Nat) : Witness :=
  let q := invoke caller owner s amount budget
  let r := result s amount budget
  let t := if budget < 63400 then Method.decrease.early 1 (budget-10000)
    else if budget < 68400 then Update.decrease.rejected amount (budget-63400)
    else plan s amount (budget-63400)
  t.fixture q external228 r

theorem progress (auth : (query).valid external228) (fits : amount < 2^128)
    (valid : s.get ownerKey < 2^251) (paid : 10000 ≤ budget) :
    Metered.check query external228 (result s amount budget)
      (proposal caller owner s amount budget) := by
  unfold proposal result
  split
  · exact Method.progress (meth := .decrease) (q := query) rfl (gate auth paid)
      (show 20 ≤ 4096 by decide) (show 1 < 2^64 by decide)
      (by change budget-10000 < 53400; omega)
  split
  · exact Update.progressLow (u := .decrease) (q := query) (g := budget-63400)
      rfl rfl (gate auth paid) rfl (Nat.sub_le ..)
      (by change budget-10000 = 53400+(budget-63400); omega) fits (by omega)
  · exact complete auth fits valid (by omega) rfl

/-- No assumption on the counter value. The owner slot alone must be a
valid address. The budget includes the 10000-gas precharge. -/
theorem exact_decrease {table : List (Entry × MeteredABI.Signature)} {r : Receipt}
    (typed : MeteredABI.validate table) (rows : contract.entries = table.map Prod.fst)
    (auth : (query).valid external228)
    (fits : amount < 2^128) (valid : s.get ownerKey < 2^251) (limit : Nat) :
    (∃ w, MeteredABI.accepts table {(query) with stepLimit := limit} external228 r w) ↔
      10000 ≤ budget ∧ (result s amount budget).steps ≤ limit ∧ r = result s amount budget := by
  refine exact_entry (q := query) (result := result s amount budget)
    typed rows (progress auth fits valid) ?_ limit
  intro cap x w ok
  exact unique rfl rfl rfl fits valid ok

/-- Even under the higher budget a missed call is not a child edge.
This only applies to the explicit empty registry in Decrease.invoke. -/
theorem closed (s : World) (amount budget : Nat) :
    ((result s amount budget).ops.filter Op.edge).isEmpty = true := by
  unfold result
  split
  · rfl
  · split <;> rfl

#print axioms closed
#print axioms progress
#print axioms exact_decrease
end MeteredCounter.Decrease
