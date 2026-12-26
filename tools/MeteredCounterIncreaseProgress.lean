import MeteredCounterIncrease
import MeteredCounterIncreaseCPU
import MeteredCounterIncreaseJournal
import MeteredCounterIncreaseHost
import MeteredCounterEarly
import MeteredCounterGetter

/-! A closed all-gas result for the stock increment selector. The
constructive half uses concrete, honestly assigned hints. The reverse
direction uses the separate arbitrary-witness Increase.unique proof. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter.Increase

variable {caller owner amount budget g : Nat} {s : World} {stage : Stage}
local notation "query" => invoke caller owner s amount budget
local notation "pathway" => stage.plan s amount g
local notation "out" => stage.receipt s amount g

theorem complete (auth : (query).valid external112) (fits : amount < 2^128)
    (valid : s.get key < 2^128) (paid : 43990 ≤ budget) (gas : g = budget-38990)
    (route : stage.covers amount (s.get key) g) :
    Metered.check query external112 out ((pathway).fixture query external112 out) := by
  have high : budget < 2^64 := (valid_iff.mp auth).2.2.1
  have bound : g < 2^64 := by omega
  exact host auth fits valid paid gas route (walked rfl fits valid bound route)
    (transcript (q := query) valid fits bound route)

def proposal (caller owner : Nat) (s : World) (amount budget : Nat) : Witness :=
  let q := invoke caller owner s amount budget
  let r := result s amount budget
  let t := if budget < 38990 then Method.increase.early 1 (budget-10000)
    else if budget < 43990 then Update.increase.rejected amount (budget-38990)
    else if 2^128 ≤ s.get key+amount then Stage.overflow.plan s amount (budget-38990)
    else if budget < 48990 then Stage.write.plan s amount (budget-38990)
    else if budget < 49990 then Stage.event.plan s amount (budget-38990)
    else Stage.success.plan s amount (budget-38990)
  t.fixture q external112 r

theorem progress (auth : (query).valid external112) (fits : amount < 2^128)
    (valid : s.get key < 2^128) (paid : 10000 ≤ budget) :
    Metered.check query external112 (result s amount budget)
      (proposal caller owner s amount budget) := by
  unfold proposal result
  split
  · exact Method.progress (meth := .increase) (q := query) rfl (gate auth paid)
      (show 20 ≤ 4096 by decide) (show 1 < 2^64 by decide)
      (by change budget-10000 < 28990; omega)
  split
  · exact Update.progressLow (u := .increase) (q := query) (g := budget-38990)
      rfl rfl (gate auth paid) rfl (Nat.sub_le ..)
      (by change budget-10000 = 28990+(budget-38990); omega) fits (by omega)
  split
  · exact complete (stage := .overflow) auth fits valid (by omega) rfl
      (by simp only [Stage.covers]; omega)
  split
  · exact complete (stage := .write) auth fits valid (by omega) rfl
      (by simp only [Stage.covers]; omega)
  split
  · exact complete (stage := .event) auth fits valid (by omega) rfl
      (by simp only [Stage.covers]; omega)
  · exact complete (stage := .success) auth fits valid (by omega) rfl
      (by simp only [Stage.covers]; omega)

/-- Both the old value and increment are u128. Overflow of their sum
is an allowed input, with a checked panic rather than an extra premise. -/
theorem exact_increase {table : List (Entry × MeteredABI.Signature)} {r : Receipt}
    (typed : MeteredABI.validate table) (rows : contract.entries = table.map Prod.fst)
    (auth : (query).valid external112)
    (fits : amount < 2^128) (valid : s.get key < 2^128) (limit : Nat) :
    (∃ w, MeteredABI.accepts table {(query) with stepLimit := limit} external112 r w) ↔
      10000 ≤ budget ∧ (result s amount budget).steps ≤ limit ∧ r = result s amount budget := by
  refine exact_entry (q := query) (result := result s amount budget)
    typed rows (progress auth fits valid) ?_ limit
  intro cap x w ok
  exact unique rfl rfl fits valid ok

#print axioms complete
#print axioms progress
#print axioms exact_increase
end MeteredCounter.Increase
