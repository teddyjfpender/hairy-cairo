import MeteredCounterRefusalPath

/-! The original 2.22.0 testing-profile counter getter at every gas
budget. The request has empty calldata and the current counter is a u128.
No receipt is accepted below admission. The gas intervals immediately
above admission have two different panic receipts with unchanged world. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter

variable {caller owner budget : Nat} {s : World} {r : Receipt}
local notation "query" => request caller owner s budget

/-- On admission the first two intervals are panic and the last succeeds.
Below 10,000 gas no call can reach the receipt stage. -/
def getterResult (s : World) (budget : Nat) : Receipt :=
  if budget < 14480 then refused .withdrawal s budget
  else if budget < 19480 then refused .storage s budget
  else success s budget

def getterWitness (caller owner : Nat) (s : World) (budget : Nat) : Witness :=
  if budget < 14480 then (Refusal.withdrawal.plan (budget-10000)).fixture (request caller owner s budget) entry
    (refused .withdrawal s budget)
  else if budget < 19480 then (Refusal.storage.plan (budget-14480)).fixture (request caller owner s budget) entry
    (refused .storage s budget)
  else witness caller owner s budget

theorem progress_getter (valid : (query).valid entry) (fits : s.get key < 2^128)
    (admitted : 10000 ≤ budget) :
    Metered.check query entry (getterResult s budget) (getterWitness caller owner s budget) := by
  unfold getterResult getterWitness
  split
  · have applies : Refusal.withdrawal.Applies budget := ⟨admitted,by change budget < 14480; omega⟩
    exact Route.complete (Refusal.certified valid applies
      (withdrawal_walk (g := budget-10000) (by omega)))
  · split
    · have applies : Refusal.storage.Applies budget :=
        ⟨by change 14480 ≤ budget; omega,by change budget < 19480; omega⟩
      exact Route.complete (Refusal.certified valid applies
        (storage_walk (g := budget-14480) (by omega)))
    · exact complete valid (by omega) fits

/-- Generic interface for all four entry points. The progress premise
is for an explicit constructive plan and the safety premise ranges over
all traces, including a caller-selected step cap. -/
theorem exact_entry {q : Request} {e : Entry} {result : Receipt} {honest : Witness}
    {table : List (Entry × MeteredABI.Signature)} (typed : MeteredABI.validate table)
    (rows : q.cls.entries = table.map Prod.fst)
    (progress : q.profile.charge ≤ q.budget → Metered.check q e result honest)
    (safe : ∀ {cap : Nat} {x : Receipt} {w : Witness},
      frame {q with stepLimit := cap} e x w → x = result)
    (limit : Nat) :
    (∃ w, MeteredABI.accepts table {q with stepLimit := limit} e r w) ↔
      q.profile.charge ≤ q.budget ∧ result.steps ≤ limit ∧ r = result := by
  constructor
  · rintro ⟨w,accepted⟩
    have ok := (Bool.and_eq_true_iff.mp accepted).2
    obtain ⟨_,cert⟩ := frame_sound ok
    have fee : q.gas + q.profile.charge = q.budget := cert.charged
    have eq := safe ok
    subst r
    exact ⟨by omega,cert.count.2,rfl⟩
  · rintro ⟨paid,bound,rfl⟩
    have ok := (Bool.and_eq_true_iff.mp (progress paid)).2
    exact ⟨honest,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨typed,decide_eq_true rows⟩,(frame_limit ok limit).mpr bound⟩⟩

/-- Exact universal behavior of get_counter() in the pinned counter class.
The right side has no private trace, hint, allocation or liveness premise. -/
theorem exact_getter {table : List (Entry × MeteredABI.Signature)}
    (typed : MeteredABI.validate table) (rows : contract.entries = table.map Prod.fst)
    (valid : (query).valid entry) (fits : s.get key < 2^128) (limit : Nat) :
    (∃ w, MeteredABI.accepts table {(query) with stepLimit := limit} entry r w) ↔
      10000 ≤ budget ∧ (getterResult s budget).steps ≤ limit ∧ r = getterResult s budget := by
  refine exact_entry (q := query) (result := getterResult s budget) typed rows (progress_getter valid fits) ?_ limit
  intro cap x w ok
  obtain ⟨_,cert⟩ := frame_sound ok
  have fee : budget-10000+10000 = budget := cert.charged
  unfold getterResult
  split
  · exact unique_failure (budget := budget) (mode := .withdrawal)
      (by change 10000 ≤ budget ∧ budget < 14480; omega) ok
  · split
    · exact unique_failure (budget := budget) (mode := .storage)
        (by change 14480 ≤ budget ∧ budget < 19480; omega) ok
    · exact unique (budget := budget) (by omega) fits ok

#print axioms progress_getter
#print axioms exact_entry
#print axioms exact_getter
end MeteredCounter
