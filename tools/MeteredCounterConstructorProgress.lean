import MeteredCounterConstructorExit
import MeteredCounterConstructorJournal
import MeteredCounterEarly
import MeteredCounterGetter

/-! Construct an accepted, metered witness at each admitted gas value.
The proof uses its own honest arithmetic witnesses only in this direction. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Constructor
set_option maxRecDepth 8192

variable {caller owner counter account budget g : Nat} {stage : RouteKind} {s : World}
local notation "query" => invoke caller owner s counter account budget
local notation "selected" => stage.plan counter account g
local notation "out" => stage.receipt s counter account g

/-- All the remaining bounds checked by the host. The constructor does not
need to read or decode any preexisting storage value. -/
theorem valid_iff : (query).valid constructorEntry ↔
    caller < 2^251 ∧ owner < 2^251 ∧ budget < 2^64 ∧
      ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus := by
  have sel : constructorEntry.selector < 2^250 := by decide
  have inside : constructorEntry.offset < contract.code.size := by decide
  have ports : constructorEntry.ports.Nodup := by decide
  have rc : constructorEntry.ports.contains .rc := by decide
  have validSites : contract.sites.all (fun t => t.pc < contract.code.size) := by decide
  simp only [Request.valid,invoke,request,Bool.and_eq_true,decide_eq_true_eq,sel,inside,ports,rc,
    validSites,List.all_eq_true]
  simp [and_assoc]

-- The three symbolic stacks have up to 41 entries, hence more pointer
-- obligations than the 20-entry getter panic proof.
set_option maxHeartbeats 1000000 in
private theorem small : (selected).Finite query out := by
  cases stage <;> constructor
  all_goals first | exact Nat.lt_of_succ_le (by decide +revert) | rfl |
    simp [RouteKind.plan,Route.Piece.before,beginWrite,nextWrite,rejectWrite,finishWrite,
      Write.offset,invoke,calldata,RouteKind.receipt,deniedFirst,deniedSecond,accepted,
      word,ptr,Value.Valid64,Address.Valid64]

private theorem checks (amount : counter < 2^128)
    (valid : account < 2^251) (gas : g < 2^64) :
    ∀ x ∈ (selected).checks, x < 2^128 := by
  obtain ⟨hi,_,lo,shift,_⟩ := AddressTest.limbs valid
  have h : g < 2^128 := gas.trans (by decide)
  have same : (selected).checks = #[g,counter,account / AddressTest.unit,
      account % AddressTest.unit,(2^128-AddressTest.unit)+(account % AddressTest.unit)] := by
    cases stage <;> rfl
  rw [same]
  intro x mem
  replace mem := Array.mem_toList_iff.mpr mem
  change x ∈ [g,counter,account / AddressTest.unit,account % AddressTest.unit,
    (2^128-AddressTest.unit)+(account % AddressTest.unit)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact h
  · exact amount
  · exact hi
  · exact lo
  · exact shift

private theorem shapeOk (cost : g ≤ budget) :
    shape query constructorEntry out ((selected).fixture query constructorEntry out) := by
  have eq : shape query constructorEntry out ((selected).fixture query constructorEntry out) =
      (true && decide ((out).remaining ≤ budget) && true && true && true && true) := by
    cases stage <;> rfl
  have fee : (out).remaining ≤ budget := by
    cases stage with
    | firstFails => exact cost
    | secondFails => exact (Nat.sub_le ..).trans cost
    | writes => exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans cost)
  rw [eq]
  simp [fee]

private theorem gate (auth : (query).valid constructorEntry) (paid : 10000 ≤ budget) :
    admitCall query = .enter constructorEntry (query).gas :=
  admission.mpr ⟨rfl,auth,paid,rfl⟩

-- As with the getter, assemble all finite-memory obligations against
-- the same original image. All four result branches have separately
-- checked machine steps and the three storage routes share their prefix.
set_option maxHeartbeats 800000 in
theorem complete (auth : (query).valid constructorEntry)
    (amount : counter < 2^128) (valid : account < 2^251) (paid : 25750 ≤ budget)
    (gas : g = budget-25750) (applies : stage.covers g) :
    Metered.check query constructorEntry out ((selected).fixture query constructorEntry out) := by
  have high : budget < 2^64 := (valid_iff.mp auth).2.2.1
  have bound : g < 2^64 := by omega
  have cost : g ≤ budget := by omega
  have ports : constructorEntry.ports = [.rc] := rfl
  have uses : (out).used = [5] := by cases stage <;> rfl
  have final : ((selected).fixture query constructorEntry out).fixture.final =
      exitReg (selected).stack.size := by cases stage <;> rfl
  have stop : (selected).stack[(selected).stack.size-5-1]? = some (ptr 2 5) := by
    cases stage <;> rfl
  refine Route.complete ⟨rfl,gate auth (by omega),by decide,ports,?_,?_,small,
    checks amount valid bound,?_,?_,final,shapeOk cost,Route.input rfl ports ?_,
    Route.output ports uses final stop ?_,?_,?_,walked stage rfl valid bound,issued applies amount valid bound⟩
  · cases stage <;> rfl
  · cases stage <;> rfl
  · cases stage <;> rfl
  · cases stage <;> simp [RouteKind.receipt,deniedFirst,deniedSecond,accepted] <;> decide
  · rw [show (query).gas = 15750+g by change budget-10000 = _; omega]
    cases stage <;> rfl
  · cases stage <;> rfl
  · cases stage <;> rfl
  · cases stage <;> rfl

/-- An executable candidate for comparison with independent runner traces. -/
def proposal (caller owner : Nat) (s : World) (counter account budget : Nat) : Witness :=
  let q := invoke caller owner s counter account budget
  let r := result s counter account budget
  let t := if budget < 25750 then Method.initialize.early 2 (budget-10000)
    else if budget < 30750 then RouteKind.firstFails.plan counter account (budget-25750)
    else if budget < 35750 then RouteKind.secondFails.plan counter account (budget-25750)
    else RouteKind.writes.plan counter account (budget-25750)
  t.fixture q constructorEntry r

theorem progress (auth : (query).valid constructorEntry)
    (amount : counter < 2^128) (valid : account < 2^251) (paid : 10000 ≤ budget) :
    Metered.check query constructorEntry (result s counter account budget)
      (proposal caller owner s counter account budget) := by
  unfold proposal result
  split
  · exact Method.progress (meth := .initialize) (q := query) rfl (gate auth paid)
      (show 20 ≤ 4096 by decide) (show 2 < 2^64 by decide)
      (by change budget-10000 < 15750; omega)
  split
  · exact complete (stage := .firstFails) auth amount valid (by omega) rfl
      (by change budget-25750 < 5000; omega)
  split
  · exact complete (stage := .secondFails) auth amount valid (by omega) rfl
      (by change 5000 ≤ budget-25750 ∧ budget-25750 < 10000; omega)
  · exact complete (stage := .writes) auth amount valid (by omega) rfl
      (by change 10000 ≤ budget-25750; omega)

/-- Entry point with no assumption on the starting value of either slot. -/
theorem exact_constructor {table : List (Entry × MeteredABI.Signature)} {r : Receipt}
    (typed : MeteredABI.validate table) (rows : contract.entries = table.map Prod.fst)
    (auth : (query).valid constructorEntry)
    (amount : counter < 2^128) (valid : account < 2^251) (limit : Nat) :
    (∃ w, MeteredABI.accepts table {(query) with stepLimit := limit} constructorEntry r w) ↔
      10000 ≤ budget ∧ (result s counter account budget).steps ≤ limit ∧
        r = result s counter account budget := by
  refine exact_entry (q := query) (result := result s counter account budget)
    typed rows (progress auth amount valid) ?_ limit
  intro cap x w ok
  exact unique rfl rfl amount valid ok

#print axioms valid_iff
#print axioms complete
#print axioms progress
#print axioms exact_constructor
end MeteredCounter.Constructor
