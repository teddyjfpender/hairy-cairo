import MeteredCounterConstructorPlan

/-! The finite constructor plans really issue the specified storage
transcript. In particular, the second failed write has a checked private
error span and carries the submitted owner argument. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Constructor
set_option maxRecDepth 8192

variable {stage : RouteKind} {counter account g : Nat} {q : Request}
local notation "plan" => stage.plan counter account g
local notation "out" => stage.receipt q.before counter account g

theorem firstRequest {m : Store} (read : m.read = (plan).view q out)
    (amount : counter < 2^128) (small : g < 2^64) : WriteAt m 0 g key counter := by
  refine ⟨?_,?_,?_,?_,?_,small,by decide,amount.trans (by decide)⟩
  all_goals rw [read]; cases stage <;> rfl

private theorem nextRequest {m : Store} (read : m.read = (plan).view q out)
    (valid : account < 2^251) (small : g < 2^64) (entered : stage ≠ .firstFails) :
    WriteAt m 7 (g-5000) ownerKey account := by
  refine ⟨?_,?_,?_,?_,?_,(Nat.sub_le ..).trans_lt small,by decide,valid.trans (by decide)⟩
  all_goals rw [read]; cases stage <;> first | contradiction | rfl

private theorem both {m : Store} (read : m.read = (plan).view q out)
    (first : WriteAt m 0 g key counter) (entered : stage ≠ .firstFails)
    (paid : 5000 ≤ g) : record m q.ctx 0 = some (.write g key counter) := by
  apply first.issue paid
  all_goals rw [read]; cases stage <;> first | contradiction | rfl

private theorem oneVisit :
    visits contract.sites (((RouteKind.firstFails.plan counter account g).fixture q constructorEntry
      (RouteKind.firstFails.receipt q.before counter account g)).fixture) = [some (⟨1,2⟩,0)] := by rfl

private theorem twoVisits (entered : stage ≠ .firstFails) :
    visits contract.sites (((plan).fixture q constructorEntry out).fixture) =
      [some (⟨1,2⟩,0),some (⟨1,2⟩,7)] := by
  cases stage <;> first | contradiction | rfl

theorem issued (applies : stage.covers g) (amount : counter < 2^128)
    (valid : account < 2^251) (small : g < 2^64) :
    (plan).Issued q constructorEntry out := by
  intro m read
  have first := firstRequest read amount small
  have base : pointer m ⟨1,2⟩ = some ⟨3,0⟩ := by
    unfold pointer; rw [read]; cases stage <;> rfl
  by_cases low : stage = .firstFails
  · subst stage
    have recd : record m q.ctx 0 = some (.storageFailure g key (some counter)) := by
      apply first.reject applies
      · rw [read]; rfl
      · rw [read]; rfl
      · unfold span words pointer scalar; rw [read]; rfl
    rw [oneVisit]
    change Metered.issued m q.ctx 9 0 _ [.storageFailure g key (some counter)]
    simp [Metered.issued,base,recd,Op.size]
  have paid : 5000 ≤ g := by cases stage <;> simp [RouteKind.covers] at applies low <;> omega
  have recd := both read first low paid
  have next := nextRequest read valid small low
  rw [twoVisits low]
  cases stage with
  | firstFails => contradiction
  | secondFails =>
    change 5000 ≤ g ∧ g < 10000 at applies
    have denied : record m q.ctx 7 = some (.storageFailure (g-5000) ownerKey (some account)) := by
      apply next.reject (by omega)
      · rw [read]; rfl
      · rw [read]; rfl
      · unfold span words pointer scalar; rw [read]; rfl
    change Metered.issued m q.ctx 16 0 _ [.write g key counter,
      .storageFailure (g-5000) ownerKey (some account)]
    simp [Metered.issued,base,recd,denied,Op.size]
  | writes =>
    change 10000 ≤ g at applies
    have saved : record m q.ctx 7 = some (.write (g-5000) ownerKey account) := by
      apply next.issue (by omega)
      all_goals rw [read]; rfl
    change Metered.issued m q.ctx 14 0 _ [.write g key counter,.write (g-5000) ownerKey account]
    simp [Metered.issued,base,recd,saved,Op.size]

#print axioms firstRequest
#print axioms issued
end MeteredCounter.Constructor
