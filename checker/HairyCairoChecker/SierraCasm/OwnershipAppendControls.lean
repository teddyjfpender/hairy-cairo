import HairyCairoChecker.SierraCasm.OwnershipAppend
import HairyCairoChecker.SierraCasm.OwnershipComposed

/-! # Controls for the append check

The run of `Composed.run` is a real 21-step trace that satisfies `Heap.Valid`:
one array, appended to twice in a loop and once more in a callee.

* `demo_rights`: the check accepts rights for its code in which the loop's
  store is at a held end, with a join of the entry and the back edge.
* `demo_second_store`: `rights_trace` and `Holds.store` then prove that the
  store of the second iteration (step 8, cell 101) has append provenance and is
  the first access of its cell, so their premises hold together.
* `refuse_callee`: the callee's store is not at a held end, because a function
  entry may not claim a right. This is a limit of the analysis: the store is
  fresh in this run (`Composed.demo_call_fresh`).
* The other `refuse_*` theorems: a right claimed at an entry, a right claimed
  after a `call`, a stale end after a store, and a right without an
  allocation all fail `rightsOk`.
-/

namespace HairyCairoChecker.V1.Append

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Abstract HairyCairoSpec.Trust
open HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow HairyCairoChecker.V1.Write
open HairyCairoChecker.V1.Composed (run runImage run_valid loopAppend calleeAppend)

/-- The instruction table of the demo: `main` from 0, the callee from 17. -/
def runTable : Table :=
  (List.range Composed.demoCode.length).foldl (fun t j =>
    t.setIfInBounds (codeSize (Composed.demoCode.take j)) (Composed.demoCode[j]?.map (·, none)))
    (Array.replicate 24 none)

/-- The `ret` words. -/
def runRets (o : Nat) : Bool := o == 16 || o == 23

/-- One right, held in `[ap - i]` at distance `d` from its end. -/
def top (i : Int) (d : Nat) : AbsState := [[(⟨.ap, -i⟩, d)]]

/-- The rights of the demo: offset 4 is the loop head, reached from 3 and 10. -/
def runRights : Rights :=
  #[[], [], top 1 0, top 2 0, top 1 0, top 1 1, [], top 2 1, top 3 1, [], top 1 0]

/-- The loop's store. -/
def loopStore : Instr := ⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.ap, -1⟩ 0), false⟩

/-- The callee's store. -/
def calleeStore : Instr := ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref ⟨.fp, -3⟩ 0), false⟩

set_option maxRecDepth 8000 in
theorem run_flow : flowOk runImage runTable runRets [0, 17] = true := by decide

/-- **Acceptance.** The rights are an invariant, joined at the loop head, and
the loop's store is at a held end. -/
theorem demo_rights : rightsOk runTable run.sites [0, 17] runRights = true ∧
    storeOk runTable runRights 4 loopStore = true := by decide

/-- The entry frame is 30, and the callee's frame returns to offset 16. -/
theorem run_inv : ∀ j, j ≤ run.n → Inv run.mem run.base run.image runTable 30 (run.tr j) := by
  have fps : ∀ j, j < 22 → ((run.tr j).fp = 30 ∨ (run.tr j).fp = 43) ∧
      runTable.start (run.tr j).pc = true := by decide
  intro j hj
  obtain ⟨fp, st⟩ := fps j (Nat.lt_succ_of_le hj)
  have big := prime_big
  refine ⟨by omega, ?_, .inl ⟨(run.tr j).pc, (Nat.zero_add _).symm, st⟩⟩
  rcases fp with e | e <;> rw [e]
  · exact .entry
  · exact .call (r := 16) (g := 30) (by decide) ⟨16, by decide, by decide, by decide⟩ (by decide) .entry

/-- **Non-vacuity.** The store of the loop's second iteration is step 8. The
checked rights alone give its provenance and its freshness. -/
theorem demo_second_store : AppendProvenance run.allocs run.mem run.tr 8 101 1 ∧
    HeapFirst run.mem run.tr run.n run.layout 101 8 := by
  have held := rights_trace (F₀ := 30) run_valid run_flow demo_rights.1 (by unfold Loaded; decide)
    (by decide) (fun j hj ge => absurd ge (by
      have : ∀ j, j < 21 → ¬run.base + run.image.length ≤ (run.tr j).pc := by decide
      exact this j hj)) run_inv
    (fun j hj o ho pc => by
      have : ∀ j, j < 21 → runRets (run.tr j).pc = true → (run.tr j).fp ≠ 30 := by decide
      exact this j hj (by rw [pc]; exact (Nat.zero_add o).symm ▸ ho))
    (fun j hj => by
      have : ∀ j, j < 22 → (run.tr j).ap < 64 := by decide
      have := this j (Nat.lt_succ_of_le hj)
      omega)
    (e := 0) (by decide) rfl 8 (by decide) 4 rfl (by decide)
  obtain ⟨cell, hc, prov, first⟩ := held.store run_valid (ins := loopStore)
    ⟨by decide, by unfold Loaded; decide, by decide⟩ rfl rfl (by decide)
  have : loopStore.throughCell run.mem (run.tr 8) = some 101 := by decide
  rw [this] at hc
  cases hc
  exact ⟨prov, first⟩

/-- **A limit.** The callee's store has no held end. -/
theorem refuse_callee : storeOk runTable runRights 19 calleeStore = false := by decide

/-- **Negative control.** A function entry may not claim a right. -/
theorem refuse_entry : rightsOk runTable run.sites [0, 17]
    (runRights.set! 0 (top 1 0)) = false := by decide

/-- **Negative control.** A return site may not claim a right. -/
theorem refuse_return : rightsOk runTable run.sites [0, 17]
    (runRights ++ #[[], [], [], [], [], top 1 0]) = false := by decide

/-- **Negative control: stale end.** After the store at 4 the old end is gone. -/
theorem refuse_stale : rightsOk runTable run.sites [0, 17] (runRights.set! 5 (top 1 0)) = false := by
  decide

/-- **Negative control: no allocation.** Without the artifact's hint there is no right. -/
theorem refuse_unallocated : rightsOk runTable [] [0, 17] runRights = false := by decide

/-- **Negative control: a snapshot of the past.** A second store through the
pointer from before the first one is not at a held end. -/
theorem refuse_second_use : (next [] 0 loopStore (top 1 0)).any (atEnd ⟨.ap, -1⟩ 0) = false ∧
    (next [] 0 loopStore (top 1 0)).any (atEnd ⟨.ap, -1⟩ 1) = true := by decide

/-- **Negative control: unknown pointer.** A read through a pointer that is not
a held end gives the right up. -/
theorem refuse_unknown_read :
    next [] 0 ⟨.assertEq ⟨.ap, 0⟩ (.doubleDeref ⟨.fp, -5⟩ 0), true⟩ (top 1 0) = [] := by decide

end HairyCairoChecker.V1.Append
