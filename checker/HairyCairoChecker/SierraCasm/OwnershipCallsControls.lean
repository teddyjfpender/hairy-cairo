import HairyCairoChecker.SierraCasm.OwnershipCallsSound
import HairyCairoChecker.SierraCasm.OwnershipEntry
import HairyCairoChecker.SierraCasm.OwnershipAppendControls

/-! # Controls for append rights across calls

Two real traces meet every premise of the theorem at once.

* `Composed.run` appends in a loop and then in a callee. `Append` refuses the
  callee's store (`Append.refuse_callee`). `demo_callee` proves it fresh.
* `push` is a recursive function that receives an owned array and a count from
  its caller, appends the count and calls itself. The run starts in it, with one element in
  the array, so it needs the caller's guarantee. `demo_entry` decides
  `EntryContract` for the run, and `demo_recursive` proves the stores of both activations fresh.

The refusals:

* `refuse_shared_entry`: the caller passes one array for two parameters. No
  choice of segments satisfies `EntryContract` for this run.
* `refuse_entry_claim`: the caller's guarantee is not implied. Without the
  parameter in the entry shape the first frame of `push` is refused.
* `refuse_unsupplied`: a call site without the right that the callee wants.
* `refuse_kept`: a caller that keeps the array it gave away.
* `refuse_dropped_claim`: a callee that stores without asking for the right.
* `refuse_unclean`: a callee that may read anywhere, with a caller that keeps a right.
* `refuse_two_wants`, `refuse_reuse`: for every claim and every frame, one
  right does not serve two owned parameters, and is gone after it was given.
-/

namespace HairyCairoChecker.V1.Calls

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Calls HairyCairoSpec.Trust
open HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow

/-- One right with its end `d` cells after the pointer in `c`. -/
def held (c : CellRef) (d : Nat) (up : Option Nat) : List Frame := [⟨[[(c, .at d)]], [], [], up⟩]

/-! ## A loop, then a callee -/

/-- The plan of `Composed.demoCode`: the callee at 17 wants the array and returns it. -/
def runPlan : Plan where
  frames := #[[⟨[], [], [], some 0⟩], [], held ⟨.fp, 0⟩ 0 (some 1), [⟨[[(⟨.fp, 1⟩, .at 0), (⟨.fp, 0⟩, .at 0)]], [], [], some 2⟩],
    held ⟨.ap, -1⟩ 0 none, held ⟨.ap, -1⟩ 1 none, [], held ⟨.ap, -2⟩ 1 none, held ⟨.ap, -3⟩ 1 none, [],
    held ⟨.ap, -1⟩ 0 none, [], held ⟨.ap, -1⟩ 0 none, held ⟨.ap, -2⟩ 0 none, held ⟨.ap, -1⟩ 0 none, [],
    held ⟨.ap, -1⟩ 0 none, held ⟨.fp, -3⟩ 0 (some 0), [], held ⟨.fp, -3⟩ 0 (some 1),
    held ⟨.fp, -3⟩ 1 (some 1), held ⟨.fp, -3⟩ 1 (some 2), [], held ⟨.fp, 2⟩ 0 (some 3)]
  owner := Array.replicate 17 0 ++ Array.replicate 7 17
  claims := (Array.replicate 24 none).set! 0 (some {posts := held ⟨.ap, -1⟩ 0 none})
    |>.set! 17 (some {wants := ⟨[[(⟨.fp, -3⟩, .at 0)]], []⟩, posts := held ⟨.ap, -1⟩ 0 (some 3)})

set_option maxRecDepth 8000 in
/-- **Acceptance.** The right crosses the call and comes back. -/
theorem demo_plan : flowsOk 24 Append.runTable Composed.run.sites runPlan = true ∧
    storeOk Append.runTable runPlan 19 Append.calleeStore = true := by decide

/-- The run, with an entry function that takes no pointer. -/
def runWorld : World := ⟨Composed.run, ⟨[], []⟩, []⟩

/-- The colors of `Composed.run`: the array's pointers, the stored return
address and the builtin-cost cell. -/
def runTint : Entry.Tint where
  reloc := Composed.runReloc
  allocs := #[⟨0, ⟨100, 104⟩⟩]
  lent := #[]
  color c := if c ∈ [30, 31, 32, 34, 35, 37, 38, 39, 40, 44, 45] then 2 else if c ∈ [25, 42] then 1 else 0

set_option maxRecDepth 8000 in
theorem run_entry : EntryContract Composed.runReloc 0 24 Composed.run.sites Composed.runMemory Composed.run.tr 21
    Composed.run.allocs ⟨[], []⟩ [] :=
  Entry.entryB_sound (T := runTint) Composed.run_valid.trace (by decide)

theorem run_world : runWorld.Valid :=
  ⟨Composed.run_valid.trace, Composed.run_valid.contract, run_entry, Composed.run_valid.plain⟩

/-- **Non-vacuity.** The callee's store, at step 17, is fresh. `Append.refuse_callee`
is the same store under the analysis without calls. -/
theorem demo_callee : ∃ cell, Append.calleeStore.throughCell Composed.run.mem (Composed.run.tr 17) = some cell ∧
    Fresh runWorld cell 17 := by
  have all := at_all (W := runWorld) (F₀ := 30) run_world Append.run_flow demo_plan.1
    (by unfold Loaded; decide) (by decide)
    (fun j hj ge => absurd ge (by
      have : ∀ j, j < 21 → ¬0 + Composed.runImage.length ≤ (Composed.run.tr j).pc := by decide
      exact this j hj))
    (fun j hj => by
      have : ∀ j, j < 22 → (Composed.run.tr j).fp < 64 := by decide
      have := this j (Nat.lt_succ_of_le hj)
      have := prime_big
      show (Composed.run.tr j).fp < PRIME
      omega)
    (fun j hj => by
      have : ∀ j, j < 22 → (Composed.run.tr j).ap < 64 := by decide
      have := this j (Nat.lt_succ_of_le hj)
      show (Composed.run.tr j).ap < 2 ^ 64
      omega)
    (fun j hj o ho pc => by
      have : ∀ j, j < 21 → Append.runRets (Composed.run.tr j).pc = true → (Composed.run.tr j).fp ≠ 30 := by decide
      exact this j hj (by
        have pc : (Composed.run.tr j).pc = 0 + o := pc
        rw [pc]; exact (Nat.zero_add o).symm ▸ ho))
    (at_entry (e := 0) run_world rfl (by decide) rfl (by decide))
  exact (all 17 (by decide)).store run_world (o := 19) (by decide) rfl
    ⟨by decide, by unfold Loaded; decide, by decide⟩ demo_plan.2

/-! ## A recursive function that receives its array -/

/-- The store of `push`: the count, at the end of the array. -/
def pushStore : Instr := ⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.fp, -4⟩ 0), false⟩

/-- `push(start, end, n)`: return the array if `n` is zero, else append `n` and recur on `n - 1`. -/
def pushCode : List Instr :=
  [ ⟨.jnz (.imm 5) ⟨.fp, -3⟩, false⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -5⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -4⟩), true⟩,
    ⟨.ret, false⟩,
    pushStore,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -5⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -4⟩ (.imm 1)), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -3⟩ (.imm (-1))), true⟩,
    ⟨.call (.imm (-11)) true, false⟩,
    ⟨.ret, false⟩ ]

/-- Its words. -/
def pushImage : List Int := wordsOf pushCode

/-- Its instruction table. -/
def pushTable : Table :=
  (List.range pushCode.length).foldl (fun t j =>
    t.setIfInBounds (codeSize (pushCode.take j)) (pushCode[j]?.map (·, none))) (Array.replicate 14 none)

/-- Its `ret` words. -/
def pushRets (o : Nat) : Bool := o == 4 || o == 13

/-- The memory of `push([9], 2)`: the caller's array is at 50, with one element. -/
def pushMemory : Memory := fun j =>
  if j < 14 then pushImage[j]?.map Felt.ofInt else
    [ (25, 50), (26, 51), (27, 2), (28, 0), (29, 0), (30, 50), (31, 52), (32, 1), (33, 30), (34, 13),
      (35, 50), (36, 53), (37, 0), (38, 35), (39, 13), (40, 50), (41, 53), (50, 9), (51, 2), (52, 1)
      ].lookup j

/-- Its states: three activations, up to the entry function's `ret`. -/
def pushStates : List Registers :=
  [ ⟨0, 30, 30⟩, ⟨5, 30, 30⟩, ⟨6, 30, 30⟩, ⟨7, 31, 30⟩, ⟨9, 32, 30⟩, ⟨11, 33, 30⟩, ⟨0, 35, 35⟩, ⟨5, 35, 35⟩,
    ⟨6, 35, 35⟩, ⟨7, 36, 35⟩, ⟨9, 37, 35⟩, ⟨11, 38, 35⟩, ⟨0, 40, 40⟩, ⟨2, 40, 40⟩, ⟨3, 41, 40⟩, ⟨4, 42, 40⟩,
    ⟨13, 42, 35⟩, ⟨13, 42, 30⟩ ]

/-- Program `[0, 24)`, execution `[24, 48)`, the caller's memory `[48, 54)`. -/
def pushReloc : Relocation := ⟨0, 24, 24, [], [6]⟩

/-- The signature: one array of one-word elements. The count is no pointer. -/
def pushShape : EntryShape := ⟨[⟨⟨.fp, -5⟩, ⟨.fp, -4⟩, 1⟩], []⟩

/-- The run with the caller's guarantee: the array's segment is `[50, 54)`. -/
def pushWorld : World :=
  ⟨⟨pushReloc, 0, pushImage, [], [], pushMemory, traceOf pushStates, 17, []⟩, pushShape, [⟨50, 54⟩]⟩

/-- The colors of the run. -/
def pushTint : Entry.Tint where
  reloc := pushReloc
  allocs := #[]
  lent := #[⟨50, 54⟩]
  color c := if c ∈ [25, 26, 30, 31, 35, 36, 40, 41] then 2 else if c ∈ [15, 34, 39] then 1 else 0

/-- The plan: `push` wants the array and returns it, `ap` unknown. -/
def pushPlan : Plan where
  frames := #[held ⟨.fp, -4⟩ 0 (some 0), [], held ⟨.fp, -4⟩ 0 (some 0), held ⟨.fp, -4⟩ 0 (some 1),
    held ⟨.fp, 1⟩ 0 (some 2), held ⟨.fp, -4⟩ 0 (some 0), held ⟨.fp, -4⟩ 1 (some 0),
    held ⟨.fp, -4⟩ 1 (some 1), [], held ⟨.fp, 1⟩ 0 (some 2), [], held ⟨.fp, 1⟩ 0 (some 3), [],
    held ⟨.ap, -1⟩ 0 none]
  owner := Array.replicate 14 0
  claims := (Array.replicate 14 none).set! 0
    (some {wants := ⟨[[(⟨.fp, -4⟩, .at 0)]], []⟩, posts := held ⟨.ap, -1⟩ 0 none})

theorem push_trace : Trace pushMemory 17 pushWorld.heap.tr := Composed.traceB_sound (by decide)

theorem push_flow : flowOk pushImage pushTable pushRets [0] = true := by decide

set_option maxRecDepth 8000 in
/-- **The caller's guarantee holds** for this run and these segments. -/
theorem demo_entry : EntryContract pushReloc 0 14 [] pushMemory pushWorld.heap.tr 17 [] pushShape [⟨50, 54⟩] :=
  Entry.entryB_sound (T := pushTint) push_trace (by decide)

theorem push_world : pushWorld.Valid :=
  ⟨push_trace, Alloc.contractB_sound (by decide), demo_entry, Composed.plainB_sound (H := pushWorld.heap) (by decide)⟩

set_option maxRecDepth 8000 in
/-- **Acceptance**, from the signature alone, with recursion. -/
theorem push_plan : flowsOk 14 pushTable [] pushPlan = true ∧
    arrives pushPlan 0 0 (shapeFrame pushShape) = true ∧ storeOk pushTable pushPlan 5 pushStore = true := by
  decide

/-- **Non-vacuity, with recursion.** The stores of the entry activation (step 1)
and of the recursive one (step 7) are fresh. -/
theorem demo_recursive : ∀ k ∈ [1, 7],
    ∃ cell, pushStore.throughCell pushMemory (pushWorld.heap.tr k) = some cell ∧ Fresh pushWorld cell k := by
  have all := at_all (W := pushWorld) (F₀ := 30) push_world push_flow push_plan.1
    (by unfold Loaded; decide) (by decide)
    (fun j hj ge => absurd ge (by
      have : ∀ j, j < 17 → ¬0 + pushImage.length ≤ (pushWorld.heap.tr j).pc := by decide
      exact this j hj))
    (fun j hj => by
      have : ∀ j, j < 18 → (pushWorld.heap.tr j).fp < 64 := by decide
      have := this j (Nat.lt_succ_of_le hj)
      have := prime_big
      omega)
    (fun j hj => by
      have : ∀ j, j < 18 → (pushWorld.heap.tr j).ap < 64 := by decide
      have := this j (Nat.lt_succ_of_le hj)
      omega)
    (fun j hj o ho pc => by
      have : ∀ j, j < 17 → pushRets (pushWorld.heap.tr j).pc = true → (pushWorld.heap.tr j).fp ≠ 30 := by decide
      exact this j hj (by
        have pc : (pushWorld.heap.tr j).pc = 0 + o := pc
        rw [pc]; exact (Nat.zero_add o).symm ▸ ho))
    (at_entry (e := 0) push_world rfl (by decide) rfl push_plan.2.1)
  intro k mk
  have : k < 17 ∧ (pushWorld.heap.tr k).pc = 5 := by
    revert k; decide
  exact (all k (Nat.le_of_lt this.1)).store push_world (o := 5) (by decide) (this.2.trans (by decide))
    ⟨this.1, by rw [this.2]; unfold Loaded; decide, by decide⟩ push_plan.2.2

/-! ## Refusals -/

/-- **An array passed twice by the caller.** With both parameters holding the
same pointers, no segments satisfy the contract. -/
theorem refuse_shared_entry (lent : List Segment) : ¬EntryContract pushReloc 0 14 [] pushMemory
    pushWorld.heap.tr 17 [] ⟨pushShape.arrays ++ pushShape.arrays, []⟩ lent :=
  have ex : Executes pushMemory pushWorld.heap.tr 17 1 pushStore :=
    ⟨by decide, by unfold Loaded; decide, by decide⟩
  EntryContract.not_of_shared (i := 0) (j := 1) (by decide) (by decide) (by decide) ex ex rfl rfl
    (s := 26) (s' := 26) (p := 26) (p' := 26) (c := 51) (by decide) (by decide) (by decide) (by decide)
    .source .source (by decide) (by decide)

/-- **The guarantee is not assumed silently.** If the entry shape does not list
the array, `push` may not start: its first frame wants a right. -/
theorem refuse_entry_claim : arrives pushPlan 0 0 (shapeFrame ⟨[], []⟩) = false := by decide

set_option maxRecDepth 8000 in
/-- **A call site that does not supply the right.** -/
theorem refuse_unsupplied :
    flowsOk 14 pushTable [] {pushPlan with frames := pushPlan.frames.set! 11 [⟨[], [], [], some 3⟩]} = false := by
  decide

set_option maxRecDepth 8000 in
/-- **An array used after it was given away.** The caller may not claim, after
the call, both the array that came back and its own old pointer. -/
theorem refuse_kept : flowsOk 14 pushTable [] {pushPlan with
    frames := pushPlan.frames.set! 13 [⟨[[(⟨.ap, -1⟩, .at 0)], [(⟨.fp, -4⟩, .at 1)]], [], [], none⟩]} = false := by decide

set_option maxRecDepth 8000 in
/-- **A callee that stores without asking.** Without the want in its claim, the
frames of the callee no longer follow from its call sites. -/
theorem refuse_dropped_claim : flowsOk 14 pushTable [] {pushPlan with
    claims := pushPlan.claims.set! 0 (some {posts := held ⟨.ap, -1⟩ 0 none})} = false := by decide

/-- **A callee that may read anywhere** takes every right of its caller with it. -/
theorem refuse_unclean {s k : Frame} {w : Wants} (h : s.give w false = some k) : k.rights = [] :=
  Frame.give_unclean h

/-- **One array for two owned parameters**: refused in every plan. -/
theorem refuse_two_wants {t : Table} {π : Plan} {x y back : Nat} {s : Frame} (one : s.rights.length = 1)
    (two : 2 ≤ (π.claim t y).wants.rights.length) : callOk t π x y back s = false := by
  simp only [callOk, Frame.give_refused (s := s) (w := (π.claim t y).wants) (by omega)]

/-- **A second use of an array that was given away**: refused in every plan. The
frame that is left supplies no other call and passes no store. -/
theorem refuse_reuse {s k : Frame} {w w' : Wants} {clean clean' : Bool} (one : s.rights.length = 1)
    (gave : s.give w clean = some k) (wants : 1 ≤ w.rights.length) (wants' : 1 ≤ w'.rights.length) :
    k.give w' clean' = none ∧ ∀ e, (k.rights.any fun r => r.contains e) = false := by
  have := Frame.give_count gave
  have nil : k.rights = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨Frame.give_refused (by rw [nil]; exact wants'), fun e => by simp [nil]⟩

end HairyCairoChecker.V1.Calls
