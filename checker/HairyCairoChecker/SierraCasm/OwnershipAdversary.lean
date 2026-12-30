import HairyCairoChecker.SierraCasm.OwnershipComposed
import HairyCairoChecker.SierraCasm.OwnershipTrace
import HairyCairoSpec.Refine.WriteOnce

/-! # Accepted executions with a dishonest allocator

Each run below executes the 2.22.0 bytecode of a small Cairo program
(`conformance/dishonest-memory`) from entry to the final `ret`, in one memory
that satisfies `Casm.Step` at every step. A prover commits to that memory and
picks the values of the hints, so this is all the model lets a verifier
conclude from a proof. The kernel evaluates every step. The test
`tools/check_dishonest_memory.py` compiles the sources again, compares the
bytecode and the hint sites with the lists here, and passes the same memory
through the complete backend check, which accepts it.

| Run | Memory | Contracts | Returned values |
|-----|--------|-----------|-----------------|
| `twice`, shared | two arrays at one address | each holds alone (`shared_segments`, `shared_provenance`), never both (`shared_contracts`) | right (`shared_result`) |
| `twice`, framed | both arrays at the argument, in the caller's frame | `alloc.segments` fails for every layout (`framed_contract`) | right (`framed_result`) |
| `boxed` | a box inside another box, an array at the same cell | `alloc.segments` fails for every layout (`boxed_contract`) | right (`boxed_result`) |
| `dict` | a dictionary directly behind another | both hold (`dict_contracts`) | **wrong**: a new dictionary reads the other one's value (`dict_read`) |

So neither contract follows from an accepted execution. For `twice` no
returned value is lost with them, in any memory (`twice_reflect`), and the box
run returns the values of its source. The last run shows a value that is
lost, and that the contracts do not protect. The prover finalizes each
dictionary in the arena slot of the other one. The premise that excludes it is
the arena link (`Squash.Registered`) for the dictionary's own start, which this
run refutes (`dict_unregistered`). The link for some start is not enough: the
run satisfies it (`dict_registered_empty`), because the slot the prover chose is
empty. That each access belongs to its own slot is the open scope
`external_dictionary`. The check that the upstream executable
wrapper makes after `main` refutes the run too (`dict_unchained`).
-/

namespace HairyCairoChecker.V1.Adversary

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Alloc
open HairyCairoChecker.V1.Composed (traceB traceB_sound)

/-- Memory from address 0: an unused cell, the bytecode, and the data cells. -/
def image (code : List Int) (cells : List Nat) : Array Felt :=
  (0 :: (code.map Felt.ofInt ++ cells.map Felt.ofNat')).toArray

/-- The committed memory of a run. Cells beyond the image are zero. -/
def memory (code : List Int) (cells : List Nat) : Memory := Automatic.memoryAt (image code cells)

/-- The bytecode stays in place, whatever the cells behind it hold. -/
theorem memory_loaded (code : List Int) (cells : List Nat) : Loaded (memory code cells) 1 code := by
  intro i h
  simp [memory, Automatic.memoryAt, image, Nat.add_comm 1 i, List.getElem?_append_left, h]

/-! ## Two arrays -/

/-- The 2.22.0 bytecode of `aliased.cairo`. -/
def twiceCode : List Int :=
  [ 290341444919459839, 1, 4612108233039904765, 290341444919459839, 1, 4612108233039904765,
    5193354051357474816, 5198420613823037440, 1, 5193354047062507520, 5198420613822971904, 1,
    2345108766317314046 ]

/-- Both arrays at cell 64: every cell from 14 on. -/
def sharedCells : List Nat :=
  [ 7, 23, 23, 64, 64, 64, 65, 64, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7 ]

/-- Both arrays at cell 64: `pc`, `ap`, `fp` before each instruction, and after the last. -/
def sharedStates : List Registers :=
  [ ⟨1, 17, 17⟩, ⟨3, 18, 17⟩, ⟨4, 18, 17⟩, ⟨6, 19, 17⟩, ⟨7, 19, 17⟩, ⟨8, 20, 17⟩, ⟨10, 21, 17⟩,
    ⟨11, 22, 17⟩, ⟨13, 23, 17⟩, ⟨23, 23, 23⟩ ]

/-- Both arrays at the argument: every cell from 14 on. -/
def framedCells : List Nat :=
  [ 7, 23, 23, 14, 14, 14, 15, 14, 15 ]

/-- Both arrays at the argument: `pc`, `ap`, `fp` before each instruction, and after the last. -/
def framedStates : List Registers :=
  [ ⟨1, 17, 17⟩, ⟨3, 18, 17⟩, ⟨4, 18, 17⟩, ⟨6, 19, 17⟩, ⟨7, 19, 17⟩, ⟨8, 20, 17⟩, ⟨10, 21, 17⟩,
    ⟨11, 22, 17⟩, ⟨13, 23, 17⟩, ⟨23, 23, 23⟩ ]

/-! ## Every accepted execution of `twice` -/

/-- `twice` as instructions. -/
def twiceInstrs : List Instr :=
  [ arrayNewInstr, ⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.ap, -1⟩ 0), false⟩,
    arrayNewInstr, ⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.ap, -1⟩ 0), false⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -3⟩ (.imm 1)), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -3⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -4⟩ (.imm 1)), true⟩, ⟨.ret, false⟩ ]

theorem twice_words : wordsOf twiceInstrs = twiceCode := by decide

section Reflect

variable {m : Memory} {s t : Registers}

private theorem reserve (h : Step m s t) (hl : Loaded m s.pc arrayNewInstr.words) (ha : s.ap < 2^64) :
    t = ⟨s.pc + 2, s.ap + 1, s.fp⟩ := by
  obtain ⟨v, hv, hpc, hap, hfp⟩ := Instr.sem_of_step (by decide) hl h
  simp only [ResOperand.eval, Option.some.injEq] at hv
  subst hv
  rw [apAdd_small (by omega) (by omega) (by omega)] at hap
  cases t
  simp only [Registers.mk.injEq]
  exact ⟨hpc, by simp at hap; omega, hfp⟩

private theorem assert {a : CellRef} {r : ResOperand} {inc : Bool} (h : Step m s t)
    (hl : Loaded m s.pc (Instr.words ⟨.assertEq a r, inc⟩)) (hv : Instr.valid ⟨.assertEq a r, inc⟩ = true) :
    (∃ x, a.read m s = some x ∧ r.eval m s = some x) ∧
      t = ⟨s.pc + Instr.size ⟨.assertEq a r, inc⟩, s.ap + incApBy inc, s.fp⟩ := by
  obtain ⟨val, hpc, hap, hfp⟩ := Instr.sem_of_step hv hl h
  refine ⟨val, ?_⟩
  cases t
  simp only [Registers.mk.injEq]
  exact ⟨hpc, hap, hfp⟩

private theorem cell {r : CellRef} {j : Nat} (e : (s.base r.register : Int) + r.offset = j) :
    r.read m s = m j := by
  simp only [CellRef.read, CellRef.addr, addr_eq (show 0 ≤ (s.base r.register : Int) + r.offset by omega),
    Option.bind_some]
  congr 1
  omega

/-- **No accepted execution of `twice` returns a wrong value.** In every
memory, a run of the compiled code from its entry to its `ret` leaves two
arrays that each denote `[x]`, as the source says. The two hint values `p` and
`q` are arbitrary: they may be equal, or point into the code or the stack. -/
theorem twice_reflect {x : Felt} {tr : Nat → Registers} {base fp : Nat} (code : Loaded m base twiceCode)
    (start : tr 0 = ⟨base, fp, fp⟩) (low : 3 ≤ fp) (high : fp + 8 < 2^64) (arg : m (fp - 3) = some x)
    (run : Trace m 8 tr) : ∃ p q : Felt,
      m (fp + 2) = some p ∧ m (fp + 3) = some (p + 1) ∧ m (fp + 4) = some q ∧ m (fp + 5) = some (q + 1) ∧
      (tr 8).ap = fp + 6 ∧ WriteOnce.Holds m 1 p (p + 1) [[x]] ∧ WriteOnce.Holds m 1 q (q + 1) [[x]] := by
  rw [← twice_words] at code
  simp only [twiceInstrs, loaded_cons, Nat.add_assoc] at code
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, -⟩ := code
  have s1 := reserve (run 0 (by decide)) (by rw [start]; exact l0) (by rw [start]; show fp < _; omega)
  rw [start] at s1
  obtain ⟨⟨x1, a1, b1⟩, s2⟩ := assert (run 1 (by decide)) (by rw [s1]; exact l1) (by decide)
  rw [s1] at a1 b1 s2
  have s3 := reserve (run 2 (by decide)) (by rw [s2]; exact l2) (by rw [s2]; show fp + 1 + 0 < _; omega)
  rw [s2] at s3
  obtain ⟨⟨x3, a3, b3⟩, s4⟩ := assert (run 3 (by decide)) (by rw [s3]; exact l3) (by decide)
  rw [s3] at a3 b3 s4
  obtain ⟨⟨x4, a4, b4⟩, s5⟩ := assert (run 4 (by decide)) (by rw [s4]; exact l4) (by decide)
  rw [s4] at a4 b4 s5
  obtain ⟨⟨x5, a5, b5⟩, s6⟩ := assert (run 5 (by decide)) (by rw [s5]; exact l5) (by decide)
  rw [s5] at a5 b5 s6
  obtain ⟨⟨x6, a6, b6⟩, s7⟩ := assert (run 6 (by decide)) (by rw [s6]; exact l6) (by decide)
  rw [s6] at a6 b6 s7
  obtain ⟨⟨x7, a7, b7⟩, s8⟩ := assert (run 7 (by decide)) (by rw [s7]; exact l7) (by decide)
  rw [s7] at a7 b7 s8
  have ofOne : Felt.ofInt 1 = 1 := by decide
  -- Through the pointers `p = [fp]` and `q = [fp + 1]`.
  rw [cell (j := fp - 3) (by simp [Registers.base]; omega), arg] at a1 a3
  cases a1
  cases a3
  obtain ⟨p, hp, hx⟩ := Option.bind_eq_some_iff.mp b1
  obtain ⟨q, hq, hy⟩ := Option.bind_eq_some_iff.mp b3
  rw [cell (j := fp) (by simp [Registers.base]; omega)] at hp
  rw [cell (j := fp + 1) (by simp [Registers.base, incApBy]; omega)] at hq
  rw [addr_eq (by omega)] at hx hy
  -- The returned cells.
  rw [cell (j := fp + 2) (by simp [Registers.base, incApBy])] at a4
  rw [cell (j := fp + 3) (by simp [Registers.base, incApBy]; omega)] at a5
  rw [cell (j := fp + 4) (by simp [Registers.base, incApBy]; omega)] at a6
  rw [cell (j := fp + 5) (by simp [Registers.base, incApBy]; omega)] at a7
  simp only [ResOperand.eval, DerefOrImm.eval] at b4 b5 b6 b7
  rw [cell (j := fp) (by simp [Registers.base, incApBy]; omega), hp] at b4 b5
  rw [cell (j := fp + 1) (by simp [Registers.base, incApBy]; omega), hq] at b6 b7
  simp only [Option.bind_some, Option.map_some, Operation.apply, Option.some.injEq, ofOne] at b4 b5 b6 b7
  subst b4 b5 b6 b7
  have one : ∀ {r : Felt}, m ((r.val : Int) + 0).toNat = some x →
      WriteOnce.Holds m 1 r (r + 1) [[x]] := fun {r} h =>
    by
    have h : m r.val = some x := by simpa using h
    exact ⟨⟨by simp [Sierra.Heap.read, h], trivial⟩, rfl⟩
  exact ⟨p, q, a4, a5, a6, a7, by rw [s8]; rfl, one hx, one hy⟩

end Reflect

/-! ## Two executions of it -/

/-- The hints of `twice`: two `AllocSegment { dst: [ap + 0] }`. -/
def twiceSites : List AllocSite := [⟨0, ⟨.ap, 0⟩, none⟩, ⟨3, ⟨.ap, 0⟩, none⟩]

/-- The memory with both arrays at cell 64. -/
def sharedMemory : Memory := memory twiceCode sharedCells

/-- The memory with both arrays at cell 14, the argument. -/
def framedMemory : Memory := memory twiceCode framedCells

set_option maxRecDepth 8000 in
/-- **An accepted execution with two arrays at one address.** -/
theorem shared_run : Loaded sharedMemory 1 twiceCode ∧ Trace sharedMemory 9 (traceOf sharedStates) :=
  ⟨memory_loaded _ _, traceB_sound (by decide)⟩

/-- Both returned arrays are `[64, 65]`, and denote the list `[7]`, as the source says. -/
theorem shared_result :
    (stackRef 4).eval sharedMemory (traceOf sharedStates 8) = some [64, 65, 64, 65] ∧
      WriteOnce.Holds sharedMemory 1 64 65 [[7]] :=
  ⟨by decide, ⟨⟨by decide, trivial⟩, by decide⟩⟩

/-- Program `[1, 14)`, execution `[14, 64)`: heap from 64. -/
def sharedReloc : Relocation := ⟨1, 13, 50, [], []⟩

set_option maxRecDepth 8000 in
/-- `alloc.segments` alone admits the run: it lets the second array have an
empty segment at the address of the first. -/
theorem shared_segments : AllocatorContract sharedReloc 1 twiceCode twiceSites [] sharedMemory
    (traceOf sharedStates) 9 [⟨0, ⟨64, 65⟩⟩, ⟨2, ⟨64, 64⟩⟩] :=
  contractB_sound (by decide)

set_option maxRecDepth 8000 in
/-- Provenance alone admits the run too, if both arrays claim the shared cell. The listed
cells hold the pointers derived from each array. -/
theorem shared_provenance : SegmentProvenance 1 twiceSites sharedMemory (traceOf sharedStates) 9
    [⟨0, ⟨64, 65⟩⟩, ⟨2, ⟨64, 65⟩⟩] :=
  Prov.provB_sound (taints := [[17, 19, 20], [18, 21, 22]]) shared_run.2 (by decide)

/-- **The two contracts exclude it**, for every layout and every list of allocations. -/
theorem shared_contracts (R : Relocation) (makers : List Nat) (allocs : List Allocation) :
    ¬(AllocatorContract R 1 twiceCode twiceSites makers sharedMemory (traceOf sharedStates) 9 allocs ∧
      SegmentProvenance 1 twiceSites sharedMemory (traceOf sharedStates) 9 allocs) := by
  rintro ⟨seg, prov⟩
  -- The allocation at step `k`, and the store through its pointer one step later.
  have own : ∀ k site d, k + 1 < 9 → site ∈ twiceSites → site.size = none →
      (traceOf sharedStates k).pc = 1 + site.pc → site.dst.addr (traceOf sharedStates k) = some d →
      Executes sharedMemory (traceOf sharedStates) 9 (k + 1) ⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.ap, -1⟩ 0), false⟩ →
      (⟨.ap, -1⟩ : CellRef).addr (traceOf sharedStates (k + 1)) = some d →
      sharedMemory d = some 64 →
      ∃ i, ∃ h : i < allocs.length, allocs[i].step = k ∧ allocs[i].seg.has 64 = true := by
    intro k site d hk ms sz pc dst ex ptr val
    obtain ⟨a, ha, st, hit⟩ := seg.complete k (by omega) site ms pc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine ⟨i, hi, st, prov ex rfl ptr (.base ⟨hi, site, ms, sz, st.symm ▸ hit, st.symm ▸ dst⟩) ?_ hi⟩
    simp only [Instr.throughCell, Instr.through, ResOperand.through, CellRef.read, ptr,
      Option.bind_some, val]
    decide
  obtain ⟨i, hi, si, ci⟩ := own 0 ⟨0, ⟨.ap, 0⟩, none⟩ 17 (by decide) (by decide) rfl (by decide)
    (by decide) ⟨by decide, by unfold Loaded; decide, by decide⟩ (by decide) (by decide)
  obtain ⟨j, hj, sj, cj⟩ := own 2 ⟨3, ⟨.ap, 0⟩, none⟩ 18 (by decide) (by decide) rfl (by decide)
    (by decide) ⟨by decide, by unfold Loaded; decide, by decide⟩ (by decide) (by decide)
  have := seg.owner_unique hi hj ci cj
  subst this
  omega

set_option maxRecDepth 8000 in
/-- **An accepted execution with both arrays inside the caller's frame.** -/
theorem framed_run : Loaded framedMemory 1 twiceCode ∧ Trace framedMemory 9 (traceOf framedStates) :=
  ⟨memory_loaded _ _, traceB_sound (by decide)⟩

/-- Both returned arrays still denote the list `[7]`. -/
theorem framed_result :
    (stackRef 4).eval framedMemory (traceOf framedStates 8) = some [14, 15, 14, 15] ∧
      WriteOnce.Holds framedMemory 1 14 15 [[7]] :=
  ⟨by decide, ⟨⟨by decide, trivial⟩, by decide⟩⟩

/-- **No layout and no list of allocations satisfies `alloc.segments`.** The
arrays lie below the initial frame pointer. -/
theorem framed_contract (R : Relocation) (makers : List Nat) (allocs : List Allocation) :
    ¬AllocatorContract R 1 twiceCode twiceSites makers framedMemory (traceOf framedStates) 9 allocs := by
  intro h
  obtain ⟨v, hv, lo, _⟩ := h.alloc_above (k := 0) (by decide) (site := ⟨0, ⟨.ap, 0⟩, none⟩)
    (by decide) (by decide)
  have : (CellRef.read framedMemory (traceOf framedStates 0) ⟨.ap, 0⟩).map (·.val) = some 14 := by decide
  rw [this] at hv
  cases hv
  have fr : (traceOf framedStates 0).fp = 17 := by decide
  have := h.frame.2
  simp only [Relocation.layout, Relocation.floor] at lo
  omega

/-! ## Boxes -/

/-- The 2.22.0 bytecode of `boxed.cairo`. -/
def boxedCode : List Int :=
  [ 5191102247248822272, 5191102247248822272, 5188287510366683134, 4611826762358161406,
    5188568985343393789, 290341444919459839, 1, 4612108233039904765, 5193354047062507520,
    5193354047062507520, 5193354047062507520, 5198420613822971904, 1, 2345108766317314046 ]

/-- Boxes at 64 and 65, the array at 65: every cell from 15 on. -/
def boxedCells : List Nat :=
  [ 7, 27, 27, 7, 7, 64, 65, 65, 64, 65, 65, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7 ]

/-- Boxes at 64 and 65, the array at 65: `pc`, `ap`, `fp` before each instruction, and after the last. -/
def boxedStates : List Registers :=
  [ ⟨1, 18, 18⟩, ⟨2, 19, 18⟩, ⟨3, 20, 18⟩, ⟨4, 21, 18⟩, ⟨5, 21, 18⟩, ⟨6, 22, 18⟩, ⟨8, 23, 18⟩,
    ⟨9, 23, 18⟩, ⟨10, 24, 18⟩, ⟨11, 25, 18⟩, ⟨12, 26, 18⟩, ⟨14, 27, 18⟩, ⟨27, 27, 27⟩ ]

/-- The hints of `boxed`: chunks of two cells and one cell, then a segment. -/
def boxedSites : List AllocSite :=
  [⟨2, ⟨.ap, 0⟩, some 2⟩, ⟨4, ⟨.ap, 0⟩, some 1⟩, ⟨5, ⟨.ap, 0⟩, none⟩]

/-- The memory of the run. -/
def boxedMemory : Memory := memory boxedCode boxedCells

set_option maxRecDepth 8000 in
/-- **An accepted execution with a box inside another box.** -/
theorem boxed_run : Loaded boxedMemory 1 boxedCode ∧ Trace boxedMemory 12 (traceOf boxedStates) :=
  ⟨memory_loaded _ _, traceB_sound (by decide)⟩

/-- The returned boxes open to `(7, 7)` and `7`, and the array denotes `[7]`. -/
theorem boxed_result :
    (stackRef 4).eval boxedMemory (traceOf boxedStates 11) = some [64, 65, 65, 66] ∧
      Sierra.Heap.read boxedMemory 64 2 = some [7, 7] ∧ Sierra.Heap.read boxedMemory 65 1 = some [7] ∧
      WriteOnce.Holds boxedMemory 1 65 66 [[7]] :=
  ⟨by decide, by decide, by decide, ⟨⟨by decide, trivial⟩, by decide⟩⟩

/-- **No layout and no list of allocations satisfies `alloc.segments`.** The
two chunks have fixed sizes and share cell 65. -/
theorem boxed_contract (R : Relocation) (makers : List Nat) (allocs : List Allocation) :
    ¬AllocatorContract R 1 boxedCode boxedSites makers boxedMemory (traceOf boxedStates) 12 allocs := by
  intro h
  have at_step : ∀ k site z v, k < 12 → site ∈ boxedSites → (traceOf boxedStates k).pc = 1 + site.pc →
      site.size = some z → (CellRef.read boxedMemory (traceOf boxedStates k) site.dst).map (·.val) = some v →
      ∃ i, ∃ h : i < allocs.length, allocs[i].step = k ∧ allocs[i].seg = ⟨v, v + z⟩ := by
    intro k site z v hk ms pc sz val
    obtain ⟨a, ha, st, _, base, size⟩ := h.complete k hk site ms pc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [val] at base
    cases base
    refine ⟨i, hi, st, ?_⟩
    rw [← size z sz]
  obtain ⟨i, hi, si, ei⟩ := at_step 2 ⟨2, ⟨.ap, 0⟩, some 2⟩ 2 64 (by decide) (by decide) (by decide) rfl
    (by decide)
  obtain ⟨j, hj, sj, ej⟩ := at_step 4 ⟨4, ⟨.ap, 0⟩, some 1⟩ 1 65 (by decide) (by decide) (by decide) rfl
    (by decide)
  have := h.owner_unique hi hj (c := 65) (by rw [ei]; decide) (by rw [ej]; decide)
  subst this
  omega

/-! ## Dictionaries -/

/-- The 2.22.0 bytecode of `dicts.cairo`. -/
def dictCode : List Int :=
  [ 290341444919459839, 2, 5188850447434809344, 5188850451729776640, 5188850456024743936,
    4612389708016287741, 5198420613823102976, 1, 4612389712311255039, 4612389716606222334,
    5207427813077778432, 3, 5201798304953499648, 5188287510366617600, 4612108233039904764,
    4612108241629839357, 5188850460319711232, 5188850464614678528, 5188850468909645824,
    4612389720901189629, 5198420613823102976, 1, 4612389725196156927, 4612389729491124222,
    5207427813077778432, 3, 5201798304953499648, 5188287510366617600, 4612108233039904764,
    4612108237334872064, 4622241336496455681, 3, 4612671178698489856, 5191102230068953088,
    5198983563776262144, 6, 5191102238658887680, 5198420613822513152, 3, 1226245742482522112, 13,
    5193354038472572928, 5193354038472572928, 5193354038472572928, 5191102264428691456,
    1226245742482522112, 7, 5193354038472572928, 5193354038472572928, 5193354038472572928,
    5191102260133724160, 2345108766317314046, 5191102234363920384, 5191102242953854976,
    5191102238658887680, 5191102247248822272, 1226245742482522112, 4, 74168662805676031, 178,
    5189131922411651074, 5189131926706618371, 5189131931001585668, 5189131935296421888,
    5198702088800010243, 1, 5199546509435174912, 5188850464614678528, 5207990763031396352, 3,
    5202361254907379712, 4612108241629839364, 4612108237334872061, 4612671182993129474,
    4612671187288096771, 5198983563776917504, 1, 4612389716606353407, 5198983563776262144, 2,
    5188287510366486528, 5191102247248822272, 4626181973285634045, 1226245742482522112, 15,
    5201798304953827326, 5202079779930537985, 5207427813077975039, 3, 5207427813077909504, 4050,
    5193354029882638336, 5202361250611953664, 5198983563776393216, 3, 5193354025587671040,
    5193354016997736448, 2345108766317314046, 5200390917185372157, 290341444919459839, 3,
    146226256843603968, 6, 5191102238658887680, 5191102273018626048, 5191102273018626048,
    2345108766317314046, 5207709288054685696, 3, 722687009147027458, 7, 4612671182993063937,
    4622522811472904191, 1, 74168662805676031, 3, 4614641486355464191, 5191102242953854976,
    5198702088799944701, 1, 5191102264428691456, 5193354038472572928, 5191102273018626048,
    5191102268723658752, 1226245742482522112, 4, 5191102273018626048, 2345108766317314046,
    5188850460319514626, 5207427813078040578, 3, 5202361263496658948, 5188287518956814340,
    5198983563776065540, 1, 5188568985343459322, 5189131935296552954, 5188287514661584893,
    5188850464614809596, 4613515612218425339, 0, 145944781866893308, 15, 5188287510366617600,
    5198420613823168512, 1, 5207427813077909504, 3, 5201798304953434113, 5188287514661650426,
    5188287518956552192, 5188568985343262714, 4621959861519286271, 1, 145944781866893308, -11,
    5202079771340603385, 4611826758063128575, 5199546470780403710, 4612389716606353404,
    4626181977580601339, 146226256843603969, 7, 5198420613823037440, 1, 5198983563776393216, 3,
    2345108766317314046, 146226256843603965, 14, 5198983563776262144, 1, 5202079779930537984,
    4611826762357899263, 5198420613822906368, 2, 5191102225773985792, 5191102230068953088,
    5191102260133724160, 5191102264428691456, 74168662805676031, 50, 5199827984411820026,
    145944781866893311, 4, 4622804286449876991, 1, 5188287514661388288, 5188287518956290048,
    5207427813077909504, 3544607988759775765608368578435044694, 5201798304953630720,
    5188287523251060736, 5188287527545962496, 5207427813077909504,
    5316911983139663648412552867652567041, 5201798304953630720, 5201798304953499648,
    5210805499913207808, 722405534170316800, 12, 5207990763031003136, -1, 4621959861519745020, -1,
    5199827984411820026, 5198983563776655360, 1, 4634344751905013755, 74168662805676031, 15,
    722405534170316800, 10, 5207990763031396352, -1, 5198420613823168512, -1, 4625900502603431930,
    4634907701858172923, 74168662805676031, 5, 5191102260133724156, 5199827958642016256,
    4634907701858172923, 5198420613822054400, 5, 5191102225773985792, 5191102230068953088,
    5191102260133724160, 5191102264428691456, 5198983563776393216, 3, 5191102247248822272,
    1226245742482522112, -105, 2345108766317314046, 5193354038472572928, 5193354042767540224,
    5193354034177605632, 5193354038472572928, 5193354038472572928, 2345108766317314046 ]

/-- The first dictionary at 560, the second at 563: every cell from 243 on. -/
def dictCells : List Nat :=
  [ 500, 520, 1000000, 5, 42, 394, 394, 42, 566, 540, 0, 0, 1, 0, 540, 560, 540, 1, 0, 2, 3, 543,
    563, 500, 526, 1000000, 563, 250, 42, 500, 1000000, 526, 563, 272, 59, 1, 0, 540, 2, 0, 1, 0,
    3, 543, 1, 502, 563, 563, 278, 86, 0, 0, 0, 600, 502, 600, 600, 0, 0, 0, 0, 502, 1000000, 529,
    600, 600, 502, 529, 1000000, 600, 600, 502, 529, 1000000, 566, 250, 48, 502, 1000000, 529,
    566, 320, 59, 0, 6, 540, 2, 1, 1, 1, 0, 540, 2, 504, 560, 566, 326, 86, 6, 5, 0, 610, 2, 505,
    560, 565, 5, 2, 610, 0, 341, 127, 0, 0, 0, 0, 0, 0, 560, 42, 506, 0, 1, 3, 0, 563, 42, 507, 2,
    2, 508, 613, 610, 3, 3, 1, 4050, 508, 1004050, 532, 610, 613, 508, 532, 1004050, 610, 613,
    508, 532, 1004050, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 5, 0, 0, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 540, 0, 0, 540, 1, 0, 540, 2, 0, 540, 2, 1, 540, 2, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 560, 566, 1, 563, 563, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 42, 5, 42, 42, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 42 ]

/-- The first dictionary at 560, the second at 563: `pc`, `ap`, `fp` before each instruction, and after the last. -/
def dictStates : List Registers :=
  [ ⟨1, 250, 250⟩, ⟨3, 252, 250⟩, ⟨4, 253, 250⟩, ⟨5, 254, 250⟩, ⟨6, 255, 250⟩, ⟨7, 255, 250⟩,
    ⟨9, 256, 250⟩, ⟨10, 256, 250⟩, ⟨11, 256, 250⟩, ⟨13, 257, 250⟩, ⟨14, 258, 250⟩, ⟨15, 259, 250⟩,
    ⟨16, 259, 250⟩, ⟨17, 259, 250⟩, ⟨18, 260, 250⟩, ⟨19, 261, 250⟩, ⟨20, 262, 250⟩,
    ⟨21, 262, 250⟩, ⟨23, 263, 250⟩, ⟨24, 263, 250⟩, ⟨25, 263, 250⟩, ⟨27, 264, 250⟩,
    ⟨28, 265, 250⟩, ⟨29, 266, 250⟩, ⟨30, 266, 250⟩, ⟨31, 266, 250⟩, ⟨33, 266, 250⟩,
    ⟨34, 266, 250⟩, ⟨35, 267, 250⟩, ⟨37, 268, 250⟩, ⟨38, 269, 250⟩, ⟨40, 270, 250⟩,
    ⟨53, 272, 272⟩, ⟨54, 273, 272⟩, ⟨55, 274, 272⟩, ⟨56, 275, 272⟩, ⟨57, 276, 272⟩,
    ⟨61, 278, 278⟩, ⟨62, 279, 278⟩, ⟨63, 280, 278⟩, ⟨64, 281, 278⟩, ⟨65, 282, 278⟩,
    ⟨67, 283, 278⟩, ⟨68, 284, 278⟩, ⟨69, 285, 278⟩, ⟨71, 286, 278⟩, ⟨72, 287, 278⟩,
    ⟨73, 287, 278⟩, ⟨74, 287, 278⟩, ⟨75, 287, 278⟩, ⟨76, 287, 278⟩, ⟨78, 288, 278⟩,
    ⟨79, 288, 278⟩, ⟨81, 289, 278⟩, ⟨82, 290, 278⟩, ⟨83, 291, 278⟩, ⟨84, 291, 278⟩,
    ⟨99, 293, 293⟩, ⟨100, 294, 293⟩, ⟨102, 297, 293⟩, ⟨104, 297, 293⟩, ⟨105, 298, 293⟩,
    ⟨106, 299, 293⟩, ⟨107, 300, 293⟩, ⟨86, 300, 278⟩, ⟨87, 301, 278⟩, ⟨88, 302, 278⟩,
    ⟨90, 303, 278⟩, ⟨92, 304, 278⟩, ⟨93, 305, 278⟩, ⟨94, 306, 278⟩, ⟨96, 307, 278⟩,
    ⟨97, 308, 278⟩, ⟨98, 309, 278⟩, ⟨59, 309, 272⟩, ⟨237, 309, 272⟩, ⟨238, 310, 272⟩,
    ⟨239, 311, 272⟩, ⟨240, 312, 272⟩, ⟨241, 313, 272⟩, ⟨242, 314, 272⟩, ⟨42, 314, 250⟩,
    ⟨43, 315, 250⟩, ⟨44, 316, 250⟩, ⟨45, 317, 250⟩, ⟨46, 318, 250⟩, ⟨53, 320, 320⟩,
    ⟨54, 321, 320⟩, ⟨55, 322, 320⟩, ⟨56, 323, 320⟩, ⟨57, 324, 320⟩, ⟨61, 326, 326⟩,
    ⟨62, 327, 326⟩, ⟨63, 328, 326⟩, ⟨64, 329, 326⟩, ⟨65, 330, 326⟩, ⟨67, 331, 326⟩,
    ⟨68, 332, 326⟩, ⟨69, 333, 326⟩, ⟨71, 334, 326⟩, ⟨72, 335, 326⟩, ⟨73, 335, 326⟩,
    ⟨74, 335, 326⟩, ⟨75, 335, 326⟩, ⟨76, 335, 326⟩, ⟨78, 336, 326⟩, ⟨79, 336, 326⟩,
    ⟨81, 337, 326⟩, ⟨82, 338, 326⟩, ⟨83, 339, 326⟩, ⟨84, 339, 326⟩, ⟨99, 341, 341⟩,
    ⟨100, 342, 341⟩, ⟨102, 345, 341⟩, ⟨108, 345, 341⟩, ⟨110, 346, 341⟩, ⟨112, 347, 341⟩,
    ⟨113, 347, 341⟩, ⟨115, 347, 341⟩, ⟨118, 347, 341⟩, ⟨119, 348, 341⟩, ⟨121, 349, 341⟩,
    ⟨122, 350, 341⟩, ⟨123, 351, 341⟩, ⟨124, 352, 341⟩, ⟨125, 353, 341⟩, ⟨129, 355, 355⟩,
    ⟨130, 356, 355⟩, ⟨132, 357, 355⟩, ⟨133, 358, 355⟩, ⟨134, 359, 355⟩, ⟨136, 360, 355⟩,
    ⟨137, 361, 355⟩, ⟨138, 362, 355⟩, ⟨139, 363, 355⟩, ⟨140, 364, 355⟩, ⟨142, 364, 355⟩,
    ⟨144, 364, 355⟩, ⟨145, 365, 355⟩, ⟨147, 366, 355⟩, ⟨149, 367, 355⟩, ⟨150, 368, 355⟩,
    ⟨151, 369, 355⟩, ⟨152, 370, 355⟩, ⟨153, 371, 355⟩, ⟨155, 371, 355⟩, ⟨157, 371, 355⟩,
    ⟨158, 372, 355⟩, ⟨159, 372, 355⟩, ⟨160, 373, 355⟩, ⟨161, 373, 355⟩, ⟨162, 373, 355⟩,
    ⟨164, 373, 355⟩, ⟨166, 374, 355⟩, ⟨168, 375, 355⟩, ⟨127, 375, 341⟩, ⟨128, 376, 341⟩,
    ⟨86, 376, 326⟩, ⟨87, 377, 326⟩, ⟨88, 378, 326⟩, ⟨90, 379, 326⟩, ⟨92, 380, 326⟩,
    ⟨93, 381, 326⟩, ⟨94, 382, 326⟩, ⟨96, 383, 326⟩, ⟨97, 384, 326⟩, ⟨98, 385, 326⟩,
    ⟨59, 385, 320⟩, ⟨237, 385, 320⟩, ⟨238, 386, 320⟩, ⟨239, 387, 320⟩, ⟨240, 388, 320⟩,
    ⟨241, 389, 320⟩, ⟨242, 390, 320⟩, ⟨48, 390, 250⟩, ⟨49, 391, 250⟩, ⟨50, 392, 250⟩,
    ⟨51, 393, 250⟩, ⟨52, 394, 250⟩, ⟨394, 394, 394⟩ ]

/-- The two `felt252_dict_new` statements. -/
def dictMakers : List Nat := [2, 16]

/-- The squash's output segment: `AllocSegment { dst: [fp + 3] }`. -/
def dictSites : List AllocSite := [⟨101, ⟨.fp, 3⟩, none⟩]

/-- Program, execution, the range-check segment at 500, and the memory made
before the run: the arena at 517 and its table at 540. The heap starts at 560. -/
def dictReloc : Relocation := ⟨1, 242, 257, [17], [23, 20]⟩

/-- The dictionaries `[560, 563)` and `[563, 566)`, and the two outputs. -/
def dictAllocs : List Allocation :=
  [⟨1, ⟨560, 563⟩⟩, ⟨13, ⟨563, 566⟩⟩, ⟨59, ⟨600, 606⟩⟩, ⟨113, ⟨610, 616⟩⟩]

/-- The four allocations, the cells that each one holds, and the cells with a pointer from an output segment. -/
def dictWitness : Traced.Witness where
  reloc := dictReloc
  allocs := dictAllocs.toArray
  who c := dictAllocs.findIdx (·.seg.has c) + 1
  own c := if c ∈ [296, 298, 299, 307, 308, 312, 313] then 3
    else if c ∈ [344, 351, 374, 375, 383, 384, 388, 389] then 4 else 0

/-- The memory of the run. -/
def dictMemory : Memory := memory dictCode dictCells

-- Use separate kernel decisions to bound reduction memory. The next slice
-- starts at the final state of the previous slice, with the same memory.
private theorem dictFirst : Trace dictMemory 60 (traceOf dictStates) :=
  traceB_sound (by decide +kernel)

private theorem dictMiddle : Trace dictMemory 60 (fun k => traceOf dictStates (60 + k)) :=
  traceB_sound (by decide +kernel)

private theorem dictLast : Trace dictMemory 59 (fun k => traceOf dictStates (120 + k)) :=
  traceB_sound (by decide +kernel)

theorem dict_trace : Trace dictMemory 179 (traceOf dictStates) := by
  intro j hj
  by_cases first : j < 60
  · exact dictFirst j first
  by_cases middle : j < 120
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt first)
    exact dictMiddle k (by omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt middle)
    exact dictLast k (by omega)

/-- **A new dictionary reads another dictionary's value.** `dicts.cairo`
inserts `42` under the key `5` in one dictionary, reads the key `5` from a
second one that is new, squashes both and returns the value read. This run
returns 42. The source returns 0, and no history of a dictionary that starts
at the second one's start, 563, has this first record. -/
theorem dict_read : Loaded dictMemory 1 dictCode ∧ Trace dictMemory 179 (traceOf dictStates) ∧
    (paramCells 5).eval dictMemory (traceOf dictStates 0) = some [500, 520, 1000000, 5, 42] ∧
    (stackRef 1).eval dictMemory (traceOf dictStates 178) = some [42] ∧
    ¬∃ s, Sierra.Dictionary.History dictMemory 563 1 s := by
  refine ⟨memory_loaded _ _, dict_trace, by decide +kernel, by decide +kernel, ?_⟩
  have key : dictMemory 563 = some 5 := by decide +kernel
  have prev : dictMemory 564 = some 42 := by decide +kernel
  rintro ⟨s, h⟩
  cases h with
  | next first opened closed =>
    cases first
    have := opened.2
    simp only [Nat.zero_mul, Nat.add_zero] at this
    rw [show 563 + 1 = 564 from rfl, prev] at this
    exact absurd (Option.some.inj this) (by decide)

/-- **Both memory contracts hold in that run.** They do not protect dictionary values. -/
theorem dict_contracts :
    AllocatorContract dictReloc 1 dictCode dictSites dictMakers dictMemory (traceOf dictStates) 179 dictAllocs ∧
      SegmentProvenance 1 dictSites dictMemory (traceOf dictStates) 179 dictAllocs :=
  ⟨Traced.contractB_sound (W := dictWitness) dict_trace (by decide +kernel),
    Traced.provenanceB_sound (W := dictWitness) dict_trace (by decide +kernel)⟩

/-- **The arena link names the wrong dictionary.** The first dictionary starts at
560 and ends at 563. Its squash reads the slot index stored at 500, which is the
slot of the second dictionary, so the link (`Squash.Registered`) does not hold
for the start 560. -/
theorem dict_unregistered (rc arena : Felt) (r : rc = 500) (h : arena = 526) :
    dictMemory 540 = some 560 ∧ ¬Squash.Registered dictMemory rc arena 563 560 := by
  subst r h
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨info, count, closed, index, hi, _, _, _, _, _, hx, slot, _⟩
  have ei : dictMemory ((526 : Felt).val - 3) = some 540 := by decide +kernel
  have ex : dictMemory (500 : Felt).val = some 1 := by decide +kernel
  rw [ei] at hi
  rw [ex] at hx
  cases hi
  cases hx
  have here : dictMemory ((540 : Felt).val + (1 : Felt).val * 3) = some 563 := by decide +kernel
  rw [here] at slot
  exact absurd (Option.some.inj slot) (by decide)

/-- **`Squash.Registered` alone does not refuse the run.** It holds for the start
563, because the slot the prover chose is an empty segment, and an empty segment
may share its end. So the contract `runtime.dict_squash`, which states only that
some start is registered, does not tie a dictionary to its own arena entry. -/
theorem dict_registered_empty (rc arena : Felt) (r : rc = 500) (h : arena = 526) :
    Squash.Registered dictMemory rc arena 563 563 := by
  subst r h
  exact ⟨540, 2, 0, 1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ _ _ _ => .inr (.inr rfl)⟩

/-- **The wrapper's check refuses the run**: the second start is not one past
the end recorded in the first entry. The two starts are distinct, so distinct starts are not enough. -/
theorem dict_unchained : dictMemory 540 = some 560 ∧ dictMemory 541 = some 566 ∧ dictMemory 543 = some 563 ∧
    ∀ start stop : Nat → Nat, start 1 = 563 → stop 0 = 566 → ¬WriteOnce.Arena.Chained start stop 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun start stop s e h => ?_⟩
  have : start 1 = stop 0 + 1 := h 0 (by decide)
  omega

end HairyCairoChecker.V1.Adversary
