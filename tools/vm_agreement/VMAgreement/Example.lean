import VMAgreement.Needed

/-!
# A compiled program meets the conditions

The conditions of `realizable_iff` hold for a run of real compiler output. `additionWords` are the words of
`u8_overflowing_add`, for which the main build has an end-to-end certificate. The run here adds 3 and 4.
-/

namespace VMAgreement.Example

open HairyCairoSpec
open HairyCairoSpec.Casm.Segmented (TypedRun State broken home additionWords)
open CairoVM (Address Value Store)
open CairoVM.Execution
open CairoVM.Execution.Base (RegistersValid)
open VMAgreement.Conditions (flatAt covers_cells)
open VMAgreement.Differences (code stack felt ptr)

/-! ## Runs by evaluation -/

/-- A typed run through the given states. -/
def trail (on : Casm.OpcodeExtension → Bool) (β : Bases) (m : Casm.Segmented.Store) (mem : Casm.Memory)
    (target : Casm.Segmented.Pointer) (s : State) : List State → Bool
  | [] => s.pc = target
  | t :: ts => s.pc ≠ target && broken on m s t = [] &&
      (ordinary mem (s.flat β)).any (fun r => r.pc = t.pc.flat β ∧ r.ap = β 1 + t.ap) &&
      (home m s || t.pc = target) && trail on β m mem target t ts

theorem run_of_trail {on : Casm.OpcodeExtension → Bool} {β : Bases} {m : Casm.Segmented.Store}
    {mem : Casm.Memory} {target : Casm.Segmented.Pointer} {ts : List State} {s : State}
    (h : trail on β m mem target s ts = true) :
    TypedRun on β m mem target ts.length s (ts.getLastD s) := by
  induction ts generalizing s with
  | nil => exact .done (of_decide_eq_true h)
  | cons t ts ih =>
    simp only [trail, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
    obtain ⟨⟨⟨⟨more, typed⟩, r, step, pc, ap⟩, frame⟩, rest⟩ := h
    have flat := step_of_ordinary step
    obtain ⟨pc', ap', x⟩ := r
    subst pc ap
    have next := ih rest
    rw [show (t :: ts).getLastD s = ts.getLastD t by cases ts <;> rfl]
    exact .step more typed flat frame next

/-! ## The run -/

/-- Code at 1, the stack at 101, range-check cells at 201 and the return address at 301. -/
def δ : Bases := fun s => if s = 0 then 1 else if s = 1 then 101 else if s = 2 then 201 else 301

theorem fits : Fits δ := by
  constructor <;> intro s <;> dsimp only [δ] <;> split
  · omega
  · split
    · omega
    · split <;> omega
  · rw [PRIME_eq]; omega
  · rw [PRIME_eq]
    split
    · omega
    · split <;> omega

/-- The value in the range-check cell. -/
abbrev checked : Value := felt (Felt.ofNat' (7 + 2 ^ 128 - 256))

/-- The program, the frame of a caller at offset 1, the two arguments and the cells that the run writes. -/
def store : List (Address × Value) :=
  (additionWords.zipIdx.map fun (w, k) => (⟨0, k⟩, felt (Felt.ofInt w))) ++
    [stack 1 (ptr 2 0), stack 2 (felt 3), stack 3 (felt 4), stack 4 (ptr 1 1), stack 5 (ptr 3 0),
      stack 6 (felt 1), stack 7 checked, stack 8 (felt 7), stack 9 (ptr 2 1), stack 10 (felt 7),
      stack 11 (felt 0), (⟨2, 0⟩, checked)]

/-- The named states after each step. -/
def states : List State :=
  [⟨⟨0, 8⟩, 7, 6⟩, ⟨⟨0, 9⟩, 8, 6⟩, ⟨⟨0, 11⟩, 9, 6⟩, ⟨⟨0, 12⟩, 9, 6⟩, ⟨⟨0, 14⟩, 10, 6⟩, ⟨⟨0, 15⟩, 11, 6⟩,
    ⟨⟨0, 17⟩, 12, 6⟩, ⟨⟨3, 0⟩, 12, 1⟩]

/-- **The conditions hold for a compiled program.** cairo-vm-lean runs `u8_overflowing_add` on 3 and 4 in eight
steps, from the entry point to the return address, on a store with the compiled words. -/
theorem addition : ∃ m : Store, m.read = cells store ∧
    VMRun .base (flatAt δ store) 8 ⟨1, 107, 107⟩ ⟨301, 113, 102⟩ 301 δ m ⟨3, 0⟩ ⟨⟨0, 0⟩, 6, 6⟩ ⟨⟨3, 0⟩, 12, 1⟩ := by
  obtain ⟨m, eq⟩ := store_of store (by decide +kernel)
  have cover : Covers δ m.read (flatAt δ store) := by rw [eq]; exact covers_cells (by decide +kernel)
  have valid : RegistersValid ⟨⟨0, 0⟩, 6, 6⟩ := by decide
  have back : m.read ⟨1, 6 - 1⟩ = some (.relocatable ⟨3, 0⟩) := by rw [eq]; decide +kernel
  refine ⟨m, eq, fits, cover, rfl, rfl, rfl, valid, back, ⟨1, by rw [eq]; decide +kernel⟩, ?_⟩
  refine (run_exact fits cover valid back).mpr ?_
  rw [eq]
  exact run_of_trail (ts := states) (by decide +kernel)

/-- No other cell of this store has the flat address of the return address. This is the premise `apart` of
`Accepts.of_typed` in the main build, and `apart_needed` shows that it can fail. -/
theorem addition_apart {m : Store} (eq : m.read = cells store) (p : Casm.Segmented.Pointer)
    (c : Casm.Segmented.Cell) (h : view m.read p = some c) (same : p.flat δ = 301) : p = ⟨3, 0⟩ := by
  obtain ⟨v, read, -⟩ := Option.map_eq_some_iff.mp h
  rw [eq] at read
  exact absurd same ((by decide +kernel : ∀ q ∈ store, loc δ q.1 ≠ 301) _ (mem_of_lookup read))

/-- The interpreter of cairo-vm-lean completes this run, and leaves the sum 7 and the flag 0 on the stack. -/
theorem addition_executes : ∃ m m' : Store,
    CairoVM.Runner.runUntil Dispatch.step .base ⟨3, 0⟩ 8 ⟨⟨⟨0, 0⟩, 6, 6⟩, m⟩ = .ok ⟨⟨⟨3, 0⟩, 12, 1⟩, m'⟩ ∧
      m'.read ⟨1, 10⟩ = some (.felt 7) ∧ m'.read ⟨1, 11⟩ = some (.felt 0) := by
  obtain ⟨m, eq, run⟩ := addition
  obtain ⟨m', ok, same⟩ := interpreter_runs run.run (Nat.le_refl 8) (.refl _)
  exact ⟨m, m', ok, by rw [same, eq]; decide +kernel, by rw [same, eq]; decide +kernel⟩

/-! ## The premises of `Correct.named`

`Correct.named` in the main build carries a certificate over to a run of cairo-vm-lean. It needs more than `VMRun`:
the range rule, and a return address that no other named cell shares. -/

/-- The memory that holds the cells `xs`, and 0 elsewhere. -/
def total (β : Bases) (xs : List (Address × Value)) : Casm.Memory := fun a => some ((flatAt β xs a).getD 0)

theorem total_cells {β : Bases} {xs : List (Address × Value)}
    (h : ∀ p ∈ xs, flatAt β xs (loc β p.1) = some (val β p.2)) : Covers β (cells xs) (total β xs) :=
  fun p v read => by simp only [total, covers_cells h p v read, Option.getD_some]

/-- The value 7 - 256, which is not below `2 ^ 128`. -/
abbrev unchecked : Value := felt (Felt.ofInt (7 - 256))

/-- The cells of `store` before the first step, and what a prover writes who claims an overflow of 3 + 4. -/
def false_store : List (Address × Value) :=
  (additionWords.zipIdx.map fun (w, k) => (⟨0, k⟩, felt (Felt.ofInt w))) ++
    [stack 1 (ptr 2 0), stack 2 (felt 3), stack 3 (felt 4), stack 4 (ptr 1 1), stack 5 (ptr 3 0),
      stack 6 (felt 0), stack 7 (felt 7), stack 8 unchecked, stack 9 (ptr 2 1), stack 10 unchecked,
      stack 11 (felt 1), (⟨2, 0⟩, unchecked)]

/-- The named states after each step. -/
def false_states : List State :=
  [⟨⟨0, 2⟩, 7, 6⟩, ⟨⟨0, 3⟩, 8, 6⟩, ⟨⟨0, 5⟩, 9, 6⟩, ⟨⟨0, 6⟩, 9, 6⟩, ⟨⟨0, 18⟩, 9, 6⟩, ⟨⟨0, 20⟩, 10, 6⟩,
    ⟨⟨0, 21⟩, 11, 6⟩, ⟨⟨0, 23⟩, 12, 6⟩, ⟨⟨3, 0⟩, 12, 1⟩]

/-- **The range rule is needed.** cairo-vm-lean also runs the certified words on 3 and 4 to the result 7 - 256 with
the flag 1. Its step function does not check builtins. Every cell has a value, the code, the arguments and the
frame are loaded, and no other named cell shares the return address. Only the range-check cell is too large. So
a certificate does not cover every run of cairo-vm-lean. -/
theorem rule_needed : ∃ (m : Store) (mem : Casm.Memory),
    VMRun .base mem 9 ⟨1, 107, 107⟩ ⟨301, 113, 102⟩ 301 δ m ⟨3, 0⟩ ⟨⟨0, 0⟩, 6, 6⟩ ⟨⟨3, 0⟩, 12, 1⟩ ∧
    (∀ a, (mem a).isSome) ∧ (∀ p v, m.read p = some v → loc δ p = 301 → p = ⟨3, 0⟩) ∧
    (∀ q ∈ additionWords.zipIdx, mem (1 + q.2) = some (Felt.ofInt q.1)) ∧
    [mem 102, mem 103, mem 104, mem 105, mem 106] = [some 201, some 3, some 4, some 102, some 301] ∧
    mem 201 = some (Felt.ofInt (7 - 256)) ∧ ¬ (Felt.ofInt (7 - 256)).val < 2 ^ 128 ∧
    [mem 110, mem 111, mem 112] = [some 202, some (Felt.ofInt (7 - 256)), some 1] := by
  obtain ⟨m, eq⟩ := store_of false_store (by decide +kernel)
  have cover : Covers δ m.read (total δ false_store) := by rw [eq]; exact total_cells (by decide +kernel)
  have valid : RegistersValid ⟨⟨0, 0⟩, 6, 6⟩ := by decide
  have back : m.read ⟨1, 6 - 1⟩ = some (.relocatable ⟨3, 0⟩) := by rw [eq]; decide +kernel
  refine ⟨m, total δ false_store, ⟨fits, cover, rfl, rfl, rfl, valid, back, ⟨1, by rw [eq]; decide +kernel⟩, ?_⟩,
    fun _ => rfl, fun p v read same => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · refine (run_exact fits cover valid back).mpr ?_
    rw [eq]
    exact run_of_trail (ts := false_states) (by decide +kernel)
  · rw [eq] at read
    exact absurd same ((by decide +kernel : ∀ q ∈ false_store, loc δ q.1 ≠ 301) _ (mem_of_lookup read))

/-- Segment 2 starts at the address of the first instruction. -/
def ε : Bases := fun s => if s = 1 then 11 else 1

/-- **The unshared return address (`apart`) is needed.** The first instruction jumps to the return address, which is
the start of an empty segment and has the flat address of this instruction. cairo-vm-lean arrives after one step.
The flat run is already there before its first step, and `Accepts` allows no step from there. -/
theorem apart_needed : ∃ (m : Store) (mem : Casm.Memory) (b : Casm.Registers),
    VMRun .base mem 1 ⟨1, 16, 16⟩ b 1 ε m ⟨2, 0⟩ ⟨⟨0, 0⟩, 5, 5⟩ ⟨⟨2, 0⟩, 5, 5⟩ ∧ (∀ a, (mem a).isSome) ∧
      (regs ε ⟨⟨0, 0⟩, 5, 5⟩).pc = loc ε ⟨2, 0⟩ := by
  let xs := [code 0 (Casm.encode Needed.jump), stack 3 (ptr 1 1), stack 4 (ptr 2 0)]
  obtain ⟨m, eq⟩ := store_of xs (by decide)
  have place : Fits ε := by
    constructor <;> intro s <;> dsimp only [ε] <;> split
    · omega
    · omega
    · rw [PRIME_eq]; omega
    · rw [PRIME_eq]; omega
  have cover : Covers ε m.read (total ε xs) := by rw [eq]; exact total_cells (by decide +kernel)
  have valid : RegistersValid ⟨⟨0, 0⟩, 5, 5⟩ := by decide
  have back : m.read ⟨1, 5 - 1⟩ = some (.relocatable ⟨2, 0⟩) := by rw [eq]; decide +kernel
  refine ⟨m, total ε xs, _, ⟨place, cover, rfl, rfl, rfl, valid, back, ⟨1, by rw [eq]; decide +kernel⟩, ?_⟩,
    fun _ => rfl, rfl⟩
  refine (run_exact place cover valid back).mpr ?_
  rw [eq]
  exact run_of_trail (ts := [⟨⟨2, 0⟩, 5, 5⟩]) (by decide +kernel)

end VMAgreement.Example
