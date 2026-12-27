import VMAgreement.Boundary
import VMAgreement.Runs

/-!
# Each condition is needed

One counterexample for each premise of `step_flat`, `step_iff`, `reaches_flat`, `first_arrival` and
`flatten_covers`. In each of them all other premises hold. `Differences.final_memory` shows that the flat memory
must hold the cells written by the step itself.
-/

namespace VMAgreement.Conditions

open HairyCairoSpec
open HairyCairoSpec.Casm (encode)
open CairoVM (Address MemoryView Value Store MachineState)
open CairoVM.Execution
open CairoVM.Runner (Reaches)
open VMAgreement.Differences (here code stack felt ptr assign ret stone)

/-- The relocated cells at a placement, and nothing else. -/
def flatAt (γ : Bases) (xs : List (Address × Value)) : Casm.Memory :=
  fun n => (xs.map fun p => (loc γ p.1, val γ p.2)).lookup n

/-- A finite check that no two cells collide. -/
theorem covers_cells {γ : Bases} {xs : List (Address × Value)}
    (h : ∀ p ∈ xs, flatAt γ xs (loc γ p.1) = some (val γ p.2)) : Covers γ (cells xs) (flatAt γ xs) :=
  fun _ _ eq => h _ (mem_of_lookup eq)

theorem dispatch_of_steps {xs : List (Address × Value)} {m : Store} {r t : CairoVM.Registers}
    (given : m.read = cells xs) (h : StepsOn xs r t) : Dispatch.LegacyTransition .base ⟨r, m⟩ ⟨t, m⟩ := by
  have base : Base.Transition .base ⟨r, m⟩ ⟨t, m⟩ := (Base.step_ok_iff ..).mp (h m given)
  obtain ⟨-, -, w, i, -, -, word, valid, enc, stone, -⟩ := id base
  refine ⟨i, CairoVM.Execution.Blake.fetch_of_fetched ⟨w, word, valid, enc⟩, ?_, ?_⟩
  · rw [stone]; rfl
  · rw [stone]; exact ⟨.refl _, rfl, base⟩

/-- cairo-vm-lean steps from `here` to `t` on a store with the cells `xs`, the flat memory covers it, and `Casm`
does not even reach the same `pc` and `ap`. -/
def StepFails (γ : Bases) (xs : List (Address × Value)) (t : CairoVM.Registers) : Prop :=
  ∃ m : Store, m.read = cells xs ∧ Dispatch.LegacyTransition .base ⟨here, m⟩ ⟨t, m⟩ ∧
    Covers γ m.read (flatAt γ xs) ∧
    ¬ ∃ x, Casm.Step (flatAt γ xs) (regs γ here) ⟨loc γ t.pc, loc γ t.apAddr, x⟩

theorem step_fails {γ : Bases} {xs : List (Address × Value)} {t : CairoVM.Registers} {u : Casm.Registers}
    (stored : ∀ p ∈ xs, p.1.Valid64 ∧ p.2.Valid64 ∧ xs.lookup p.1 = some p.2)
    (there : StepsOn xs here t)
    (cover : ∀ p ∈ xs, flatAt γ xs (loc γ p.1) = some (val γ p.2))
    (step : Casm.Step (flatAt γ xs) (regs γ here) u) (ne : loc γ t.pc ≠ u.pc) : StepFails γ xs t := by
  obtain ⟨m, eq⟩ := store_of xs stored
  refine ⟨m, eq, dispatch_of_steps eq there, by rw [eq]; exact covers_cells cover, ?_⟩
  rintro ⟨x, other⟩
  exact ne (congrArg Casm.Registers.pc (other.det step))

/-! ## The placement -/

/-- Segment 2 starts at address 0. -/
def zeroBase : Bases := fun s => if s = 0 then 1 else if s = 1 then 11 else 0

/-- **`Fits.positive`.** A conditional jump on the address with flat value 0. cairo-vm-lean jumps, `Casm` does not. -/
theorem zero_start : (∀ s, zeroBase s + 2 ^ 64 ≤ PRIME) ∧ StepFails zeroBase
    [code 0 (encode { assign with opcode := .nop, res := .unconstrained, pcUpdate := .jnz }),
      stack 4 (felt 3), stack 5 (ptr 2 0)] ⟨⟨0, 3⟩, 5, 5⟩ := by
  refine ⟨fun s => ?_, step_fails (u := ⟨2, 16, 16⟩) (by decide) (by eval_step) (by decide)
    (stone { assign with opcode := .nop, res := .unconstrained, pcUpdate := .jnz } 0 3 3 16 15 15
      (by decide) (by decide) (by decide)) (by decide)⟩
  unfold zeroBase
  rw [PRIME_eq]
  split
  · omega
  · split <;> omega

/-- Segment 2 starts above the prime. -/
def wrapBase : Bases := fun s => if s = 0 then 1 else if s = 1 then 11 else PRIME + 5

/-- **`Fits.small`.** A jump to an address above the prime. The stored value has wrapped around. -/
theorem wrapped_address : (∀ s, 0 < wrapBase s) ∧ StepFails wrapBase
    [code 0 (encode { assign with opcode := .nop, pcUpdate := .jump }), stack 4 (ptr 2 0), stack 5 (felt 0)]
    ⟨⟨2, 0⟩, 5, 5⟩ := by
  refine ⟨fun s => ?_, step_fails (u := ⟨5, 16, 16⟩) (by decide) (by eval_step) (by decide)
    (stone { assign with opcode := .nop, pcUpdate := .jump } 0 5 5 16 15 15
      (by decide) (by decide) (by decide)) (by decide)⟩
  unfold wrapBase
  split
  · omega
  · split <;> omega

/-- **`Covers`.** Segments that overlap have no common flat memory, although the placement `Fits`. -/
theorem overlap : Fits (fun _ => 1) ∧ ∃ m : Store, m.read = cells [(⟨1, 0⟩, felt 1), (⟨2, 0⟩, felt 2)] ∧
    ¬ ∃ mem, Covers (fun _ => 1) m.read mem := by
  refine ⟨⟨fun _ => Nat.one_pos, fun _ => by rw [PRIME_eq]; omega⟩, ?_⟩
  obtain ⟨m, eq⟩ := store_of [(⟨1, 0⟩, felt 1), (⟨2, 0⟩, felt 2)] (by decide)
  refine ⟨m, eq, ?_⟩
  rintro ⟨mem, cover⟩
  rw [eq] at cover
  have one := cover ⟨1, 0⟩ (felt 1) rfl
  have two := cover ⟨2, 0⟩ (felt 2) rfl
  exact absurd (Option.some.inj (one.symm.trans two)) (by decide)

/-! ## Frames -/

/-- Segments at 1, 11 and 21. This placement satisfies `Fits`, so the frame alone is at fault below. -/
abbrev γ : Bases := fun s => if s = 0 then 1 else if s = 1 then 11 else 21

theorem fits : Fits γ := by
  constructor <;> intro s <;> dsimp only [γ] <;> split
  · omega
  · split <;> omega
  · rw [PRIME_eq]; omega
  · rw [PRIME_eq]; split <;> omega

/-- **`Returns`.** A `ret` whose saved frame pointer is in segment 2. `pc` and `ap` agree, as `step_flat` says, and
`fp` does not. -/
theorem foreign_return : ∃ m : Store, ∃ t : CairoVM.Registers,
    Dispatch.LegacyTransition .base ⟨here, m⟩ ⟨t, m⟩ ∧ ∃ mem, Covers γ m.read mem ∧
      ¬ Casm.Step mem (regs γ here) (regs γ t) := by
  obtain ⟨m, eq⟩ := store_of [code 0 (encode ret), stack 3 (ptr 2 0), stack 4 (ptr 0 7)] (by decide)
  refine ⟨m, ⟨⟨0, 7⟩, 5, 0⟩, dispatch_of_steps eq (by eval_step), _, by rw [eq]; exact covers_cells (by decide), ?_⟩
  intro other
  exact absurd (other.det (stone (t := ⟨8, 16, 21⟩) ret 21 8 8 14 15 15 (by decide) (by decide) (by decide)))
    (by decide)

/-- A `ret` from the first frame to address 7, which is not the end, and there a jump to `[fp - 1]`. The two
machines read `fp` in different segments. -/
def onward : List (Address × Value) :=
  [code 0 (encode ret), code 7 (encode { assign with opcode := .nop, pcUpdate := .jump }),
    stack 3 (ptr 2 4), stack 4 (ptr 0 7), stack 5 (felt 0), (⟨2, 3⟩, ptr 0 2)]

/-- **The return address of `reaches_flat`.** The run has two steps in both machines and ends at different places. -/
theorem wrong_return : ∃ m : Store, ∃ u : MachineState Store,
    Reaches Dispatch.LegacyTransition .base ⟨2, 4⟩ 2 ⟨here, m⟩ u ∧ ∃ mem, Covers γ u.memory.read mem ∧
      ¬ ∃ x, Casm.Run mem 2 (regs γ here) ⟨loc γ u.regs.pc, loc γ u.regs.apAddr, x⟩ := by
  obtain ⟨m, eq⟩ := store_of onward (by decide)
  refine ⟨m, ⟨⟨⟨2, 4⟩, 5, 4⟩, m⟩, .next (t := ⟨⟨⟨0, 7⟩, 5, 4⟩, m⟩) (show (⟨0, 0⟩ : Address) ≠ ⟨2, 4⟩ by decide)
    (dispatch_of_steps eq (by eval_step)) (.next (show (⟨0, 7⟩ : Address) ≠ ⟨2, 4⟩ by decide)
      (dispatch_of_steps eq (by eval_step)) (.done rfl)),
    flatAt γ onward, by rw [eq]; exact covers_cells (by decide), ?_⟩
  rintro ⟨x, run⟩
  have first : Casm.Step (flatAt γ onward) (regs γ here) ⟨8, 16, 25⟩ :=
    stone ret 25 8 8 14 15 15 (by decide) (by decide) (by decide)
  have second : Casm.Step (flatAt γ onward) ⟨8, 16, 25⟩ ⟨3, 16, 25⟩ :=
    stone { assign with opcode := .nop, pcUpdate := .jump } 0 3 3 16 24 24 (by decide) (by decide) (by decide)
  exact absurd (congrArg Casm.Registers.pc (run.det (.step first (.step second (.refl _)))))
    (show loc γ ⟨2, 4⟩ ≠ 3 by decide)

/-- **`apart` of `first_arrival`.** The end address is the start of an empty segment, at the flat address of the
first instruction. The flat run is already there before its first step. -/
theorem early_arrival : ∃ m : Store, ∃ u : MachineState Store, ∃ δ : Bases, Fits δ ∧
    Reaches Dispatch.LegacyTransition .base ⟨2, 0⟩ 1 ⟨here, m⟩ u ∧ (∃ mem, Covers δ u.memory.read mem) ∧
      (regs δ here).pc = loc δ ⟨2, 0⟩ := by
  obtain ⟨m, eq⟩ := store_of [code 0 (encode { assign with opcode := .nop, pcUpdate := .jump }),
    stack 4 (ptr 2 0), stack 5 (felt 0)] (by decide)
  refine ⟨m, ⟨⟨⟨2, 0⟩, 5, 5⟩, m⟩, fun s => if s = 1 then 11 else 1, ?_,
    .next (show (⟨0, 0⟩ : Address) ≠ ⟨2, 0⟩ by decide) (dispatch_of_steps eq (by eval_step)) (.done rfl),
    ⟨_, by rw [eq]; exact covers_cells (by decide)⟩, by decide⟩
  constructor <;> intro s <;> dsimp only <;> split
  · omega
  · omega
  · rw [PRIME_eq]; omega
  · rw [PRIME_eq]; omega

/-- **`CellBound` of `flatten_covers`.** A layout that is too short loses a cell. -/
theorem short_layout : ∃ l, CairoVM.Relocation.Layout.fromSizes [0, 1] = .ok l ∧ ∃ m : Store,
    ¬ Covers (bases l) m.read (flatten l m) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨m, eq⟩ := store_of [(⟨1, 1⟩, felt 1)] (by decide)
  refine ⟨m, fun cover => ?_⟩
  have read := cover ⟨1, 1⟩ (felt 1) (by rw [eq]; rfl)
  unfold flatten at read
  rw [CairoVM.Relocation.Layout.decodeCell_eq_linear] at read
  exact Option.noConfusion (show none = some (Felt.ofNat' 1) from read)

/-! ## The premises can hold -/

/-- `call rel 3; ret; ret`, where the call goes to the last `ret`. -/
def callProgram : CairoVM.Runner.Program :=
  { words := #[Felt.ofNat' (encode Differences.callRel), 3, Felt.ofNat' (encode ret), Felt.ofNat' (encode ret)],
    declared := [], main := some 0 }

/-- A complete run with a `call`, both kinds of `ret`, and two deduced cells. Its store is inside a layout, so
`runner_layout` applies. The second value is the number of steps that it needs. -/
def callRun : Option (Bool × CairoVM.Registers) := do
  let q ← CairoVM.Runner.prepare { layout := .plain } callProgram
  let f ← (Dispatch.runProgram q .base 3 {} {}).toOption
  let l ← (CairoVM.Relocation.Layout.fromSizes [4, 4, 0, 0]).toOption
  return (CairoVM.Refinement.memoryFits l f.state.memory, f.state.regs)

#guard callRun == some (true, ⟨⟨3, 0⟩, 4, 0⟩)

end VMAgreement.Conditions
