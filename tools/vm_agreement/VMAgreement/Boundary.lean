import CairoVM.Runner.Execute
import CairoVM.Hints.Relation
import VMAgreement.Differences

/-!
# Builtins, hints, and the ends of a run

The witnesses for the parts of the map in chapter 23 that are not about one step. The definitions of the
main build that they refer to need more of its sources than this package compiles, so `Window` restates
the third field of `Refine.RcSegment`.
-/

namespace VMAgreement.Boundary

open HairyCairoSpec
open CairoVM (Address MemoryView Value Store MachineState)
open CairoVM.Builtin (Allocation)
open CairoVM.Runner
open VMAgreement.Differences (β flat felt ptr)

/-! ## The range-check builtin -/

/-- The range rule of the main build on flat memory: `Refine.RcSegment.valid`. -/
def Window (mem : Casm.Memory) (start stop : Nat) : Prop :=
  ∀ a, start ≤ a → a < stop → ∀ v, mem a = some v → v.val < 2 ^ 128

/-- What the 128-bit range check of cairo-vm-lean demands of the used cells. -/
def Checked (m : MemoryView) (a : Allocation) : Prop :=
  ∀ i < a.usedCells, CairoVM.Builtin.RangeCheck.Accepts .standard (m (a.addr i))

/-- **An accepted range-check segment satisfies the range rule of the main build**, at any placement and
with any values in the unassigned cells. -/
theorem window_of_checked {γ : Bases} {m : MemoryView} {mem : Casm.Memory} (cover : Covers γ m mem)
    {a : Allocation} (ok : Checked m a) : Window mem (γ a.segment) (γ a.segment + a.usedCells) := by
  intro n lo hi v hv
  obtain ⟨x, cell, small⟩ := ok (n - γ a.segment) (by omega)
  have := cover _ _ cell
  rw [show loc γ (a.addr (n - γ a.segment)) = n by
    change γ a.segment + (n - γ a.segment) = n; omega, hv] at this
  cases this
  exact small

/-- The converse fails for an address in the segment. Flat, it is a small number. -/
theorem address_in_range : Window (flat [(⟨2, 0⟩, ptr 1 0)]) 21 22 ∧
    ¬ Checked (cells [(⟨2, 0⟩, ptr 1 0)]) ⟨2, 1, 1, none⟩ := by
  constructor
  · intro a lo hi v hv
    obtain rfl : a = 21 := by omega
    cases (show some (Felt.ofNat' 11) = some v from hv)
    decide
  · intro h
    obtain ⟨x, eq, -⟩ := h 0 (by decide)
    cases (show some (ptr 1 0) = some (.felt x) from eq)

/-- It also fails for a hole. Flat, a missing cell has no value to check. -/
theorem hole_in_range : Window (flat []) 21 22 ∧ ¬ Checked (cells []) ⟨2, 1, 1, none⟩ := by
  constructor
  · intro a _ _ v hv
    cases hv
  · intro h
    obtain ⟨x, eq, -⟩ := h 0 (by decide)
    cases eq

/-- The builtins of cairo-vm-lean. The main build has a rule for each of them in `EndToEnd`,
`V1.RcAir` or `Trust.Contracts`, except for `output`, `ecdsa` and `keccak`. -/
theorem builtins : CairoVM.Builtin.Registry.order = [.output, .pedersen, .rangeCheck, .ecdsa, .bitwise,
    .ecOp, .keccak, .poseidon, .rangeCheck96, .addMod, .mulMod] := rfl

/-- A Blake2s instruction needs addresses in both operands and at `ap`. `Casm.Blake.Holds` takes any
number there. -/
theorem blake_address {last : Bool} {m t : Store} {r : CairoVM.Registers}
    {o : CairoVM.Execution.Base.Operands} (h : CairoVM.Execution.Blake.BlockEffect last m t r o) :
    ∃ a b c : Address, o.op0 = .relocatable a ∧ o.op1 = .relocatable b ∧
      m.read r.apAddr = some (.relocatable c) :=
  let ⟨_, a, b, c, _, _, _, ha, hb, _, _, hc, _⟩ := h
  ⟨a, b, c, ha, hb, hc⟩

/-! ## Hints -/

/-- **A hint adds nothing to a run judged by its final memory.** A proposal is a list of writes, so a
step with a hint is an ordinary step from a memory with more cells. -/
theorem hint_free {cpu builtin : CairoVM.CpuTransition Store} {p : CairoVM.ExecutionProfile}
    {s t : MachineState Store} (h : CairoVM.Hints.WithHints cpu builtin p s t) :
    ∃ u : MachineState Store, u.regs = s.regs ∧ u.memory.read.Extends s.memory.read ∧ cpu p u t :=
  let ⟨_, u, given, step, _⟩ := h
  ⟨u, (CairoVM.Hints.supply_sound given).1, (CairoVM.Hints.supply_sound given).2.1, step⟩

/-! ## Start and end -/

/-- The entry stack of a run in execution mode: one pointer for each builtin, the saved `fp` and the
return address. The registers point behind it. -/
theorem entry_stack (q : Plan) (mode : q.config.mode = .execution) :
    let n := q.program.declared.length
    q.stack.take n = q.builtinStack ∧ q.stack[n]? = some (.relocatable ⟨2 + q.instances.length, 0⟩) ∧
      q.stack[n + 1]? = some (.relocatable q.endPC) ∧ q.stack.length = n + 2 ∧
      q.registers = ⟨⟨0, q.entry⟩, n + 2, n + 2⟩ := by
  have len : q.builtinStack.length = q.program.declared.length := by simp [Plan.builtinStack]
  simp [Plan.registers, Plan.stack, mode, ← len]

/-- **No arguments.** Every entry cell is an address or zero. A word of an invocation, as in
`EndToEnd.Arg.word`, has no place. -/
theorem no_arguments (q : Plan) (mode : q.config.mode = .execution) :
    ∀ v ∈ q.stack, v = .felt 0 ∨ ∃ a, v = .relocatable a := by
  obtain ⟨builtins, saved, back, len, -⟩ := entry_stack q mode
  intro v h
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem h
  have at_i := List.getElem?_eq_getElem lt
  rcases Nat.lt_trichotomy i q.program.declared.length with below | rfl | above
  · have mem : q.stack[i] ∈ q.builtinStack := by
      rw [← builtins]
      exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
    obtain ⟨n, -, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    cases q.baseFor n with
    | none => exact .inl rfl
    | some seg => exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, Option.some.inj (at_i.symm.trans saved)⟩
  · obtain rfl : i = q.program.declared.length + 1 := by omega
    exact .inr ⟨_, Option.some.inj (at_i.symm.trans back)⟩

/-- **The last `ret` always differs.** The saved `fp` of the entry frame is not in the execution segment,
so `Differences.foreign_frame` describes the last step of every run in execution mode. -/
theorem entry_frame_foreign (q : Plan) (mode : q.config.mode = .execution) :
    ∃ a : Address, q.stack[q.program.declared.length]? = some (.relocatable a) ∧ a.segment ≠ 1 := by
  refine ⟨_, (entry_stack q mode).2.1, ?_⟩
  change (2 + (q.instances.length : Int)) ≠ 1
  omega

/-- A program `ret` in execution mode without builtins. -/
def retProgram : CairoVM.Runner.Program :=
  { words := #[Felt.ofNat' (Casm.encode Differences.ret)], declared := [], main := some 0 }

/-- The complete run of `ret`: one step, `pc` at the end address, and `fp` at offset 0 of segment 1
although the saved frame is in segment 2. -/
def retRun : Option (CairoVM.Registers × Address) := do
  let q ← prepare { layout := .plain } retProgram
  let s ← q.startState.toOption
  let t ← (runUntil CairoVM.Execution.Deduction.step .base q.endPC 1 s).toOption
  return (t.regs, q.endPC)

#guard retRun == some (⟨⟨3, 0⟩, 2, 0⟩, ⟨3, 0⟩)

end VMAgreement.Boundary
