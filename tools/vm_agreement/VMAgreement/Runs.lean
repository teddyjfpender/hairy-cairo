import CairoVM.Refinement.Base
import VMAgreement.Steps

/-!
# Runs

`reaches_flat` lifts `step_flat` to the runs of cairo-vm-lean, with hints and builtin deduction. No condition on
the frames inside a run is needed: every `call` checks the saved frame pointer, and memory is written once. So
only a `ret` from the *first* frame can leave the execution segment. If the return address of that frame is the
end address, this `ret` is the last step. In execution mode it always is: `plan_flat` says this for any loop over the
steps, `runner_flat` for `Dispatch.runProgram`, and `Bridge` for the loop of this repository.

`bases` and `flatten` turn a layout of cairo-vm-lean into the placement and the flat memory of these theorems.
-/

namespace VMAgreement

open HairyCairoSpec
open CairoVM (Address MemoryView Store Value MachineState ExecutionProfile CpuTransition)
open CairoVM.Execution
open CairoVM.Runner (Reaches Plan)

variable {β : Bases}

/-! ## Rules that take steps of the dispatcher -/

/-- Each step of `rule` is a step of the dispatcher after some writes. `Dispatch.LegacyTransition` is the
dispatcher of cairo-vm 3.2.0, which executes every instruction that it decodes. -/
def Follows (rule : CpuTransition Store) : Prop :=
  ∀ ⦃p s t⦄, rule p s t → ∃ u : MachineState Store, u.regs = s.regs ∧
    u.memory.read.Extends s.memory.read ∧ Dispatch.LegacyTransition p u t

theorem follows_legacy : Follows Dispatch.LegacyTransition := fun _ _ _ h => ⟨_, rfl, .refl _, h⟩

/-- The dispatcher for cairo-vm 4.0.0 takes fewer steps, and all of them are steps of the older one. -/
theorem follows_dispatch : Follows Dispatch.Transition := fun _ _ _ h => ⟨_, rfl, .refl _, h.2⟩

theorem follows_deduction : Follows Deduction.Transition := by
  intro p s t h
  obtain ⟨-, same, -, -, w, i, -, -, word, valid, enc, stone, -⟩ := id h
  refine ⟨s, rfl, .refl _, i, CairoVM.Execution.Blake.fetch_of_fetched ⟨w, same.trans word, valid, enc⟩, ?_, ?_⟩
  · rw [stone]; rfl
  · rw [stone]; exact h

theorem follows_base : Follows Base.Transition := by
  intro p s t h
  have mem : t.memory = s.memory := h.2.1
  exact follows_deduction ⟨by rw [mem]; exact .refl _, by rw [mem], by rw [mem]; exact h⟩

theorem follows_hints {cpu builtin : CpuTransition Store} (h : Follows cpu) :
    Follows (CairoVM.Hints.WithHints cpu builtin) := by
  rintro p s t ⟨w, v, given, step, -⟩
  obtain ⟨u, same, le, step⟩ := h step
  obtain ⟨same', le', -⟩ := CairoVM.Hints.supply_sound given
  exact ⟨u, same.trans same', le.trans le', step⟩

theorem follows_registered (bindings : MachineState Store → List CairoVM.Builtin.Binding) :
    Follows (Dispatch.RegisteredTransition bindings) := by
  rintro p s t ⟨w, u, -, given, step⟩
  obtain ⟨same, le, -⟩ := CairoVM.Hints.supply_sound given
  exact ⟨u, same, le, step.2⟩

theorem step_extends {rule : CpuTransition Store} (follows : Follows rule) {p : ExecutionProfile}
    {s t : MachineState Store} (step : rule p s t) : t.memory.read.Extends s.memory.read :=
  let ⟨_, _, le, step⟩ := follows step
  (dispatch_extends step).trans le

theorem reaches_extends {rule : CpuTransition Store} (follows : Follows rule) {p : ExecutionProfile}
    {target : Address} {n : Nat} {s u : MachineState Store} (run : Reaches rule p target n s u) :
    u.memory.read.Extends s.memory.read := by
  induction run with
  | done => exact .refl _
  | next _ step _ ih => exact ih.trans (step_extends follows step)

/-! ## Frames -/

/-- `fp` was reached from `base` by calls, whose saved frame pointers are in `m`. -/
inductive Linked (m : MemoryView) (base : Nat) : Nat → Prop where
  | base : Linked m base base
  | call {f g : Nat} (saved : m ⟨1, g - 2⟩ = some (.relocatable ⟨1, f⟩)) (rest : Linked m base f) : Linked m base g

theorem Linked.mono {small big : MemoryView} (le : big.Extends small) {base fp : Nat}
    (h : Linked small base fp) : Linked big base fp := by
  induction h with
  | base => exact .base
  | call saved _ ih => exact .call (le saved) ih

/-- The frame pointer after the last step: the one of cairo-vm-lean, or, after a `ret` from the first frame, the
whole value that this frame saved. -/
def LastFrame (β : Bases) (m : MemoryView) (base fp x : Nat) : Prop :=
  x = loc β ⟨1, fp⟩ ∨ ∃ d, m ⟨1, base - 2⟩ = some d ∧ x = (val β d).val

/-- One step inside a run. Either the frame pointers agree and the new frame is linked to `base` too, or this was
a `ret` from `base` itself, to its return address. -/
theorem linked_step (fits : Fits β) {rule : CpuTransition Store} (follows : Follows rule)
    {p : ExecutionProfile} {s t : MachineState Store} (step : rule p s t) {mem : Casm.Memory}
    (cover : Covers β t.memory.read mem) {base : Nat} (linked : Linked s.memory.read base s.regs.fp)
    {target : Address} (back : s.memory.read ⟨1, base - 1⟩ = some (.relocatable target)) :
    ∃ x, Casm.Step mem (regs β s.regs) ⟨loc β t.regs.pc, loc β t.regs.apAddr, x⟩ ∧
      (x = loc β t.regs.fpAddr ∧ Linked t.memory.read base t.regs.fp ∨
        t.regs.pc = target ∧ LastFrame β t.memory.read base t.regs.fp x) := by
  obtain ⟨v, same, le, step⟩ := follows step
  have older := (dispatch_extends step).trans le
  obtain ⟨x, flat, frame⟩ := step_flat fits step cover
  rw [same] at flat frame
  have linked := linked.mono older
  refine ⟨x, flat, ?_⟩
  cases frame with
  | keep eq home => exact .inl ⟨home, eq ▸ linked⟩
  | call _ saved home => exact .inl ⟨home, .call saved linked⟩
  | ret d saved ret home offset =>
    generalize s.regs.fp = fp at linked saved ret
    cases linked with
    | base =>
      exact .inr ⟨Value.relocatable.inj (Option.some.inj (ret.symm.trans (older back))), .inr ⟨d, saved, home⟩⟩
    | call saved' rest =>
      obtain rfl := Option.some.inj (saved.symm.trans saved')
      refine .inl ⟨?_, offset _ rfl ▸ rest⟩
      rw [home, fits.loc_val (Store.valid_of_read saved).2.2.2, CairoVM.Registers.fpAddr, offset _ rfl]

section Lift

variable (fits : Fits β) {rule : CpuTransition Store} (follows : Follows rule) {p : ExecutionProfile}
  {target : Address} {n : Nat} {s u : MachineState Store} (run : Reaches rule p target n s u)
  {mem : Casm.Memory} (cover : Covers β u.memory.read mem) {base : Nat}
  (linked : Linked s.memory.read base s.regs.fp)
  (back : s.memory.read ⟨1, base - 1⟩ = some (.relocatable target))

include fits follows run cover linked back

/-- **A run of cairo-vm-lean is a run of `Casm`** with the same number of steps, on every flat memory that covers
its final store. The first frame `base` must return to the end address. -/
theorem reaches_flat : ∃ x, Casm.Run mem n (regs β s.regs) ⟨loc β u.regs.pc, loc β u.regs.apAddr, x⟩ ∧
    LastFrame β u.memory.read base u.regs.fp x := by
  induction run with
  | done => exact ⟨_, .refl _, .inl rfl⟩
  | next _ step rest ih =>
    obtain ⟨x, flat, ⟨rfl, linked'⟩ | ⟨stop, last⟩⟩ :=
      linked_step fits follows step (cover.mono (reaches_extends follows rest)) linked back
    · obtain ⟨y, tail, last⟩ := ih cover linked' (step_extends follows step back)
      exact ⟨y, .step flat tail, last⟩
    · cases rest with
      | next running => exact (running stop).elim
      | done => exact ⟨x, .step flat (.refl _), last⟩

/-- The flat run also stops at the first arrival, if no other assigned cell has the flat end address. -/
theorem first_arrival (apart : ∀ a v, u.memory.read a = some v → loc β a = loc β target → a = target) :
    ∀ k < n, ∀ t, Casm.Run mem k (regs β s.regs) t → t.pc ≠ loc β target := by
  induction run with
  | done => intro k lt; omega
  | next running step rest ih =>
    have newer := reaches_extends follows rest
    intro k lt y part
    cases part with
    | refl =>
      obtain ⟨v, same, -, step'⟩ := follows step
      obtain ⟨i, fetched, -⟩ := id step'
      obtain ⟨w, word, -⟩ := CairoVM.Execution.Blake.fetched_of_fetch fetched
      rw [same] at word
      exact fun eq => running (apart _ _ (newer (dispatch_extends step' word)) eq)
    | step first tail =>
      obtain ⟨x, flat, ⟨rfl, linked'⟩ | ⟨stop, -⟩⟩ := linked_step fits follows step (cover.mono newer) linked back
      · cases first.det flat
        exact ih cover linked' (step_extends follows step back) apart _ (by omega) y tail
      · cases rest with
        | next running => exact (running stop).elim
        | done => omega

end Lift

/-! ## The runner -/

/-- The two cells below the first frame in execution mode. -/
theorem entry_cells (q : Plan) (mode : q.config.mode = .execution) :
    2 ≤ q.registers.fp ∧
    ((⟨1, q.registers.fp - 2⟩, .relocatable ⟨2 + q.instances.length, 0⟩) : Address × Value) ∈ q.writes ∧
    ((⟨1, q.registers.fp - 1⟩, .relocatable q.endPC) : Address × Value) ∈ q.writes := by
  have fp : q.registers.fp = q.builtinStack.length + 2 := by simp [Plan.registers, Plan.stack, mode]
  have cell (i : Nat) (v : Value) (h : q.stack[i]? = some v) : ((⟨1, i⟩, v) : Address × Value) ∈ q.writes := by
    unfold Plan.writes Plan.segmentWords
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(v, i), ?_, rfl⟩))
    exact List.mem_zipIdx_iff_getElem?.mpr h
  rw [fp]
  exact ⟨by omega, cell _ _ (by simp [Plan.stack, mode]), cell _ _ (by simp [Plan.stack, mode])⟩

/-- What a completed run of plan `q` gives in `Casm`. The flat memory holds the program and the entry stack. A run
of `n` steps leads from the registers that the runner prepares to its end address, with the final `ap`. The last
`fp` is the one of cairo-vm-lean, or the base of the empty segment to which the first frame returns. -/
def FlatRun (β : Bases) (mem : Casm.Memory) (q : Plan) (n : Nat) (last : CairoVM.Registers) : Prop :=
  (∀ c ∈ q.writes, mem (loc β c.1) = some (val β c.2)) ∧ ∃ x,
    Casm.Run mem n (regs β q.registers) ⟨loc β q.endPC, loc β last.apAddr, x⟩ ∧
    (x = loc β last.fpAddr ∨ x = β (2 + q.instances.length))

/-- **A completed run in execution mode is a run of `Casm`**, for every rule that takes steps of the dispatcher. -/
theorem plan_flat (fits : Fits β) {rule : CpuTransition Store} (follows : Follows rule) {q : Plan}
    (mode : q.config.mode = .execution) {p : ExecutionProfile} {n : Nat} {s u : MachineState Store}
    (start : q.startState = .ok s) (run : Reaches rule p q.endPC n s u)
    {signatures : CairoVM.Builtin.Ecdsa.Registry} {opts : CairoVM.Runner.EndOptions} {base : Nat}
    (final : CairoVM.Runner.EndValid q u signatures opts base) {mem : Casm.Memory}
    (cover : Covers β u.memory.read mem) : FlatRun β mem q n u.regs := by
  obtain ⟨regs', image⟩ := Plan.initialize_exact start
  obtain ⟨-, saved, back⟩ := entry_cells q mode
  refine ⟨fun c h => cover _ _ (final.2.2.2.2.1 c h), ?_⟩
  obtain ⟨x, flat, last⟩ := reaches_flat fits follows run cover (base := q.registers.fp) (regs' ▸ .base)
    ((image _ _).mpr back)
  rw [regs', final.1] at flat
  refine ⟨x, flat, last.imp id ?_⟩
  rintro ⟨d, read, rfl⟩
  obtain rfl := Option.some.inj (read.symm.trans (final.2.2.2.2.1 _ saved))
  exact fits.loc_val (show 0 < 2 ^ 64 by decide)

/-- **Every successful `Dispatch.runProgram` in execution mode is a run of `Casm`**, with hints, builtin deduction
and all instructions. -/
theorem runner_flat (fits : Fits β) {q : Plan} (mode : q.config.mode = .execution) {p : ExecutionProfile}
    {fuel : Nat} {signatures : CairoVM.Builtin.Ecdsa.Registry} {opts : CairoVM.Runner.EndOptions}
    {propose : MachineState Store → CairoVM.Hints.Proposal} {result : CairoVM.Runner.Finished}
    (ok : Dispatch.runProgram q p fuel signatures opts propose = .ok result) {mem : Casm.Memory}
    (cover : Covers β result.state.memory.read mem) : ∃ n ≤ fuel, FlatRun β mem q n result.state.regs :=
  let ⟨_, n, start, le, run, final⟩ := Dispatch.runProgram_sound ok
  ⟨n, le, plan_flat fits (follows_hints (builtin := fun _ _ _ => True)
    (follows_registered fun _ => Dispatch.staticBindings q signatures)) mode start run final cover⟩

/-! ## Layouts of cairo-vm-lean -/

open CairoVM.Relocation (Layout)
open private start_le_of_lookup end_le_of_lookup Layout.table Layout.table_eq checkedWord val_of_checkedWord
  from CairoVM.Memory.Relocation

/-- The placement of a layout. Segments outside it go to address 1. -/
def bases (l : Layout) : Bases
  | .ofNat i => ((l.segment? i).map Prod.fst).getD 1
  | .negSucc _ => 1

theorem bases_eq {l : Layout} {i b w : Nat} (h : l.segment? i = some (b, w)) : bases l (.ofNat i) = b := by
  simp [bases, h]

theorem segment_bounds {l : Layout} {i b w : Nat} (h : l.segment? i = some (b, w)) : 0 < b ∧ b < 2 ^ 64 := by
  have row : (Layout.table l)[i]? = some (b, w) := h
  rw [Layout.table_eq l, List.getElem?_toArray] at row
  have low := start_le_of_lookup row
  have high := end_le_of_lookup row
  have limit := l.limit
  dsimp only at low high
  omega

/-- **Every layout satisfies the conditions on a placement.** -/
theorem bases_fits (l : Layout) : Fits (bases l) := by
  have both : ∀ s, 0 < bases l s ∧ bases l s ≤ 2 ^ 64 := by
    intro s
    cases s with
    | negSucc => exact ⟨Nat.one_pos, show 1 ≤ 2 ^ 64 by decide⟩
    | ofNat i =>
      cases h : l.segment? i with
      | none => simp [bases, h]
      | some r =>
        obtain ⟨b, w⟩ := r
        have := segment_bounds h
        rw [bases_eq h]
        omega
  refine ⟨fun s => (both s).1, fun s => ?_⟩
  have := (both s).2
  rw [PRIME_eq]
  omega

/-- The relocated memory. -/
def flatten (l : Layout) (m : Store) : Casm.Memory := fun n =>
  ((l.decodeCell (Felt.ofNat' n)).bind m.read).map (val (bases l))

/-- **The relocated memory covers the store** if every cell is inside its segment. -/
theorem flatten_covers {l : Layout} {m : Store}
    (inside : ∀ {a v}, m.read a = some v → CairoVM.Refinement.CellBound l a) :
    Covers (bases l) m.read (flatten l m) := by
  intro a v h
  obtain ⟨i, b, w, seg, row, lt⟩ := inside h
  obtain ⟨s, off⟩ := a
  cases seg
  have cell := (Layout.cell_of_lt row lt).1
  unfold flatten
  rw [show Felt.ofNat' (loc (bases l) ⟨.ofNat i, off⟩) = CairoVM.Felt.ofNat (b + off) by
    unfold loc; rw [bases_eq row]; rfl, l.decode_cell cell]
  exact congrArg (Option.map (val (bases l))) h

/-- `val` is the relocation of values in cairo-vm-lean, where that is defined. -/
theorem value_eq {l : Layout} {v : Value} {x : CairoVM.Felt} (h : l.value v = some x) : x = val (bases l) v := by
  cases v with
  | felt => exact (Option.some.inj h).symm
  | relocatable a =>
    obtain ⟨s, off⟩ := a
    cases s with
    | negSucc => cases h
    | ofNat i =>
      change ((l.segment? i).bind fun r => checkedWord (r.1 + off)) = some x at h
      cases row : l.segment? i with
      | none => rw [row] at h; cases h
      | some r =>
        obtain ⟨b, w⟩ := r
        rw [row] at h
        have eq := val_of_checkedWord h
        apply Fin.ext
        change x.val = (Felt.ofNat' (loc (bases l) ⟨.ofNat i, off⟩)).val
        rw [Felt.val_ofNat', loc, bases_eq row, ← eq]
        exact (Nat.mod_eq_of_lt x.isLt).symm

/-- `runner_flat` on the relocated memory, with all its conclusions. The one premise about the layout is a finite
check of cairo-vm-lean. -/
theorem runner_layout {l : Layout} {q : Plan} (mode : q.config.mode = .execution) {p : ExecutionProfile}
    {fuel : Nat} {signatures : CairoVM.Builtin.Ecdsa.Registry} {opts : CairoVM.Runner.EndOptions}
    {propose : MachineState Store → CairoVM.Hints.Proposal} {result : CairoVM.Runner.Finished}
    (ok : Dispatch.runProgram q p fuel signatures opts propose = .ok result)
    (inside : CairoVM.Refinement.memoryFits l result.state.memory = true) :
    ∃ n ≤ fuel, FlatRun (bases l) (flatten l result.state.memory) q n result.state.regs :=
  runner_flat (bases_fits l) mode ok (flatten_covers ((CairoVM.Refinement.memoryFits_iff ..).mp inside).cells)

end VMAgreement
