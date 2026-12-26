import CairoVM.Refinement.Base
import HairyCairoSpec.Casm.SegmentedRun
import VMAgreement.ExactStep
import VMAgreement.Runs

/-!
# The exact difference between whole runs

`run_exact` and `realizable_iff` are two-sided. A run of cairo-vm-lean (`Dispatch.Transition`, for cairo-vm 4.0.0)
exists if and only if a run of `Casm.Step` exists whose states and cells have names and whose steps are typed. The
memory, the registers and the number of steps are the same.

All cells are assigned from the start here, as in the memory of a proof. `replay` shows that this loses no run:
hints, builtin deduction and deduced operands only write cells of the final store.
-/

namespace VMAgreement

open HairyCairoSpec
open HairyCairoSpec.Casm.Segmented (TypedRun Framed Realizes Realizable)
open CairoVM (Address MemoryView Store Value DecodedInstruction MachineState ExecutionProfile CpuTransition)
open CairoVM.Execution
open CairoVM.Execution.Base (RegistersValid OperandsIn)
open CairoVM.Runner (Reaches runUntil)

variable {β : Bases}

/-! ## Cells written during a run -/

theorem operands_mono {small big : Store} (le : big.read.Extends small.read) {r : CairoVM.Registers}
    {i : DecodedInstruction} {o : Base.Operands} (h : OperandsIn small r i o) : OperandsIn big r i o :=
  let ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨a, b, c, h1, h2, le h3, le h4, h5, le h6⟩

/-- **A step can be replayed on the final memory**, and then it writes nothing. -/
theorem step_replay {p : ExecutionProfile} {s t : MachineState Store} (step : Dispatch.Transition p s t)
    {big : Store} (le : big.read.Extends t.memory.read) :
    Dispatch.Transition p ⟨s.regs, big⟩ ⟨t.regs, big⟩ := by
  have old := dispatch_extends step.2
  obtain ⟨⟨i, fetch, cls⟩, i', fetch', sup, rule⟩ := step
  cases fetch.symm.trans fetch'
  obtain ⟨w, word, ok, enc⟩ := CairoVM.Execution.Blake.fetched_of_fetch fetch
  have fetched : CairoVM.Execution.Blake.Fetched ⟨s.regs, big⟩ i := ⟨w, le (old word), ok, enc⟩
  have again := CairoVM.Execution.Blake.fetch_of_fetched fetched
  refine ⟨⟨i, again, cls⟩, i, again, sup, ?_⟩
  have words {a : Address} {n : Nat} {ws : Vector UInt32 n} {small : Store}
      (le : big.read.Extends small.read) (h : CairoVM.Execution.Blake.WordsAt small a ws) :
      CairoVM.Execution.Blake.WordsAt big a ws := fun j => ⟨(h j).1, le (h j).2⟩
  have block (last : Bool) {j : DecodedInstruction}
      (h : CairoVM.Execution.Blake.DecodedEffect last s t j) :
      CairoVM.Execution.Blake.DecodedEffect last ⟨s.regs, big⟩ ⟨t.regs, big⟩ j := by
    obtain ⟨o, res, ops, ⟨count, a, b, c, h, msg, hd, h0, h1, rh, rm, ro, _, written, _⟩, rest⟩ := h
    exact ⟨o, res, operands_mono (le.trans old) ops, ⟨count, a, b, c, h, msg, hd, h0, h1, words (le.trans old) rh,
      words (le.trans old) rm, le (old ro), .refl _, words le written, fun _ _ => rfl⟩, rest⟩
  cases tag : i.opcodeExtension <;> rw [tag] at rule
  · obtain ⟨-, -, valid, -, w', j, o, res, word', ok', enc', stone, sup', ops, rest⟩ := rule
    exact ⟨.refl _, rfl, valid, rfl, w', j, o, res, le word', ok', enc', stone, sup', operands_mono le ops, rest⟩
  · obtain ⟨valid, on, j, ⟨w', word', ok', enc'⟩, tag', effect⟩ := rule
    exact ⟨valid, on, j, ⟨w', le (old word'), ok', enc'⟩, tag', block false effect⟩
  · obtain ⟨valid, on, j, ⟨w', word', ok', enc'⟩, tag', effect⟩ := rule
    exact ⟨valid, on, j, ⟨w', le (old word'), ok', enc'⟩, tag', block true effect⟩
  · obtain ⟨valid, on, -, w', j, op, o, res, word', ok', enc', tag', sel, ops, eqn, as, fp, ap, pc, -⟩ := rule
    have ops := operands_mono le ops
    have whole := ops
    obtain ⟨ad, a0, a1, offD, off0, -, -, off1, -⟩ := whole
    obtain ⟨-, notOp0, -⟩ := QM31.valid_flags ok' tag'
    exact ⟨valid, on, .refl _, w', j, op, o, res, le (old word'), ok', enc', tag', sel, ops, eqn, as, fp, ap, pc,
      ad, a0, a1, (Base.offsetAddress_ok_iff ..).mpr offD, (Base.offsetAddress_ok_iff ..).mpr off0,
      op1_ok notOp0 off1 _, fun _ _ _ _ => rfl⟩

/-- Each step of `rule` is a step of the 4.0.0 dispatcher after some writes. -/
def Takes (rule : CpuTransition Store) : Prop :=
  ∀ ⦃p s t⦄, rule p s t → ∃ u : MachineState Store, u.regs = s.regs ∧
    u.memory.read.Extends s.memory.read ∧ Dispatch.Transition p u t

theorem takes_dispatch : Takes Dispatch.Transition := fun _ _ _ h => ⟨_, rfl, .refl _, h⟩

theorem takes_hints {cpu builtin : CpuTransition Store} (h : Takes cpu) :
    Takes (CairoVM.Hints.WithHints cpu builtin) := by
  rintro p s t ⟨w, v, given, step, -⟩
  obtain ⟨u, same, le, step⟩ := h step
  obtain ⟨same', le', -⟩ := CairoVM.Hints.supply_sound given
  exact ⟨u, same.trans same', le.trans le', step⟩

theorem takes_registered (bindings : MachineState Store → List CairoVM.Builtin.Binding) :
    Takes (Dispatch.RegisteredTransition bindings) := by
  rintro p s t ⟨w, u, -, given, step⟩
  obtain ⟨same, le, -⟩ := CairoVM.Hints.supply_sound given
  exact ⟨u, same, le, step⟩

theorem Takes.follows {rule : CpuTransition Store} (h : Takes rule) : Follows rule := fun _ _ _ step =>
  let ⟨u, same, le, step⟩ := h step
  ⟨u, same, le, step.2⟩

/-- **A run can be replayed on its final memory**, with the same registers and steps. -/
theorem replay {rule : CpuTransition Store} (takes : Takes rule) {p : ExecutionProfile} {target : Address}
    {n : Nat} {s u : MachineState Store} (run : Reaches rule p target n s u) {big : Store}
    (le : big.read.Extends u.memory.read) :
    Reaches Dispatch.Transition p target n ⟨s.regs, big⟩ ⟨u.regs, big⟩ := by
  induction run with
  | done stop => exact .done stop
  | next running step rest ih =>
    obtain ⟨v, same, -, step⟩ := takes step
    refine .next (same ▸ running) ?_ (ih le)
    rw [← same]
    exact step_replay step (le.trans (reaches_extends takes.follows rest))

/-! ## The interpreter -/

/-- A step starts from 64-bit registers. -/
theorem valid_of_step {p : ExecutionProfile} {s t : MachineState Store} (step : Dispatch.Transition p s t) :
    RegistersValid s.regs := by
  obtain ⟨-, i, -, -, rule⟩ := step
  cases tag : i.opcodeExtension <;> rw [tag] at rule
  · exact rule.2.2.1
  · exact rule.1
  · exact rule.1
  · exact rule.1

/-- On assigned cells the step function succeeds wherever the relation has a step. -/
theorem step_runs {p : ExecutionProfile} {r t : CairoVM.Registers} {m : Store}
    (step : Dispatch.Transition p ⟨r, m⟩ ⟨t, m⟩) :
    ∃ m', Dispatch.step p ⟨r, m⟩ = .ok ⟨t, m'⟩ ∧ m'.read = m.read := by
  have valid := valid_of_step step
  obtain ⟨⟨i, fetch, cls⟩, i', fetch', sup, rule⟩ := step
  cases fetch.symm.trans fetch'
  have call := Dispatch.step_eq_handler (p := p) (s := ⟨r, m⟩) valid fetch cls
  cases tag : i.opcodeExtension <;> rw [tag] at rule call
  · exact ⟨m, call.trans (Deduction.step_of_assigned ((Base.step_ok_iff ..).mpr rule.2.2)), rfl⟩
  · obtain ⟨⟨t', m'⟩, ok, regs, read⟩ := CairoVM.Execution.Blake.step_complete rule
    cases regs
    exact ⟨m', call.trans ok, read⟩
  · obtain ⟨⟨t', m'⟩, ok, regs, read⟩ := BlakeFinalize.step_complete rule
    cases regs
    exact ⟨m', call.trans ok, read⟩
  · exact ⟨m, call.trans (QM31.step_complete_assigned rule rfl), rfl⟩

/-- **The interpreter completes every run** when its cells are assigned at the start. -/
theorem interpreter_runs {p : ExecutionProfile} {target : Address} {n : Nat} {s u : MachineState Store}
    (run : Reaches Dispatch.Transition p target n s u) {fuel : Nat} (le : n ≤ fuel) {m : Store}
    (more : m.read.Extends u.memory.read) :
    ∃ m', runUntil Dispatch.step p target fuel ⟨s.regs, m⟩ = .ok ⟨u.regs, m'⟩ ∧ m'.read = m.read := by
  induction run generalizing fuel m with
  | done stop => exact ⟨m, by cases fuel <;> simp [runUntil, stop], rfl⟩
  | next running step rest ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨m1, ok, eq⟩ := step_runs (step_replay step
      (more.trans (reaches_extends takes_dispatch.follows rest)))
    obtain ⟨m2, last, eq'⟩ := ih (fuel := f) (by omega) (m := m1) (by rw [eq]; exact more)
    exact ⟨m2, by simp [runUntil, running, ok, last], eq'.trans eq⟩

/-! ## Both directions -/

/-- A stored cell is small. -/
theorem view_small {m : Store} (p : Casm.Segmented.Pointer) (c : Casm.Segmented.Cell)
    (h : view m.read p = some c) : p.Small ∧ c.Small := by
  obtain ⟨v, read, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨one, two⟩ := Store.valid_of_read read
  refine ⟨one, ?_⟩
  cases v with
  | felt => trivial
  | relocatable => exact two

theorem view_real (m : Store) : (view m.read).Real := by
  refine ⟨m.bindings.map fun c => pointer c.1, fun p c h => ⟨?_, view_small p c h⟩⟩
  obtain ⟨v, read, -⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_map.mpr ⟨(address p, v), (Store.mem_bindings_iff ..).mpr read, rfl⟩

theorem pointer_inj {a b : Address} : pointer a = pointer b ↔ a = b :=
  ⟨fun h => congrArg address h, congrArg pointer⟩

section Exact

variable (fits : Fits β) {m : Store} {mem : Casm.Memory} (cover : Covers β m.read mem) {p : ExecutionProfile}
  {target : Address} {n : Nat}

include fits cover

theorem typed_of_reaches {base : Nat} {s u : MachineState Store}
    (run : Reaches Dispatch.Transition p target n s u) (more : m.read.Extends u.memory.read)
    (fp64 : s.regs.fp < 2 ^ 64) (framed : Framed (view m.read) base s.regs.fp)
    (back : m.read ⟨1, base - 1⟩ = some (.relocatable target)) :
    TypedRun (enabled p) β (view m.read) mem (pointer target) n (state s.regs) (state u.regs) := by
  induction run with
  | done stop => exact .done (congrArg pointer stop)
  | next running step rest ih =>
    have step := step_replay step (more.trans (reaches_extends takes_dispatch.follows rest))
    have typed := typed_of_step step
    obtain ⟨x, flat, -⟩ := step_flat fits step.2 cover
    have ne := fun h => running (pointer_inj.mp h)
    rcases Casm.Segmented.framed_step typed (fits_iff.mpr fits) (fun a c h => (view_small a c h).2)
      (covers_iff.mpr cover) fp64 flat framed (view_some.mpr back) with ⟨home, -, framed'⟩ | ⟨stop, -⟩
    · exact .step ne typed flat (.inl home) (ih more (Casm.Segmented.typed_width typed).2.2 framed')
    · refine .step ne typed flat (.inr stop) ?_
      cases rest with
      | done h => exact .done (congrArg pointer h)
      | next more' => exact (more' (pointer_inj.mp stop)).elim

theorem reaches_of_typed {s u : Casm.Segmented.State}
    (run : TypedRun (enabled p) β (view m.read) mem (pointer target) n s u) (valid : RegistersValid (registers s)) :
    Reaches Dispatch.Transition p target n ⟨registers s, m⟩ ⟨registers u, m⟩ := by
  induction run with
  | done stop => exact .done (congrArg address stop)
  | @step _ s t _ _ running typed flat _ _ ih =>
    refine .next (fun h => running (congrArg pointer h)) ?_ (ih (Casm.Segmented.typed_width typed))
    exact step_of_typed (r := registers s) (t := registers t) fits cover valid typed flat

/-- **The exact conditions for a run.** On assigned cells, cairo-vm-lean goes from `s` to `u` and arrives at
`target` for the first time after `n` steps, if and only if there is a typed run of `Casm.Step` with these
names. The first frame returns to `target`. -/
theorem run_exact {s u : CairoVM.Registers} (valid : RegistersValid s)
    (back : m.read ⟨1, s.fp - 1⟩ = some (.relocatable target)) :
    Reaches Dispatch.Transition p target n ⟨s, m⟩ ⟨u, m⟩ ↔
      TypedRun (enabled p) β (view m.read) mem (pointer target) n (state s) (state u) :=
  ⟨fun run => typed_of_reaches fits cover run (.refl _) valid.2.2 .base back,
    fun run => reaches_of_typed fits cover run valid⟩

end Exact

/-! ## Runs with a flat memory -/

/-- **A run of cairo-vm-lean on relocated memory.** The run takes `n` steps from flat registers `a` to `b`, on a
store that `mem` covers, and first arrives at the flat address `halt`. The first frame has its two saved words,
and its caller is in the execution segment. -/
structure VMRun (p : ExecutionProfile) (mem : Casm.Memory) (n : Nat) (a b : Casm.Registers) (halt : Nat)
    (β : Bases) (m : Store) (target : Address) (s u : CairoVM.Registers) : Prop where
  fits : Fits β
  covers : Covers β m.read mem
  start : regs β s = a
  stop : regs β u = b
  halt : loc β target = halt
  valid : RegistersValid s
  back : m.read ⟨1, s.fp - 1⟩ = some (.relocatable target)
  caller : ∃ c, m.read ⟨1, s.fp - 2⟩ = some (.relocatable ⟨1, c⟩)
  run : Reaches Dispatch.Transition p target n ⟨s, m⟩ ⟨u, m⟩

theorem VMRun.realizes {p : ExecutionProfile} {mem : Casm.Memory} {n : Nat} {a b : Casm.Registers} {halt : Nat}
    {m : Store} {target : Address} {s u : CairoVM.Registers} (h : VMRun p mem n a b halt β m target s u) :
    Realizes (enabled p) mem n a b halt β (view m.read) (pointer target) (state s) (state u) where
  placed := fits_iff.mpr h.fits
  real := view_real m
  covers := covers_iff.mpr h.covers
  start := h.start
  stop := h.stop
  halt := h.halt
  small := h.valid
  back := view_some.mpr h.back
  caller := let ⟨c, eq⟩ := h.caller; ⟨c, view_some.mpr eq⟩
  run := (run_exact h.fits h.covers h.valid h.back).mp h.run

theorem VMRun.of_realizes {p : ExecutionProfile} {mem : Casm.Memory} {n : Nat} {a b : Casm.Registers}
    {halt : Nat} {m : Casm.Segmented.Store} {target : Casm.Segmented.Pointer} {s u : Casm.Segmented.State}
    (h : Realizes (enabled p) mem n a b halt β m target s u) :
    ∃ st : Store, view st.read = m ∧ VMRun p mem n a b halt β st (address target) (registers s) (registers u) := by
  obtain ⟨st, rfl⟩ := store_exists h.real
  have fits := fits_iff.mp h.placed
  have cover := covers_iff.mp h.covers
  refine ⟨st, rfl, fits, cover, h.start, h.stop, h.halt, h.small, view_some.mp h.back, ?_, ?_⟩
  · obtain ⟨c, eq⟩ := h.caller
    exact ⟨c, view_some.mp eq⟩
  · exact reaches_of_typed (target := address target) fits cover h.run h.small

/-- **The two models have the same runs, up to names.** A run of flat memory from `a` to `b` has names for its
addresses with typed steps, if and only if cairo-vm-lean has this run, with the same memory, registers, return
address and number of steps. -/
theorem realizable_iff {p : ExecutionProfile} {mem : Casm.Memory} {n : Nat} {a b : Casm.Registers} {halt : Nat} :
    Realizable (enabled p) mem n a b halt ↔ ∃ β m target s u, VMRun p mem n a b halt β m target s u :=
  ⟨fun ⟨β, _, target, s, u, h⟩ =>
      let ⟨st, _, run⟩ := VMRun.of_realizes h
      ⟨β, st, address target, registers s, registers u, run⟩,
    fun ⟨β, m, target, s, u, h⟩ => ⟨β, view m.read, pointer target, state s, state u, h.realizes⟩⟩

/-- The base profile runs exactly the ordinary instructions. -/
theorem enabled_base : enabled .base = fun e => e == .stone := by funext e; cases e <;> rfl

/-- **What holds for all runs of `Casm.Step` holds for the runs of cairo-vm-lean.** `Good` is any property of the
memory, the steps and the registers. The premise `certified` asks for it on **every** memory and every run from `a`
that ends at `halt`. A certificate says less: it speaks only about accepted runs, which have the public cells in
memory and obey the range rule. For a certificate use `Correct.named` of the main build, with its premises.
`Example.rule_needed` is a run of cairo-vm-lean that no certificate covers. -/
theorem VMRun.inherits {p : ExecutionProfile} {mem : Casm.Memory} {n : Nat} {a b : Casm.Registers} {halt : Nat}
    {m : Store} {target : Address} {s u : CairoVM.Registers} (h : VMRun p mem n a b halt β m target s u)
    {Good : Casm.Memory → Nat → Casm.Registers → Casm.Registers → Prop}
    (certified : ∀ mem n b, Casm.Run mem n a b → b.pc = halt → Good mem n a b) : Good mem n a b :=
  let ⟨run, stop⟩ := h.realizes.flat_run
  certified mem n b run stop

/-- **And the other way.** An accepted flat run that has names can be executed: the step function of
cairo-vm-lean, started on the named cells, arrives at the return address with the same registers and cells. -/
theorem executes {p : ExecutionProfile} {mem : Casm.Memory} {n : Nat} {a b : Casm.Registers} {halt : Nat}
    (h : Realizable (enabled p) mem n a b halt) {fuel : Nat} (le : n ≤ fuel) :
    ∃ β, ∃ m m' : Store, ∃ target s u, Fits β ∧ Covers β m'.read mem ∧ regs β s = a ∧ regs β u = b ∧
      loc β target = halt ∧ m'.read = m.read ∧
        runUntil Dispatch.step p target fuel ⟨s, m⟩ = .ok ⟨u, m'⟩ := by
  obtain ⟨β, m, target, s, u, h⟩ := realizable_iff.mp h
  obtain ⟨m', ok, eq⟩ := interpreter_runs h.run le (.refl _)
  exact ⟨β, m, m', target, s, u, h.fits, eq ▸ h.covers, h.start, h.stop, h.halt, eq, ok⟩

end VMAgreement
