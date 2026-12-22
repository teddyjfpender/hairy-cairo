import VMAgreement.Runs
import cairo_vm_lean

/-!
# The runs of the repository bridge

`make test-cairo-vm-lean` does not call `Dispatch.runProgram`. It uses the bridge `tools/cairo_vm_lean.lean`, with
its own loop over the steps of cairo-vm-lean. These theorems are about that unchanged file. They say that each run
it accepts is a run of `Casm`, on every flat memory that covers the final store. The JSON output, with its own
relocation, is not covered.
-/

namespace VMAgreement.Bridge

open HairyCairoSpec
open CairoVM.Runner (Plan)

variable {β : Bases}

/-- A prepared plan keeps the mode of its configuration. The bridge leaves the default, execution mode. -/
theorem prepared {c : CairoVM.Runner.Config} (mode : c.mode = .execution) {p : CairoVM.Runner.Program} {q : Plan}
    (ok : CairoVM.Runner.prepare c p = some q) : q.config.mode = .execution := by
  rw [(CairoVM.Runner.prepare_sound ok).1]; exact mode

/-- **Plain executions.** The number of steps is the number of recorded register rows. -/
theorem execute_flat (fits : Fits β) {p : CairoVM.Runner.Program} {q : Plan}
    (plan : CairoVM.Runner.prepare { layout := .plain } p = some q) {fuel : Nat} {x : VMComparison.Checked q fuel}
    (ok : VMComparison.execute q fuel = .ok x) {mem : Casm.Memory}
    (cover : Covers β x.path.last.memory.read mem) :
    FlatRun β mem q x.path.states.length x.path.last.regs :=
  let ⟨start, _, run, final⟩ := VMComparison.execute_sound ok
  plan_flat fits follows_deduction (prepared rfl plan) start run final cover

/-- **Range-check executions** that the external end checkpoint accepts. The hint is one cell of the final store. -/
theorem range_flat (fits : Fits β) {p : CairoVM.Runner.Program} {q : Plan}
    (plan : CairoVM.Runner.prepare { layout := .small } p = some q) {flag : Bool} {r : VMComparison.RC.Run q flag}
    (ok : VMComparison.RC.run q flag = .ok r) (accepted : VMComparison.RC.rc.validate r.path.last.memory = true)
    {mem : Casm.Memory} (cover : Covers β r.path.last.memory.read mem) :
    FlatRun β mem q r.path.states.length r.path.last.regs :=
  let ⟨start, _, _, _, _, run, _, _, _, _, final⟩ := VMComparison.RC.run_sound ok
  plan_flat fits follows_deduction (prepared rfl plan) start run ((final 14).mpr ⟨accepted, rfl⟩) cover

end VMAgreement.Bridge
