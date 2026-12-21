import HairyCairoSpec.Gas.Ledger
import HairyCairoSpec.Sierra.Libfuncs.System

/-! # The Starknet OS syscall-gas host contract (opt-in, named)

A syscall hands the gas counter to the Starknet OS and reads back what the OS leaves
(`Sierra.syscallFrame`). The VM proof only fixes the frame: the response gas is whatever the
handler wrote into the System segment. Nothing in the checked code bounds it.

**STARKNET-SYSCALL-GAS-HOST.** `SyscallGasHost H` is the host contract the gas ledger needs
for a syscall: in run context `H`, at every System record the caller established (a valid
address, the selector, the incoming gas and the arguments in place), the gas the handler
returns is at most the gas it was given. The OS's own execution of the syscall (its steps,
builtins and protocol fee) is paid out of that gas. The counter cannot go negative: a felt's
value is a natural number, and with the bound it stays below the incoming value.

It is **not** an axiom and is never assumed globally. It is a hypothesis of
`delta_syscall` and, through it, of the whole-program theorem
`HairyCairoChecker.Gas.Compose.Composed.discharges`, required only when the composed program
contains a syscall statement. A receipt that relies on it says so in its own status and names
it; the release gate counts such a receipt only when the owner opts in. It is listed in
`tools/trusted-sources.txt` and `docs/spec/02-trust-base.md`.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra (ExecSem RunContext SystemCall syscallFrame)
open HairyCairoSpec.Refine (Value)

/-- The receipt name of the assumption. -/
def syscallGasHostName : String := "STARKNET-SYSCALL-GAS-HOST"

/-- **STARKNET-SYSCALL-GAS-HOST.** At every System record of the run whose request the caller
wrote, the handler's response gas does not exceed the request gas. -/
def SyscallGasHost (H : RunContext) : Prop :=
  ∀ (op : SystemCall) (ptr : Felt) (a : Nat) (gas : Felt) (args : List Value)
    (r : SystemCall.Reply),
    op.Address ptr a → op.InputAt H.heap a gas args → op.OutputAt H.heap a r → r.gas.val ≤ gas.val

/-- The contract is not contradictory: it holds in any run whose memory holds no request. -/
theorem syscallGasHost_empty (limit : Nat) : SyscallGasHost ⟨fun _ => none, limit⟩ := by
  intro op ptr a gas args r _ input _
  exact absurd input.2.1 (by simp)

/-- **The opaque-call rule.** Under the host contract a syscall moves the counter from argument
slot `0` to result slot `0`, on either branch, by a nonincreasing amount: the fee must fit the
wallet difference, as for a statement that leaves the counter alone. -/
theorem delta_syscall {op : SystemCall} {H : RunContext} {ok : List Value → Prop} {b : Nat}
    {wi wt c : Int} (host : SyscallGasHost H) (fit : c + wt ≤ wi) :
    Delta (syscallFrame op).atRun H ok b 0 0 wi wt c := by
  rintro vals outs g ⟨gas, ptr, args, a, r, rfl, addr, input, output, -, rfl⟩ _ at_a _
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a
  subst at_a
  refine ⟨r.gas, by simp [SystemCall.results], ?_⟩
  have := host op ptr a gas args r addr input output
  omega

end HairyCairoSpec.Gas
