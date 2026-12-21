import HairyCairoSpec.Gas.Ledger
import HairyCairoSpec.Sierra.Libfuncs.System

/-! # The Starknet OS syscall-gas host contract (opt-in, named)

A syscall hands the gas counter to the Starknet OS and reads back what the OS leaves
(`Sierra.syscallFrame`). The VM proof only fixes the frame: the response gas is whatever the
handler wrote into the System segment. Nothing in the checked code bounds it.

**STARKNET-SYSCALL-GAS-HOST.** `SyscallGasHost P H i0 V0` is the host contract the gas ledger
needs for a syscall: in run context `H`, at every syscall invocation that an execution of `P`
from the entry state `(i0, V0)` reaches, the record that invocation reads (at the System pointer
it passes, with the request the caller established: selector, incoming gas and arguments) has
response gas at most the incoming gas. The OS's own execution of the syscall (its steps,
builtins and protocol fee) is paid out of that gas. The counter cannot go negative: a felt's
value is a natural number, and with the bound it stays below the incoming value.

The contract constrains only those records. Cells elsewhere in memory that happen to look like a
request and a response (for instance an array holding a selector, a gas value and arguments) are
not System records read by a host site, and the contract says nothing about them
(`syscallGasHost_unreached`).

It is **not** an axiom and is never assumed globally. It is a hypothesis of the whole-program
theorem `HairyCairoChecker.Gas.Compose.Composed.discharges` for the entry it is stated at,
required only when the composed program contains a syscall statement; `delta_syscall` uses its
per-invocation form `HostBound`. A receipt that relies on it says so in its own status and names
it; the release gate counts such a receipt only when the owner opts in. It is listed in
`tools/trusted-sources.txt` and `docs/spec/02-trust-base.md`.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra (ExecSem RunContext SystemCall syscallFrame)
open HairyCairoSpec.Refine (Value Env PStmt Prefix)

/-- The receipt name of the assumption. -/
def syscallGasHostName : String := "STARKNET-SYSCALL-GAS-HOST"

/-- The bound for one invocation of syscall `op` on input values `vals`: the record it reads at
the System pointer it passes (`vals[1]`) returns at most the gas it hands over (`vals[0]`). -/
def HostBound (op : SystemCall) (H : RunContext) (vals : List Value) : Prop :=
  ∀ (gas ptr : Felt) (args : List Value) (a : Nat) (r : SystemCall.Reply),
    vals = [gas] :: [ptr] :: args → op.Address ptr a → op.InputAt H.heap a gas args →
      op.OutputAt H.heap a r → r.gas.val ≤ gas.val

/-- **STARKNET-SYSCALL-GAS-HOST.** At every syscall invocation an execution of `P` from
`(i0, V0)` reaches in run context `H`, the record it reads returns at most the gas it is given. -/
def SyscallGasHost (P : Nat → Option PStmt) (H : RunContext) (i0 : Nat) (V0 : Env Value) : Prop :=
  ∀ (i : Nat) (V : Env Value) (op : SystemCall) (args : List Nat) (brs : List (Nat × List Nat))
    (vals : List Value), Prefix P H i0 V0 i V →
    P i = some (.invoke (syscallFrame op).atRun args brs) → V.get args = some vals →
    HostBound op H vals

/-- The contract is not contradictory: it holds in any run whose memory holds no request. -/
theorem syscallGasHost_empty (P : Nat → Option PStmt) (limit : Nat) (i0 : Nat) (V0 : Env Value) :
    SyscallGasHost P ⟨fun _ => none, limit⟩ i0 V0 := by
  intro _ _ op _ _ _ _ _ _ gas ptr args a r _ _ input _
  exact absurd input.2.1 (by simp)

/-- The contract constrains only reached syscall invocations: a program with no syscall statement
satisfies it in every run, whatever its memory holds. -/
theorem syscallGasHost_unreached {P : Nat → Option PStmt} (H : RunContext) (i0 : Nat)
    (V0 : Env Value)
    (none : ∀ i op args brs, P i ≠ some (.invoke (syscallFrame op).atRun args brs)) :
    SyscallGasHost P H i0 V0 := by
  intro i _ op args brs _ _ hp
  exact absurd hp (none i op args brs)

/-- **The opaque-call rule.** On inputs where the host bound holds, a syscall moves the counter
from argument slot `0` to result slot `0`, on either branch, by a nonincreasing amount: the fee
must fit the wallet difference, as for a statement that leaves the counter alone. -/
theorem delta_syscall {op : SystemCall} {H : RunContext} {ok : List Value → Prop} {b : Nat}
    {wi wt c : Int} (host : ∀ vals, ok vals → HostBound op H vals) (fit : c + wt ≤ wi) :
    Delta (syscallFrame op).atRun H ok b 0 0 wi wt c := by
  rintro vals outs g ⟨gas, ptr, args, a, r, rfl, addr, input, output, -, rfl⟩ hok at_a _
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a
  subst at_a
  refine ⟨r.gas, by simp [SystemCall.results], ?_⟩
  have := host _ hok gas ptr args a r rfl addr input output
  omega

end HairyCairoSpec.Gas
