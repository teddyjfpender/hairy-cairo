import HairyCairoSpec.Gas.Host
import HairyCairoSpec.Trust.Host

/-! # The two syscall-gas statements (`STARKNET-SYSCALL-GAS-HOST`, issue #44)

`Gas.SyscallGasHost` (policy id `starknet_os.syscall_gas`) is the host
contract of the gas composition: at every syscall invocation reached from the
entry, the record read at the System pointer it passes returns at most the
gas handed over. `Trust.SyscallGas` (`Trust/Host.lean`) is the gas half of
`starknet_os.syscall_io`, stated at one System pointer for a named charge
function.

`syscallGasHost_of_gas` proves that `SyscallGas` at the System pointer of
every reached invocation gives the host contract, and `host_of_gas_on` the
same bound for the requests of a log. These are implications, not
equivalences: `SyscallGas` also names a charge function and requires the
response cell to be present, which `SyscallGasHost` does not.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Sierra
open HairyCairoSpec.Refine (Env PStmt Prefix)

/-- The per-invocation bound restricted to the records of a log of (syscall, System pointer). -/
def SyscallGasHostOn (log : List (SystemCall × Felt)) (H : Heap) : Prop :=
  ∀ op ptr, (op, ptr) ∈ log → ∀ (a : Nat) (gas : Felt) (args : List Value) (r : SystemCall.Reply),
    op.Address ptr a → op.InputAt H a gas args → op.OutputAt H a r → r.gas.val ≤ gas.val

/-- The response gas is the cell the gas half fixes. -/
theorem gas_le {op : SystemCall} {H : Heap} {ptr : Felt} {charge : SyscallCharge}
    (h : SyscallGas op H ptr charge) {a : Nat} {gas : Felt} {args : List Value}
    {r : SystemCall.Reply} (addr : op.Address ptr a) (input : op.InputAt H a gas args)
    (out : op.OutputAt H a r) : r.gas.val ≤ gas.val := by
  obtain ⟨cell, le⟩ := h a gas args addr input
  rw [Option.some.inj (out.1.symm.trans cell)]
  exact le

/-- **On logged requests.** `SyscallGas` at every logged pointer gives the bound for those records. -/
theorem host_of_gas_on {log : List (SystemCall × Felt)} {H : Heap} {charge : SyscallCharge}
    (h : ∀ op ptr, (op, ptr) ∈ log → SyscallGas op H ptr charge) : SyscallGasHostOn log H :=
  fun op ptr mem _ _ _ _ addr input out => gas_le (h op ptr mem) addr input out

/-- `SyscallGas` at the System pointer an invocation passes gives its `HostBound`. -/
theorem hostBound_of_gas {op : SystemCall} {H : RunContext} {charge : SyscallCharge}
    {vals : List Value}
    (h : ∀ gas ptr args, vals = [gas] :: [ptr] :: args → SyscallGas op H.heap ptr charge) :
    Gas.HostBound op H vals :=
  fun gas ptr args _ _ hv addr input out => gas_le (h gas ptr args hv) addr input out

/-- **From `SyscallGas` to the host contract.** `SyscallGas` at the System pointer of every
syscall invocation an execution of `P` from `(i0, V0)` reaches gives `Gas.SyscallGasHost`. -/
theorem syscallGasHost_of_gas {P : Nat → Option PStmt} {H : RunContext} {i0 : Nat}
    {V0 : Env Value} {charge : SyscallCharge}
    (h : ∀ i V op args brs gas ptr rest, Prefix P H i0 V0 i V →
      P i = some (.invoke (syscallFrame op).atRun args brs) →
      V.get args = some ([gas] :: [ptr] :: rest) → SyscallGas op H.heap ptr charge) :
    Gas.SyscallGasHost P H i0 V0 := by
  intro i V op args brs vals reach stmt get
  refine hostBound_of_gas (charge := charge) fun gas ptr rest hv => ?_
  subst hv
  exact h i V op args brs gas ptr rest reach stmt get

end HairyCairoSpec.Trust
