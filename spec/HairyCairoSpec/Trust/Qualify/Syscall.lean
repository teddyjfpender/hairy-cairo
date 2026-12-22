import HairyCairoSpec.Trust.Host

/-! # Mirror: the syscall-gas host contract (`STARKNET-SYSCALL-GAS-HOST`, issue #44)

The gas branch (`codex/gas-composition`, `spec/HairyCairoSpec/Gas/Host.lean`,
sha256 `10a024094ae5dc2416f307efd107e57b42241b046b4adbae12122d3ae194e8c3` at
`e8b1deaf`) states `SyscallGasHost H`: at every System record whose request
the caller wrote, the response gas is at most the request gas. This branch
states the per-pointer `SyscallGas` (`Trust/Host.lean`, the gas half of
`starknet_os.syscall_io`). `SyscallGasHostMirror` restates the gas branch's
definition verbatim; `host_of_gas` proves that `SyscallGas` at every pointer
gives it, and `host_of_gas_on` the same for the pointers of a log.

This is an implication **on the logged requests**, not an equivalence:
`SyscallGas` also names a charge function, which `SyscallGasHost` does not.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Sierra

/-- Verbatim mirror of `HairyCairoSpec.Gas.SyscallGasHost`. -/
def SyscallGasHostMirror (H : RunContext) : Prop :=
  ∀ (op : SystemCall) (ptr : Felt) (a : Nat) (gas : Felt) (args : List Value)
    (r : SystemCall.Reply),
    op.Address ptr a → op.InputAt H.heap a gas args → op.OutputAt H.heap a r → r.gas.val ≤ gas.val

/-- `SyscallGasHost` restricted to the records of a log of (syscall, System pointer). -/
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

/-- **On logged requests.** `SyscallGas` at every logged pointer gives the
host contract for those records. -/
theorem host_of_gas_on {log : List (SystemCall × Felt)} {H : Heap} {charge : SyscallCharge}
    (h : ∀ op ptr, (op, ptr) ∈ log → SyscallGas op H ptr charge) : SyscallGasHostOn log H :=
  fun op ptr mem _ _ _ _ addr input out => gas_le (h op ptr mem) addr input out

/-- `SyscallGas` at every pointer gives `SyscallGasHost`. -/
theorem host_of_gas {H : RunContext} {charge : SyscallCharge}
    (h : ∀ op ptr, SyscallGas op H.heap ptr charge) : SyscallGasHostMirror H :=
  fun op ptr _ _ _ _ addr input out => gas_le (h op ptr) addr input out

end HairyCairoSpec.Trust
