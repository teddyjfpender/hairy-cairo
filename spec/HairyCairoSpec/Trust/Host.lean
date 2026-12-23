import HairyCairoSpec.Refine.Glue
import HairyCairoSpec.Sierra.Libfuncs.System
import HairyCairoSpec.Sierra.Libfuncs.Cheatcode
import HairyCairoSpec.Sierra.Libfuncs.Curve

/-! # Trusted runner and host contracts (opt-in)

These are the explicit, named premises about the Starknet OS, the Cairo
runner and the test host. Like `Trust/Contracts.lean` they are
**hypotheses only**: every definition is a `Prop` (or data a `Prop` is
stated over), nothing is postulated, and no theorem assumes them silently.
A discharge that depends on one is listed in the `contract_discharges`
receipt field and counted by the release gate only under the explicit
`--assume` policy, which defaults off (`tools/trust-policy.json`,
`docs/spec/02-trust-base.md` §2.4).

## Scope

* `ProgramTail` (`starknet_os.program_tail`) is about one cell range: the
  word right after the loaded bytecode. It is the RET placement half of the
  runner footer only. The builtin-costs pointer in the next word belongs to
  `runtime.builtin_costs` (`Trust/Runtime.lean`) and is not stated here.
* `SyscallIo` (`starknet_os.syscall_io`), `CheatcodeAnswered`
  (`host.cheatcode`) and `EcInitAlloc` (`runtime.ec_init_alloc`) are applied
  by `HairyCairoChecker.V1.Host.guard_lift` only to the invocations a
  returning execution actually performed, with their actual inputs and
  outputs. They never quantify over arbitrary memory.
* `SyscallIo` and `CheatcodeAnswered` are stated over the opaque host data
  `HostAnswers` (a transcript indexed by System pointer, gas and arguments,
  and a cheatcode relation). They add only that each reply is a function of
  the request; the in-model frame already reads the reply from memory. The
  guarantee becomes substantive only once `HostAnswers` is tied to a model
  of the Starknet OS or test host, which is outside this contract. The
  System pointer has no provenance tracking: `SyscallIo` applies to every
  syscall the run issues.

## The gas half of a syscall

`SyscallIo` fixes the error flag and the response data of the record at a
System pointer, and leaves the returned gas free. `SyscallGas` is the
gas half: the returned gas is the host's charge and never exceeds the
incoming gas. It has **no** policy id. The id `starknet_os.syscall_gas`
names the weaker `Gas.SyscallGasHost`, which follows from it
(`Trust/Qualify/Syscall.lean`). It is stated here so that `syscall_contract` can prove `SyscallIo ∧ SyscallGas →
SystemCall.Contract`. Both are indexed by the record's System pointer,
which for a linear System value is the position in the syscall order, so
the opaque host transcript may differ at every call.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine (retInstr)

/-! ## `starknet_os.program_tail` -/

/-- **Program tail.** The runner places a RET immediately after the loaded
bytecode `ws` at `base`. -/
def ProgramTail (mem : Memory) (base : Nat) (ws : List Int) : Prop :=
  Loaded mem (base + ws.length) retInstr.words

/-! ## `starknet_os.syscall_io` and the shared `starknet_os.syscall_gas` -/

/-- The opaque host transcript: flag and data for a syscall, its record's
System pointer, the incoming gas and the arguments. -/
abbrev SyscallTranscript := SystemCall → Felt → Felt → List Value → Felt × List Value

/-- The opaque host charge: the gas a syscall returns. -/
abbrev SyscallCharge := SystemCall → Felt → Felt → List Value → Felt

/-- **Syscall I/O.** Every request of `op` written at the System pointer
`ptr` is answered with the transcript's flag and data. The returned gas is
left free. -/
def SyscallIo (op : SystemCall) (H : Heap) (ptr : Felt) (io : SyscallTranscript) : Prop :=
  ∀ a gas args, op.Address ptr a → op.InputAt H a gas args →
    ∃ r : SystemCall.Reply, op.OutputAt H a r ∧
      r.flag = (io op ptr gas args).1 ∧ r.data = (io op ptr gas args).2

/-- **Syscall gas**, the per-pointer form of `Gas.SyscallGasHost`.
The returned gas is the host's charge and is at most the incoming gas. -/
def SyscallGas (op : SystemCall) (H : Heap) (ptr : Felt) (charge : SyscallCharge) : Prop :=
  ∀ a gas args, op.Address ptr a → op.InputAt H a gas args →
    H (a + op.request) = some (charge op ptr gas args) ∧ (charge op ptr gas args).val ≤ gas.val

/-- The handler both halves describe. -/
def syscallHandler (op : SystemCall) (ptr : Felt) (io : SyscallTranscript) (charge : SyscallCharge) :
    Felt → List Value → SystemCall.Reply :=
  fun gas args => ⟨charge op ptr gas args, (io op ptr gas args).1, (io op ptr gas args).2⟩

/-- **Composition.** The I/O half and the gas half together are the
existing `SystemCall.Contract`, so `syscall_result` applies. -/
theorem syscall_contract {op : SystemCall} {H : Heap} {ptr : Felt} {io : SyscallTranscript}
    {charge : SyscallCharge} (hio : SyscallIo op H ptr io) (hgas : SyscallGas op H ptr charge) :
    op.Contract H ptr (syscallHandler op ptr io charge) := by
  intro a gas args addr input
  obtain ⟨r, out, flag, data⟩ := hio a gas args addr input
  obtain ⟨g, -⟩ := hgas a gas args addr input
  have gas_eq : r.gas = charge op ptr gas args := Option.some.inj (out.1.symm.trans g)
  obtain ⟨rg, rf, rd⟩ := r
  simp only at gas_eq flag data
  subst gas_eq flag data
  exact out

/-! ## `host.cheatcode` -/

/-- **Cheatcode host.** Every record of this invocation is a successful
host invocation of `host` (`Cheatcode.Contract`). -/
def CheatcodeAnswered (host : Cheatcode.Handler) (H : Heap) (selector : Int) (vs ws : List Value) :
    Prop :=
  ∀ req, Cheatcode.Record H selector vs ws req → Cheatcode.Contract host H req

/-! ## `runtime.ec_init_alloc` -/

/-- Two-cell boxes at `p` and `q` share no cell. -/
def BoxesApart (p q : Felt) : Prop := p.val + 2 ≤ q.val ∨ q.val + 2 ≤ p.val

/-- **EC state allocation.** The boxes `ec_state_init` returned during one
run, in execution order, are below `2^64` and pairwise disjoint. Only
freshness is stated: the sampled point itself is constrained in-model
(`Curve.init`), and its distribution is not claimed. -/
def EcInitAlloc (boxes : List Felt) : Prop :=
  (∀ p ∈ boxes, p.val + 2 ≤ 2 ^ 64) ∧ boxes.Pairwise BoxesApart

/-! ## The host's answers -/

/-- The opaque host data the contracts are stated over, fixed for a run. -/
structure HostAnswers where
  /-- Syscall replies, indexed by the record's System pointer. -/
  io : SyscallTranscript
  /-- The test host's cheatcode relation. -/
  cheat : Cheatcode.Handler

end HairyCairoSpec.Trust
