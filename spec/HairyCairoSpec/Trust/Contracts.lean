import HairyCairoSpec.Sierra.Libfuncs.Segments
import HairyCairoSpec.Sierra.Libfuncs.Limbs
import HairyCairoSpec.Sierra.Libfuncs.Evaluate

/-! # Trusted builtin-segment contracts (opt-in)

These are the explicit, named premises about behaviour outside the compiled
program. They are **hypotheses only**: every definition here is a `Prop`
(or data a `Prop` is stated over), nothing is postulated, and no theorem in
the repository assumes them silently. A discharge that depends on them is
reported in the separate `contract_discharges` receipt field and is counted
by the release gate only under the explicit `--assume` policy, which
defaults off (`tools/trust-policy.json`, `docs/spec/02-trust-base.md` §2.4).

## What one contract says

The entry function receives a pointer (`base`) and returns it advanced by
instances of `Kind.width` cells. For a **program entry**, `base` is the start
of the builtin segment, and the runner ties the returned pointer to the public
stop pointer. So the AIR constrains every instance between them. For a
**contract entry point**, both pointers can be in the middle of a segment that
all calls share. The Starknet OS checks the advance of each call, and only the
last pointer of the chain is the stop pointer. That the instances of each call
are constrained then needs the conditions of `Trust.OsSegmentChain`, which are
not proved for the deployed OS. `AirContract F K H base c` states the
constraints for the first `c` instances: the instance at
`Chain K.width base j` (for `j < c`) satisfies the per-pointer relation the
libfunc specifications already name (`Builtin.Contract`, `Contract96`,
`BatchContract`).

The count `c` is never chosen by the prover: the provenance theorem
(`HairyCairoChecker.V1.Provenance`) produces it from the execution itself, as
the index of the pointer the entry function returns. The contract is
therefore scoped to the cells the run actually used; it says nothing about
memory outside the used part of the segment. (The identification of `c`
with the number of instances that the AIR covers is modulo the field, i.e. it
assumes `c * width < PRIME`, which every real execution satisfies.)

Pedersen, Poseidon and EC-op stay *uninterpreted*: the contract is
parameterised by the function `AirFns` the AIR implements. A discharge
therefore proves functional consistency (every site computes the same
fixed function of its actual input cells), not a particular hash. Bitwise
is pinned to `bitwiseOutputs`.

Syscall gas, squash gas and runtime price tables are *not* part of any
contract here. They have their own ids: `starknet_os.syscall_gas`
(`Gas/Host.lean`), `runtime.segment_arena_gas` (`Gas/Arena.lean`) and
`runtime.builtin_costs` (`Trust/Runtime.lean`); see §2.4 of the trust base.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit

/-- The builtin segments whose AIR semantics a contract may name. -/
inductive Kind where
  /-- Pedersen hash builtin. -/
  | pedersen
  /-- Poseidon (Hades permutation) builtin. -/
  | poseidon
  /-- Bitwise builtin. -/
  | bitwise
  /-- EC-op builtin. -/
  | ecOp
  /-- 96-bit range-check builtin. -/
  | rc96
  /-- Modular addition builtin. -/
  | addMod
  /-- Modular multiplication builtin. -/
  | mulMod
  deriving DecidableEq, Repr

/-- Every kind, in report order. -/
def Kind.all : List Kind := [.pedersen, .poseidon, .bitwise, .ecOp, .rc96, .addMod, .mulMod]

theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> simp [Kind.all]

/-- Cells per instance, as the libfunc specifications advance the pointer. -/
def Kind.width : Kind → Nat
  | .pedersen => Builtin.pedersen.width
  | .poseidon => Builtin.poseidon.width
  | .bitwise => Builtin.bitwise.width
  | .ecOp => Builtin.ecOp.width
  | .rc96 => 1
  | .addMod => 7
  | .mulMod => 7

/-- The Sierra type name of the segment pointer. -/
def Kind.typeName : Kind → String
  | .pedersen => "Pedersen"
  | .poseidon => "Poseidon"
  | .bitwise => "Bitwise"
  | .ecOp => "EcOp"
  | .rc96 => "RangeCheck96"
  | .addMod => "AddMod"
  | .mulMod => "MulMod"

/-- The functions the uninterpreted AIR builtins compute. -/
structure AirFns where
  /-- Pedersen: two inputs to one output. -/
  pedersen : Value → Value
  /-- Poseidon: three lanes to three lanes. -/
  poseidon : Value → Value
  /-- EC-op: `[p.x, p.y, q.x, q.y, m]` to two output coordinates. -/
  ecOp : Value → Value

/-- The per-pointer relation of one instance. These are exactly the premises
the libfunc specifications already name (`builtin_result`,
`ByteReverseContract`, `addMul_result`, `verify_bound`, `Strict.lt`,
`evaluated`, `Failure.invalid`). -/
def Kind.Instance (F : AirFns) : Kind → Heap → Felt → Prop
  | .pedersen, H, p => Builtin.pedersen.Contract H p F.pedersen
  | .poseidon, H, p => Builtin.poseidon.Contract H p F.poseidon
  | .bitwise, H, p => Builtin.bitwise.Contract H p bitwiseOutputs
  | .ecOp, H, p => Builtin.ecOp.Contract H p F.ecOp
  | .rc96, H, p => Contract96 H p
  | .addMod, H, p => BatchContract (· + ·) H p
  | .mulMod, H, p => BatchContract (· * ·) H p

/-- The pointer of instance `j` of a segment starting at `base`. -/
def Chain (w : Nat) (base : Felt) (j : Nat) : Felt := base + Felt.ofNat' (j * w)

/-- **The AIR contract of one builtin segment**, for its first `c` instances. -/
def AirContract (F : AirFns) (K : Kind) (H : Heap) (base : Felt) (c : Nat) : Prop :=
  ∀ j, j < c → K.Instance F H (Chain K.width base j)

/-- All segments at once, between per-kind instance indices `lo` and `hi`. -/
def Contracts (F : AirFns) (H : Heap) (base : Kind → Felt) (lo hi : Kind → Nat) : Prop :=
  ∀ K j, lo K ≤ j → j < hi K → K.Instance F H (Chain K.width (base K) j)

/-- From instance zero this is the conjunction of the per-kind contracts. -/
theorem contracts_of_air {F : AirFns} {H : Heap} {base : Kind → Felt} {c : Kind → Nat}
    (air : ∀ K, AirContract F K H (base K) (c K)) : Contracts F H base (fun _ => 0) c :=
  fun K j _ lt => air K j lt

end HairyCairoSpec.Trust
