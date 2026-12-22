import HairyCairoChecker.Math.Relation

/-! # Storage addresses and 31-byte strings from field elements

* `storage_address_try_from_felt252` keeps `x` exactly when `x < 2^251` and
  `bytes31_try_from_felt252` exactly when `x < 2^248`, three range checks on
  either branch;
* `storage_base_address_from_felt252` returns `x mod (2^251 - 256)`;
* `storage_address_from_base_and_offset` returns the field sum.

A base below `2^251 - 256` and a one-byte offset keep that sum below `2^251`;
those bounds on the operands come from typing.
-/

namespace HairyCairoChecker.Math.StorageKey

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/storage-key/v1"

/-- The operations. -/
inductive Shape where
  /-- Checked storage address. -/
  | address
  /-- Checked 31-byte string. -/
  | bytes
  /-- Reduced base address. -/
  | base
  /-- Base plus offset. -/
  | offset
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .address => ["storage_address_try_from_felt252"]
  | .bytes => ["bytes31_try_from_felt252"]
  | .base => ["storage_base_address_from_felt252"]
  | .offset => ["storage_address_from_base_and_offset"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .address => .wideInterval (2 ^ 251)
  | .bytes => .wideInterval (2 ^ 248)
  | .base => .storageBase
  | .offset => .feltBinOp .add

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .address => intoInterval 0 (2 ^ 251) 3 3
  | .bytes => intoInterval 0 (2 ^ 248) 3 3
  | .base => storageBase
  | .offset => felt252BinOp CellOp.add.fn

/-- The layout behind a registry selection. The generic name separates the
two checked conversions; admission compares the bound again. -/
def select (name : String) : Impl → Option Shape
  | .wideInterval _ => some (if name = "bytes31_try_from_felt252" then .bytes else .address)
  | .storageBase => some .base
  | .feltBinOp _ => some .offset
  | _ => none

private theorem det (l : Shape) : (sem l).Deterministic := by
  cases l with
  | address => exact intoInterval_det _ _ _ _
  | bytes => exact intoInterval_det _ _ _ _
  | base => exact storageBase_det
  | offset => exact felt252BinOp_det _

private theorem sample (l : Shape) : ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | address => exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl⟩, 0, 0, rfl, .inl ⟨rfl, rfl, by decide⟩⟩
  | bytes => exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl⟩, 0, 0, rfl, .inl ⟨rfl, rfl, by decide⟩⟩
  | base => exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl⟩, rfl, 0, 0, rfl, rfl⟩
  | offset => exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl⟩, rfl, 0, 0, rfl, rfl⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value)
    (pre : (sem l).pre xs) : (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | address =>
    obtain ⟨p, x, rfl⟩ := pre
    change Option.isSome (if h : (x + Felt.ofInt (0 : Nat)).val < 2 ^ 251 then some _ else some _) = true
    split <;> rfl
  | bytes =>
    obtain ⟨p, x, rfl⟩ := pre
    change Option.isSome (if h : (x + Felt.ofInt (0 : Nat)).val < 2 ^ 248 then some _ else some _) = true
    split <;> rfl
  | base => obtain ⟨p, x, rfl⟩ := pre; rfl
  | offset => obtain ⟨x, y, rfl⟩ := pre; rfl

/-- The family record. -/
def relation : Direct.Relation where
  key := "storageKey"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["storage_address_try_from_felt252", "bytes31_try_from_felt252",
    "storage_base_address_from_felt252", "storage_address_from_base_and_offset"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  det := fun l _ => det l
  sample := fun l _ => sample l
  total := fun l _ R fresh xs _ _ pre _ => total l R fresh xs pre

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

/-- The accepted value is below the bound of its own type. -/
theorem kept {p x : Felt} {ys : List Value} :
    ((sem .address).rel 0 [[p], [x]] ys → x.val < 2 ^ 251) ∧
      ((sem .bytes).rel 0 [[p], [x]] ys → x.val < 2 ^ 248) := by
  have zero : x + Felt.ofInt (0 : Nat) = x := by
    apply Fin.ext
    rw [Felt.val_add, show (Felt.ofInt (0 : Nat)).val = 0 by decide, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  constructor <;>
  · rintro ⟨_, _, e, ⟨_, _, small⟩ | ⟨no, _⟩⟩
    · simp only [List.cons.injEq, and_true] at e
      rw [← e.2, zero] at small
      exact small
    · cases no

open Direct (slot codeOf)

/-- The value 7 is a storage address. -/
theorem witness_address : Direct.Realized rule Shape.address [[200], [7]] := by
  derive_frame (.wideInterval (2 ^ 251)) on [slot 0, slot 1]
    cells [(50, 200), (51, 7), (61, 7), (63, Felt.ofNat' 329648542954659136480144150949525454855), (64, 1),
      (201, 7), (202, Felt.ofNat' 329648542954659136480144150949525454855)]
    to ⟨23, 65, 50⟩ steps 7 legal trivial typed ⟨200, 7, rfl⟩

/-- The value 7 is a 31-byte string. -/
theorem witness_bytes : Direct.Realized rule Shape.bytes [[200], [7]] := by
  derive_frame (.wideInterval (2 ^ 248)) on [slot 0, slot 1]
    cells [(50, 200), (51, 7), (61, 7), (63, Felt.ofNat' 338953138925153547590470800371487866887), (64, 1),
      (201, 7), (202, Felt.ofNat' 338953138925153547590470800371487866887)]
    to ⟨23, 65, 50⟩ steps 7 legal trivial typed ⟨200, 7, rfl⟩

/-- The value 7 is its own base address. -/
theorem witness_base : Direct.Realized rule Shape.base [[200], [7]] := by
  derive_frame .storageBase on [slot 0, slot 1]
    cells [(50, 200), (51, 7), (61, 7), (63, Felt.ofNat' 319014718988379809496913694467282698503),
      (64, Felt.ofInt (1 - 2 ^ 128)), (65, 1), (66, 7), (200, 7),
      (201, Felt.ofNat' 319014718988379809496913694467282698503)]
    to ⟨30, 67, 50⟩ steps 10 legal trivial typed ⟨200, 7, rfl⟩

/-- Base plus offset is an output expression. No code runs. -/
theorem witness_offset : Direct.Realized rule Shape.offset [[7], [3]] := by
  derive_frame (.feltBinOp .add) on [slot 0, slot 1] cells [(50, 7), (51, 3)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨7, 3, rfl⟩

end HairyCairoChecker.Math.StorageKey
