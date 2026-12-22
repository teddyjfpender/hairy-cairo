import HairyCairoChecker.Math.Relation

/-! # Gas reserves as counters

`gas_reserve_create` splits a counter `x` into `x - y` and a reserve `y`
exactly when `y ≤ x`, otherwise it returns `x`, with one range check. Both
operands below `2^128` are domain conditions. `gas_reserve_utilize` returns
the field sum of counter and reserve. Whether the sum stays below `2^128`
and how the amounts enter a function's balance belong to the gas analysis.
-/

namespace HairyCairoChecker.Math.Reserve

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/gas-reserve/v1"

/-- The two operations. -/
inductive Shape where
  /-- Set gas aside. -/
  | create
  /-- Put it back. -/
  | utilize
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .create => ["gas_reserve_create"]
  | .utilize => ["gas_reserve_utilize"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .create => .gasReserveCreate
  | .utilize => .feltBinOp .add

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .create => gasReserveCreate
  | .utilize => felt252BinOp CellOp.add.fn

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .gasReserveCreate => some .create
  | .feltBinOp _ => some .utilize
  | _ => none

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value)
    (pre : (sem l).pre xs) : (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | create =>
    obtain ⟨p, x, y, rfl, bound⟩ := pre
    change Option.isSome (if h : x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 then
      if enough : y.val ≤ x.val then some _ else some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true bound)]
    split <;> rfl
  | utilize => obtain ⟨x, y, rfl⟩ := pre; rfl

/-- The family record. -/
def relation : Direct.Relation where
  key := "reserve"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["gas_reserve_create", "gas_reserve_utilize"]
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
  det := fun l _ => by
    cases l with
    | create => exact gasReserveCreate_det
    | utilize => exact felt252BinOp_det _
  sample := fun l _ => by
    cases l with
    | create =>
      exact ⟨[[0], [0], [0]], 0, _, ⟨0, 0, 0, rfl, by decide, by decide⟩, 0, 0, 0, rfl,
        .inl ⟨rfl, Nat.le_refl _, rfl⟩⟩
    | utilize => exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl⟩, rfl, 0, 0, rfl, rfl⟩
  total := fun l _ R fresh xs _ _ pre _ => total l R fresh xs pre

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

open Direct (slot codeOf)

/-- Five of seventeen units are set aside. -/
theorem witness_create : Direct.Realized rule Shape.create [[200], [17], [5]] := by
  derive_frame .gasReserveCreate on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 17), (52, 5), (60, 1), (61, 12), (200, 12)]
    to ⟨10, 62, 50⟩ steps 3 legal trivial typed ⟨200, 17, 5, rfl, by decide, by decide⟩

/-- They are returned as an output expression. No code runs. -/
theorem witness_utilize : Direct.Realized rule Shape.utilize [[12], [5]] := by
  derive_frame (.feltBinOp .add) on [slot 0, slot 1] cells [(50, 12), (51, 5)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨12, 5, rfl⟩

end HairyCairoChecker.Math.Reserve
