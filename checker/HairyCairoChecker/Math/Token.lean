import HairyCairoChecker.Math.Relation

/-! # Nullable pointers, packed quadruples and coupons as cells

* `null<T>`: the cell zero;
* `match_nullable<T>` and `qm31_is_zero`: the first branch exactly for the
  cell zero, otherwise the unchanged nonzero cell;
* `qm31_const<a, b, c, d>`: the cell `a + 2^36*(b + 2^36*(c + 2^36*d))` for
  the four coefficients the declaration names, each below `2^31 - 1`;
* `coupon_buy<F>` returns a value without cells and `coupon_refund<F>`
  consumes a value without results.

A coupon's price belongs to the gas analysis, and that a nonzero nullable
cell is a valid box belongs to typing.
-/

namespace HairyCairoChecker.Math.Token

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/cell-token/v1"

/-- The operations. -/
inductive Shape where
  /-- Null pointer. -/
  | null
  /-- Zero test on a nullable pointer, or on a packed quadruple. -/
  | isZero (nullable : Bool)
  /-- Packed literal with this cell. -/
  | packed (cell : Int)
  /-- Prepaid call token. -/
  | buy
  /-- Return the token. -/
  | refund
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .null => ["null"]
  | .isZero true => ["match_nullable"]
  | .isZero false => ["qm31_is_zero"]
  | .packed _ => ["qm31_const"]
  | .buy => ["coupon_buy"]
  | .refund => ["coupon_refund"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .null => .const 0
  | .isZero _ => .feltIsZero
  | .packed c => .const c
  | .buy => .constCells []
  | .refund => .drop

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .null => felt252Const 0
  | .isZero _ => felt252IsZero
  | .packed c => felt252Const c
  | .buy => constCells []
  | .refund => dropValue

/-- The layout behind a registry selection. The generic name separates
operations that share a builder. -/
def select (name : String) : Impl → Option Shape
  | .const c => some (if name = "qm31_const" then .packed c else .null)
  | .feltIsZero => some (.isZero (name == "match_nullable"))
  | .constCells _ => some .buy
  | .drop => some .refund
  | _ => none

private theorem det (l : Shape) : (sem l).Deterministic := by
  cases l with
  | null => exact felt252Const_det _
  | isZero _ => exact felt252IsZero_det
  | packed c => exact felt252Const_det c
  | buy => exact constCells_det _
  | refund => exact dropValue_det

private theorem sample (l : Shape) : ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | null => exact ⟨[], 0, _, rfl, rfl, rfl, rfl⟩
  | isZero _ => exact ⟨[[0]], 0, _, ⟨0, rfl⟩, 0, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | packed c => exact ⟨[], 0, _, rfl, rfl, rfl, rfl⟩
  | buy => exact ⟨[], 0, _, rfl, rfl, rfl, rfl⟩
  | refund => exact ⟨[[]], 0, _, ⟨[], rfl⟩, rfl, ⟨[], rfl⟩, rfl⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value)
    (pre : (sem l).pre xs) : (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | null => cases pre; rfl
  | isZero _ =>
    obtain ⟨x, rfl⟩ := pre
    change Option.isSome (if h : x = 0 then some _ else some _) = true
    split <;> rfl
  | packed c => cases pre; rfl
  | buy => cases pre; rfl
  | refund => obtain ⟨x, rfl⟩ := pre; rfl

/-- The family record. -/
def relation : Direct.Relation where
  key := "token"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["null", "match_nullable", "qm31_is_zero", "qm31_const", "coupon_buy", "coupon_refund"]
  names := names
  arity := fun l => match l with | .isZero false => 0 | .packed _ => 4 | _ => 1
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

open Direct (slot slots codeOf)

/-- The null pointer is an immediate output. No code runs. -/
theorem witness_null : Direct.Realized rule Shape.null [] := by
  derive_frame (.const 0) on [] cells [] to ⟨1, 60, 50⟩ steps 0 legal trivial typed rfl

/-- A nonzero cell takes the second branch, under either name. -/
theorem witness_nonzero (nullable : Bool) : Direct.Realized rule (Shape.isZero nullable) [[9]] := by
  derive_frame .feltIsZero on [slot 0] cells [(50, 9)]
    to ⟨1001, 60, 50⟩ steps 1 legal trivial typed ⟨9, rfl⟩

/-- The coefficients (1, 2, 0, 0). No code runs. -/
theorem witness_packed : Direct.Realized rule (Shape.packed (1 + 2 ^ 36 * 2)) [] := by
  derive_frame (.const (1 + 2 ^ 36 * 2)) on [] cells []
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed rfl

/-- A coupon has no cells. No code runs. -/
theorem witness_buy : Direct.Realized rule Shape.buy [] := by
  derive_frame (.constCells []) on [] cells [] to ⟨1, 60, 50⟩ steps 0 legal trivial typed rfl

/-- Its refund returns nothing. No code runs. -/
theorem witness_refund : Direct.Realized rule Shape.refund [[]] := by
  derive_frame .drop on [[]] cells [] to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨[], rfl⟩

end HairyCairoChecker.Math.Token
