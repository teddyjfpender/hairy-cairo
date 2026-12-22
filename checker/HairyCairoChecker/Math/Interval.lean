import HairyCairoChecker.Math.Relation

/-! # Integer ranges, comparison with a constant and index enumerations

`int_range_try_new<T>`, `int_range_pop_front<T>`, `bounded_int_constrain<T, B>`
and `enum_from_bounded_int<E>`. Integers are the signed readings `asInt` of
one cell.

* range from `x` and `y` at a distance below `2^128`: `[x, y]` when `x ≤ y`,
  otherwise the empty `[y, y]` on the second branch, one range check;
* front of a range: nothing exactly when both ends are the same cell,
  otherwise `[x + 1, y]` and `x`;
* comparison with the constant `B` the declaration names, for a value at
  least `-2^128`, one range check;
* index `x` below the number `n` of empty variants: `x` itself for `n ≤ 2`,
  else the jump-table selector of variant `x`.

The operand hypotheses are domain conditions of the rule. That an operand
really is a value of `T` is left to the typing obligations.
-/

namespace HairyCairoChecker.Math.Interval

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/integer-interval/v1"

/-- The operation with the constant or count chosen by the registry. -/
inductive Shape where
  /-- Build a range from its ends. -/
  | make
  /-- Take the first element. -/
  | pop
  /-- Compare with a constant. -/
  | constrain (bound : Int)
  /-- Selector of an empty variant. -/
  | index (n : Nat)
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .make => ["int_range_try_new"]
  | .pop => ["int_range_pop_front"]
  | .constrain _ => ["bounded_int_constrain"]
  | .index _ => ["enum_from_bounded_int"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .make => .intRangeTryNew
  | .pop => .intRangePop
  | .constrain b => .constrainInt b
  | .index n => .indexEnum n

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .make => intRangeTryNew
  | .pop => intRangePop
  | .constrain b => constrainInt b
  | .index n => indexEnum n

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .intRangeTryNew => some .make
  | .intRangePop => some .pop
  | .constrainInt b => some (.constrain b)
  | .indexEnum n => some (.index n)
  | _ => none

/-- An index needs at least one variant. -/
def Legal : Shape → Prop
  | .index n => 0 < n
  | _ => True

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> unfold Legal <;> infer_instance

private theorem det (l : Shape) : (sem l).Deterministic := by
  cases l with
  | make => exact intRangeTryNew_det
  | constrain b => exact constrainInt_det b
  | pop =>
    rintro vs b b' ws ws' - ⟨x, y, rfl, h⟩ ⟨x', y', e, h'⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases h with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;> rcases h' with ⟨rfl, c', rfl⟩ | ⟨rfl, c', rfl⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd c c' | exact absurd c' c
  | index n =>
    rintro vs b b' ws ws' - ⟨rfl, x, rfl, rfl⟩ ⟨rfl, x', e, rfl⟩
    simp only [List.cons.injEq, and_true] at e
    subst e
    exact ⟨rfl, rfl⟩

private theorem sample (l : Shape) (legal : Legal l) :
    ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | make =>
    exact ⟨[[0], [0], [0]], 0, _, ⟨0, 0, 0, rfl, by unfold Near; decide⟩, 0, 0, 0, rfl,
      .inl ⟨rfl, Int.le_refl _, rfl⟩⟩
  | pop => exact ⟨[[0, 0]], 0, _, ⟨0, 0, rfl⟩, 0, 0, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | constrain b =>
    have typed : (constrainInt b).pre [[0], [0]] := ⟨0, 0, rfl, by unfold machineInteger; decide⟩
    by_cases h : asInt 0 < b
    · exact ⟨_, 0, _, typed, 0, 0, rfl, rfl, .inl ⟨rfl, h⟩⟩
    · exact ⟨_, 1, _, typed, 0, 0, rfl, rfl, .inr ⟨rfl, Int.not_lt.mp h⟩⟩
  | index n => exact ⟨[[0]], 0, _, ⟨0, rfl, legal⟩, rfl, 0, rfl, rfl⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value)
    (pre : (sem l).pre xs) : (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | make =>
    obtain ⟨p, x, y, rfl, near⟩ := pre
    unfold Near at near
    change Option.isSome (if h : -((2 ^ 128 : Nat) : Int) < asInt y - asInt x ∧
        asInt y - asInt x < (2 ^ 128 : Nat) then
      if low : asInt y < asInt x then some _ else some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true near)]
    split <;> rfl
  | pop =>
    obtain ⟨x, y, rfl⟩ := pre
    change Option.isSome (if h : x = y then some _ else some _) = true
    split <;> rfl
  | constrain b =>
    obtain ⟨p, x, rfl, bound⟩ := pre
    unfold machineInteger at bound
    change Option.isSome (if h : -(2 ^ 128) ≤ asInt x then
      if low : asInt x < b then some _ else some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true bound)]
    split <;> rfl
  | index n =>
    obtain ⟨x, rfl, bound⟩ := pre
    change Option.isSome (if h : x.val < n then some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true bound)]
    rfl

/-- The family record. -/
def relation : Direct.Relation where
  key := "interval"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["int_range_try_new", "int_range_pop_front", "bounded_int_constrain",
    "enum_from_bounded_int"]
  names := names
  arity := fun l => match l with | .constrain _ => 2 | _ => 1
  select := select
  Legal := Legal
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  det := fun l _ => det l
  sample := sample
  total := fun l _ R fresh xs _ _ pre _ => total l R fresh xs pre

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

open Direct (slot slots codeOf)

/-- The range from 3 to 5. -/
theorem witness_make : Direct.Realized rule Shape.make [[200], [3], [5]] := by
  derive_frame .intRangeTryNew on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 3), (52, 5), (60, 2), (61, 1), (200, 2)]
    to ⟨10, 62, 50⟩ steps 3 legal trivial typed ⟨200, 3, 5, rfl, by unfold Near; decide⟩

/-- Reversed ends give the empty range `[3, 3]` on the second branch. -/
theorem witness_make_reversed : Direct.Realized rule Shape.make [[200], [5], [3]] := by
  derive_frame .intRangeTryNew on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 5), (52, 3), (60, -2), (61, 0),
      (62, Felt.ofNat' (2 ^ 128 - 2)), (200, Felt.ofNat' (2 ^ 128 - 2))]
    to ⟨1001, 63, 50⟩ steps 5 legal trivial typed ⟨200, 5, 3, rfl, by unfold Near; decide⟩

/-- First element of the range from 3 to 5. -/
theorem witness_pop : Direct.Realized rule Shape.pop [[3, 5]] := by
  derive_frame .intRangePop on [slots 0] cells [(50, 3), (51, 5), (60, 2)]
    to ⟨1001, 61, 50⟩ steps 2 legal trivial typed ⟨3, 5, rfl⟩

/-- The value 3 is below the constant 5. -/
theorem witness_constrain : Direct.Realized rule (Shape.constrain 5) [[200], [3]] := by
  derive_frame (.constrainInt 5) on [slot 0, slot 1]
    cells [(50, 200), (51, 3), (60, 1), (61, Felt.ofNat' (2 ^ 128 - 2)), (200, Felt.ofNat' (2 ^ 128 - 2))]
    to ⟨11, 62, 50⟩ steps 3 legal trivial typed ⟨200, 3, rfl, by unfold machineInteger; decide⟩

/-- Selector of variant one of a three-variant enum. -/
theorem witness_index : Direct.Realized rule (Shape.index 3) [[1]] := by
  derive_frame (.indexEnum 3) on [slot 0]
    cells [(50, 1), (60, Felt.ofInt 1809251394333065606848661391547535052811553607665798349986546028067936010239)]
    to ⟨3, 61, 50⟩ steps 1 legal (Nat.succ_pos 2) typed ⟨1, rfl, by decide⟩

end HairyCairoChecker.Math.Interval
