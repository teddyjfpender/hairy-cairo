/-! # Independent source meanings for two entire finite input domains

These definitions have no imports. Names, type IDs, code, test outputs and
domain coverage are never read from the artifact under verification.
-/

namespace HairyCairoSpec.Source.FiniteSource

/-- An explicitly finite open entry and its closed caller. Arguments are
scalars and the single result is represented by all its cells in order.
The open encoding must distinguish every legal input. -/
structure Spec (I : Type) where
  /-- Exact accepted file contents. -/
  text : ByteArray
  /-- All inputs to the open entry. -/
  inputs : List I
  /-- The open entry must actually have a legal input. -/
  inhabited : Nonempty I
  /-- Checking a strict subset of the domain cannot establish this obligation. -/
  covers : ∀ i, i ∈ inputs
  /-- Arguments in source declaration order. -/
  encode : I → List Nat
  /-- No two inputs can be tested as the same invocation. -/
  distinct : ∀ a b, encode a = encode b → a = b
  /-- The full result of each invocation. The caller is represented by none. -/
  result : Option I → List Nat

variable {I : Type}

/-- Always include the closed caller, even if its result coincides with an open case. -/
def Spec.calls (s : Spec I) := none :: s.inputs.map some

theorem Spec.complete (s : Spec I) (i : Option I) : i ∈ s.calls := by
  cases i with
  | none => exact .head _
  | some x => exact .tail _ (List.mem_map.mpr ⟨x, s.covers x, rfl⟩)

private def booleanText := r#"#[inline(never)]
fn mix(a: bool, b: bool) -> (felt252, felt252, felt252) {
    ((a & b).into(), (a | b).into(), (a ^ b).into())
}

fn main() -> ((felt252, felt252, felt252), (felt252, felt252, felt252)) {
    (mix(false, true), mix(true, true))
}
"#.toUTF8

/-- The three source operators, in order, interpreted on Lean Booleans. -/
def mix (a b : Bool) := [(a && b).toNat, (a || b).toNat, (xor a b).toNat]

/-- Check the truth table independently of the operator implementation. -/
theorem table : [mix false false, mix false true, mix true false, mix true true] =
    [[0, 0, 0], [0, 1, 1], [0, 1, 1], [1, 1, 0]] := by decide

/-- Both operands matter even though the operators are commutative. -/
def boolean : Spec (Bool × Bool) where
  text := booleanText
  inputs := [(false, false), (false, true), (true, false), (true, true)]
  inhabited := ⟨false, false⟩
  covers := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  encode ab := [ab.1.toNat, ab.2.toNat]
  distinct := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  result
    | some (a, b) => mix a b
    | none => mix false true ++ mix true true

private def boundedText (current : Bool) : ByteArray :=
  let header := r##"#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, upcast};

"##
  -- Cairo keyword in source data. Follow the spelling in Source.Reader so
  -- the textual Lean FFI lint needs no exception for this file.
  let external := "ex" ++ "tern "
  let allow := if current then "#[allow(extern_outside_corelib)]\n" else ""
  let body := external ++ r#"fn bounded_int_wrap_non_zero<T>(a: T) -> NonZero<T> nopanic;

#[inline(never)]
fn known(x: BoundedInt<1, 42>) -> felt252 {
    let y: NonZero<BoundedInt<1, 42>> = bounded_int_wrap_non_zero(x);
    upcast::<BoundedInt<1, 42>, felt252>(y.into())
}

fn main() -> felt252 {
    known(17)
}
"#
  (header ++ allow ++ body).toUTF8

/-- A proof that wrapping and unwrapping the positive value is defined. -/
def positive (i : Fin 42) : {n : Nat // 1 ≤ n ∧ n ≤ 42} := ⟨i.val + 1, by omega⟩

/-- Coverage is exactly the closed interval of the declared source type. -/
theorem interval (n : Nat) : (∃ i, (positive i).val = n) ↔ 1 ≤ n ∧ n ≤ 42 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (positive i).property
  · intro h
    exact ⟨⟨n - 1, by omega⟩, by simp [positive]; omega⟩

/-- Wrapping a positive integer and widening it to a field element preserves it. -/
def bounded (current : Bool) : Spec (Fin 42) where
  text := boundedText current
  inputs := List.finRange 42
  inhabited := ⟨0⟩
  covers := by intro i; simp
  encode i := [(positive i).val]
  distinct := by intro a b; simp [positive, Fin.ext_iff]
  result
    | some i => [(positive i).val]
    | none => [17]

end HairyCairoSpec.Source.FiniteSource
