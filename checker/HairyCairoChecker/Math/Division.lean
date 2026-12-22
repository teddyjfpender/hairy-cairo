import HairyCairoChecker.Math.Relation

/-! # Bounded division, generic over both bounds and the lowering

`bounded_int_div_rem<L, R>`. The registry reads exclusive bounds `N` and `D`
from the two declared ranges and picks one of three builders: three range
checks for a small divisor, a constant divisor, or four range checks with a
bound on the quotient. All of them return the natural-number quotient and
remainder. The dividend below `N` and the divisor in `(0, D)` are domain
conditions; the typing obligations have to supply them.
-/

namespace HairyCairoChecker.Math.Division

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/bounded-division/v1"

/-- The lowering chosen by the registry. -/
inductive Shape where
  /-- Three range checks. -/
  | three (n d : Nat)
  /-- The divisor type has the single value `d`. -/
  | constant (n d : Nat)
  /-- Four range checks, with the bound placed on the quotient or on a hinted choice. -/
  | four (n d : Nat) (choice : Bool) (limit : Nat)
  deriving DecidableEq, Repr

/-- Registry implementation. -/
def impl : Shape → Impl
  | .three n d => .boundedDiv n d
  | .constant n d => .constantDiv n d
  | .four n d c k => .wideDiv n d c k

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .three n d => rangedDivmod n d
  | .constant n d => constantDivmod n d
  | .four n d _ _ => fourCheckDivmod n d

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .boundedDiv n d => some (.three n d)
  | .constantDiv n d => some (.constant n d)
  | .wideDiv n d c k => some (.four n d c k)
  | _ => none

/-- Both types contain an admitted value. -/
def Legal : Shape → Prop
  | .three n d => 0 < n ∧ 1 < d
  | .constant n d => 0 < n ∧ 0 < d ∧ d < PRIME
  | .four n d _ _ => 0 < n ∧ 1 < d

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> unfold Legal <;> infer_instance

private theorem det (l : Shape) : (sem l).Deterministic := by
  cases l with
  | three n d => exact rangedDivmod_det n d
  | constant n d => exact constantDivmod_det n d
  | four n d _ _ => exact fourCheckDivmod_det n d

private theorem sample (l : Shape) (legal : Legal l) :
    ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | three n d =>
    exact ⟨[[0], [0], [1]], 0, _, ⟨0, 0, 1, rfl, legal.1, legal.2, by decide⟩, rfl,
      0, 0, 1, 0, 0, rfl, rfl, by decide, by decide⟩
  | constant n d =>
    refine ⟨[[0], [0], [⟨d, legal.2.2⟩]], 0, _, ⟨0, 0, ⟨d, legal.2.2⟩, rfl, legal.1, rfl, legal.2.1⟩, rfl,
      0, 0, ⟨d, legal.2.2⟩, 0, 0, rfl, rfl, ?_, ?_⟩
    · exact (Nat.zero_div d).symm
    · exact (Nat.zero_mod d).symm
  | four n d _ _ =>
    exact ⟨[[0], [0], [1]], 0, _, ⟨0, 0, 1, rfl, legal.1, legal.2, by decide⟩, rfl,
      0, 0, 1, 0, 0, rfl, rfl, by decide, by decide⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value)
    (pre : (sem l).pre xs) : (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | three n d =>
    obtain ⟨p, a, b, rfl, h⟩ := pre
    change Option.isSome (if h : a.val < n ∧ b.val < d ∧ 0 < b.val then some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl
  | constant n d =>
    obtain ⟨p, a, b, rfl, h⟩ := pre
    change Option.isSome (if h : a.val < n ∧ b.val = d ∧ 0 < d then some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl
  | four n d _ _ =>
    obtain ⟨p, a, b, rfl, h⟩ := pre
    change Option.isSome (if h : a.val < n ∧ b.val < d ∧ 0 < b.val then some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl

/-- The family record. -/
def relation : Direct.Relation where
  key := "division"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["bounded_int_div_rem"]
  names := fun _ => ["bounded_int_div_rem"]
  arity := fun _ => 2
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

/-- Every outcome is the natural-number division with remainder, whichever
lowering the registry picks. -/
theorem quotient (l : Shape) {b : Nat} {xs ys : List Value} (h : (sem l).rel b xs ys) :
    b = 0 ∧ ∃ p x y p' q r, xs = [[p], [x], [y]] ∧ ys = [[p'], [q], [r]] ∧
      q.val = x.val / y.val ∧ r.val = x.val % y.val := by
  cases l <;> obtain ⟨rfl, p, x, y, q, r, rfl, rfl, eq⟩ := h <;>
    exact ⟨rfl, p, x, y, _, q, r, rfl, rfl, eq⟩

open Direct (slot codeOf)

/-- 17 by 5 with three range checks. -/
theorem witness_three : Direct.Realized rule (Shape.three 100 11) [[200], [17], [5]] := by
  derive_frame (.boundedDiv 100 11) on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 17), (52, 5), (60, 3), (61, 2), (62, 15), (63, 3), (64, 2),
      (200, 2), (201, 2), (202, 3)]
    to ⟨9, 65, 50⟩ steps 7 legal (by constructor <;> decide)
    typed ⟨200, 17, 5, rfl, by decide, by decide, by decide⟩

/-- 17 by the constant 5. -/
theorem witness_constant : Direct.Realized rule (Shape.constant 100 5) [[200], [17], [5]] := by
  derive_frame (.constantDiv 100 5) on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 17), (52, 5), (60, Felt.ofNat' (2 ^ 128 - 3)), (61, 15), (62, 3), (63, 2),
      (200, 2), (201, Felt.ofNat' (2 ^ 128 - 3)), (202, 3)]
    to ⟨8, 64, 50⟩ steps 6 legal (by refine ⟨?_, ?_, ?_⟩ <;> decide)
    typed ⟨200, 17, 5, rfl, by decide, by decide, by decide⟩

/-- 17 by 5 with four range checks and a bound on the quotient. -/
theorem witness_four :
    Direct.Realized rule (Shape.four (2 ^ 90) (2 ^ 128) false (2 ^ 90)) [[200], [17], [5]] := by
  derive_frame (.wideDiv (2 ^ 90) (2 ^ 128) false (2 ^ 90)) on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 17), (52, 5), (60, 3), (61, 2),
      (62, Felt.ofNat' 340282366919700523424089227156869087235), (63, 15), (64, 3), (65, 2),
      (200, 3), (201, 2), (202, 2), (203, Felt.ofNat' 340282366919700523424089227156869087235)]
    to ⟨12, 66, 50⟩ steps 9 legal (by constructor <;> decide)
    typed ⟨200, 17, 5, rfl, by decide, by decide, by decide⟩

end HairyCairoChecker.Math.Division
