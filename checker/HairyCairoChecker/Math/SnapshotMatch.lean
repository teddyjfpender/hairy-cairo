import HairyCairoChecker.Math.Relation

/-! # Legacy match on an enum snapshot, generic over the variant widths

`enum_snapshot_match<E>` with one, two or more variants. The enum is a
selector cell followed by a body as wide as the widest variant. The branch
is the variant whose selector is present and the result is the last cells of
the body, as many as the variant has. The unused cells before them are
arbitrary: nothing here says that they are zero, that the payload is a valid
value of its type, or who owns it. Domain: a selector of some variant and a
body of the declared width.
-/

namespace HairyCairoChecker.Math.SnapshotMatch

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/snapshot-match/v1"

/-- The lowering chosen by the registry. -/
inductive Shape where
  /-- A single variant, without code. -/
  | one (n : Nat)
  /-- One conditional jump. -/
  | two (n l r : Nat)
  /-- A jump table with its displacements. -/
  | many (n : Nat) (sizes : List Nat) (table : List Int)
  deriving DecidableEq, Repr

/-- Registry implementation. -/
def impl : Shape → Impl
  | .one n => .enumMatchOne n
  | .two n l r => .enumMatch n l r
  | .many n sizes table => .enumMatchN n sizes table

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .one n => enumMatchOne n
  | .two n l r => enumMatch2 n l r
  | .many n sizes _ => enumMatchN n sizes

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .enumMatchOne n => some (.one n)
  | .enumMatch n l r => some (.two n l r)
  | .enumMatchN n sizes table => some (.many n sizes table)
  | _ => none

/-- A table needs three variants and selectors that do not wrap. -/
def Legal : Shape → Prop
  | .many _ sizes _ => 2 < sizes.length ∧ sizes.length < 2 ^ 30
  | _ => True

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> unfold Legal <;> infer_instance

private theorem det (l : Shape) (legal : Legal l) : (sem l).Deterministic := by
  cases l with
  | one n => exact enumMatchOne_det n
  | two n l r => exact enumMatch2_det n l r
  | many n sizes _ => exact enumMatchN_det n sizes (Nat.lt_trans legal.2 (by decide))

private theorem sample (l : Shape) (legal : Legal l) :
    ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | one n =>
    exact ⟨[0 :: List.replicate n 0], 0, _, ⟨_, rfl, List.length_replicate⟩,
      rfl, _, rfl, List.length_replicate, rfl⟩
  | two n l r =>
    exact ⟨[0 :: List.replicate n 0], 0, _, ⟨0, _, rfl, List.length_replicate, .inl rfl⟩,
      0, _, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | many n sizes _ =>
    have some : 0 < sizes.length := by have := legal.1; omega
    exact ⟨[Felt.ofInt (longSelector sizes.length 0) :: List.replicate n 0], 0, _,
      ⟨_, _, rfl, List.length_replicate, 0, some, rfl⟩, _, _, rfl, some, rfl, rfl⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value)
    (pre : (sem l).pre xs) : (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | one n =>
    obtain ⟨v, rfl, len⟩ := pre
    change Option.isSome (if h : (0 : Felt) = 0 ∧ v.length = n then some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, len⟩)]
    rfl
  | two n l r =>
    obtain ⟨x, v, rfl, len, tag⟩ := pre
    change Option.isSome (if h : v.length = n ∧ x = 0 then some _
      else if h' : v.length = n ∧ x = 1 then some _ else none) = true
    split
    · rfl
    · next no =>
      rw [dite_eq_left_of_eq_true (eq_true ⟨len, tag.resolve_left fun z => no ⟨len, z⟩⟩)]
      rfl
  | many n sizes table =>
    obtain ⟨x, v, rfl, len, k, small, tag⟩ := pre
    exact Executable.table_total R fresh table len small tag

/-- The family record. -/
def relation : Direct.Relation where
  key := "snapshotMatch"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["enum_snapshot_match"]
  names := fun _ => ["enum_snapshot_match"]
  arity := fun _ => 1
  select := select
  Legal := Legal
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  det := det
  sample := sample
  total := fun l _ R fresh xs _ _ pre _ => total l R fresh xs pre

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

open Direct (codeOf)

private def refs : List RefExpr := [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩]]

/-- A single two-cell variant. No code runs. -/
theorem witness_one : Direct.Realized rule (Shape.one 2) [[0, 7, 8]] := by
  derive_frame (.enumMatchOne 2) on refs cells [(51, 7), (52, 8)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨[7, 8], rfl, rfl⟩

/-- The one-cell second variant behind a nonzero unused cell. -/
theorem witness_two : Direct.Realized rule (Shape.two 2 2 1) [[1, 9, 8]] := by
  derive_frame (.enumMatch 2 2 1) on refs cells [(50, 1), (51, 9), (52, 8)]
    to ⟨1001, 60, 50⟩ steps 1 legal trivial typed ⟨1, [9, 8], rfl, rfl, .inr rfl⟩

/-- The middle variant of three goes through the second table entry. -/
theorem witness_many :
    Direct.Realized rule (Shape.many 2 [2, 1, 0] [1000, 1000]) [[3, 9, 8]] := by
  derive_frame (.enumMatchN 2 [2, 1, 0] [1000, 1000]) on refs cells [(50, 3), (51, 9), (52, 8)]
    to ⟨1004, 60, 50⟩ steps 2 legal (by constructor <;> decide)
    typed ⟨3, [9, 8], rfl, rfl, 1, by decide, by decide⟩

end HairyCairoChecker.Math.SnapshotMatch
