import HairyCairoChecker.Math.Relation
import HairyCairoSpec.Math.Unsigned

/-! # A u256 as two limbs: zero test and floor square root

`u256_is_zero` and `u256_sqrt` on the pair `[lo, hi]`.

* zero test: the first branch exactly for `[0, 0]`, otherwise the unchanged pair;
* square root: the only `r` with `r^2 ≤ lo + hi*2^128 < (r + 1)^2`, seven
  range checks. Both limbs below `2^128` are domain conditions.
-/

namespace HairyCairoChecker.Math.WordPair

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/word-pair/v1"

/-- The two operations. -/
inductive Shape where
  /-- Both limbs are zero. -/
  | isZero
  /-- Floor square root. -/
  | root
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .isZero => ["u256_is_zero"]
  | .root => ["u256_sqrt"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .isZero => .doubleIsZero
  | .root => .doubleRoot

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .isZero => doubleIsZero
  | .root => doubleRoot

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .doubleIsZero => some .isZero
  | .doubleRoot => some .root
  | _ => none

private theorem det (l : Shape) : (sem l).Deterministic := by
  cases l with
  | isZero => exact doubleIsZero_det
  | root => exact doubleRoot_det

private theorem sample (l : Shape) : ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | isZero => exact ⟨[[0, 0]], 0, _, ⟨0, 0, rfl⟩, .inl ⟨rfl, rfl, rfl⟩⟩
  | root =>
    exact ⟨[[0], [0, 0]], 0, _, ⟨0, 0, 0, rfl, by decide, by decide⟩, rfl, 0, 0, 0, 0, rfl, rfl,
      by decide, by unfold FloorRoot; decide⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value) (b : Nat)
    (ys : List Value) (pre : (sem l).pre xs) (rel : (sem l).rel b xs ys) :
    (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | isZero =>
    obtain ⟨x, y, rfl⟩ := pre
    change Option.isSome (if h : [[x, y]] = [[0, 0]] then some _ else some _) = true
    split <;> rfl
  | root =>
    obtain ⟨_, p, lo, hi, r, rfl, _, small, floor⟩ := rel
    obtain ⟨_, _, _, e, low, high⟩ := pre
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have found : Felt.ofNat' (Nat.sqrt (wideValue lo hi)) = r := by
      rw [(HairyCairoSpec.Math.Unsigned.sqrt_iff _ _).mpr floor]
      exact Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt r.isLt])
    have ok : lo.val < 2 ^ 128 ∧ hi.val < 2 ^ 128 ∧
        (Felt.ofNat' (Nat.sqrt (wideValue lo hi))).val < 2 ^ 128 ∧
        (Felt.ofNat' (Nat.sqrt (wideValue lo hi))).val * (Felt.ofNat' (Nat.sqrt (wideValue lo hi))).val ≤
          wideValue lo hi ∧
        wideValue lo hi < ((Felt.ofNat' (Nat.sqrt (wideValue lo hi))).val + 1) *
          ((Felt.ofNat' (Nat.sqrt (wideValue lo hi))).val + 1) := by
      rw [found]
      exact ⟨low, high, small, floor⟩
    change Option.isSome (dite _ (fun _ => some _) (fun _ => none)) = true
    rw [dite_eq_left_of_eq_true (eq_true ok)]
    rfl

/-- The family record. -/
def relation : Direct.Relation where
  key := "wordPair"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["u256_is_zero", "u256_sqrt"]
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
  total := fun l _ => total l

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

open Direct (slot slots codeOf)

/-- A nonzero high limb. -/
theorem witness_nonzero : Direct.Realized rule Shape.isZero [[0, 7]] := by
  derive_frame .doubleIsZero on [slots 0] cells [(50, 0), (51, 7)]
    to ⟨1001, 60, 50⟩ steps 2 legal trivial typed ⟨0, 7, rfl⟩

/-- The square root of nine with the honest hint cells. -/
theorem witness_root : Direct.Realized rule Shape.root [[200], [9, 0]] := by
  derive_frame .doubleRoot on [slot 0, slots 1]
    cells [(50, 200), (51, 9), (60, 3), (65, 3),
      (66, Felt.ofNat' 340282366920938463426481119284349108227), (67, 9), (68, 9),
      (71, Felt.ofNat' (2 ^ 127)), (79, 3), (82, 6), (83, 6),
      (200, 3), (202, Felt.ofNat' 340282366920938463426481119284349108227),
      (204, Felt.ofNat' (2 ^ 127)), (206, 6)]
    to ⟨42, 85, 50⟩ steps 30 legal trivial typed ⟨200, 9, 0, rfl, by decide, by decide⟩

end HairyCairoChecker.Math.WordPair
