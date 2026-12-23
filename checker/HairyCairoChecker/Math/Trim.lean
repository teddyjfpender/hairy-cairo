import HairyCairoChecker.Math.DirectRun

/-! # Trimming one endpoint of an integer interval, generic over its layout

`bounded_int_trim_max<T>` and `bounded_int_trim_min<T>` on any integer
type `T` with value range `[lo, hi)`, `-2^128 ≤ lo < hi ≤ 2^128`. The
trimmed value is `hi - 1` or `lo`. For every integer `z` of the interval
the first branch is taken exactly when `z` is the trimmed value, with no
outputs. Otherwise the operand is returned unchanged and lies in the
remaining interval. The operand may sit at any FP or AP offset and the
second exit may be any displacement (`trimImpl_sound`).
-/

namespace HairyCairoChecker.Math.Trim

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/bounded-trim/v1"

/-- The interval and the trimmed end. -/
structure Shape where
  /-- Least value. -/
  lo : Int
  /-- Exclusive upper end. -/
  hi : Int
  /-- Trim the greatest value. -/
  max : Bool
  deriving DecidableEq, Repr

/-- The trimmed value. -/
def Shape.t (l : Shape) : Int := if l.max then l.hi - 1 else l.lo

/-- Exact generic name of each end. -/
def name (max : Bool) : String := if max then "bounded_int_trim_max" else "bounded_int_trim_min"

/-- The value range of the single type argument, as the registry reads it. -/
def interval (p : V1.Sierra) (d : V1.Decl) : Option (Int × Int) :=
  d.args.head? >>= V1.typeArg >>= p.rangeOf

/-- Recover the interval and end from the declaration. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (_ : V1.ImplCtx) : Option Shape := do
  let (lo, hi) ← interval p d
  if d.generic = name true then some ⟨lo, hi, true⟩
  else if d.generic = name false then some ⟨lo, hi, false⟩
  else none

/-- One type argument with exactly this range. -/
def Nominal (p : V1.Sierra) (d : V1.Decl) (l : Shape) : Prop :=
  d.generic = name l.max ∧ d.args.length = 1 ∧ interval p d = some (l.lo, l.hi)

/-- A nonempty interval whose integers have distinct field encodings. -/
def Legal (l : Shape) : Prop := -(2^128) ≤ l.lo ∧ l.lo < l.hi ∧ l.hi ≤ 2^128

/-- The remaining interval after trimming. -/
def Remaining (l : Shape) (z : Int) : Prop :=
  if l.max then l.lo ≤ z ∧ z < l.hi - 1 else l.lo < z ∧ z < l.hi

/-- Branch and output for every integer of the interval. -/
def Law (l : Shape) (xs : List Value) (b : Nat) (ys : List Value) : Prop :=
  (b = 0 → ys = []) ∧ (b = 1 → ys = xs) ∧
    ∀ z, l.lo ≤ z → z < l.hi → xs = [[Felt.ofInt z]] → (b = 0 ↔ z = l.t) ∧ (b = 1 → Remaining l z)

private theorem encode {l : Shape} (legal : Legal l) {z : Int} (lo : l.lo ≤ z) (hi : z < l.hi) :
    Felt.ofInt z = Felt.ofInt l.t ↔ z = l.t := by
  constructor
  · intro e
    have t1 : l.lo ≤ l.t := by unfold Shape.t; split <;> omega
    have t2 : l.t < l.hi := by unfold Shape.t; split <;> omega
    have := congrArg asInt e
    unfold Legal at legal
    rwa [asInt_ofInt (by omega) (by omega), asInt_ofInt (by omega) (by omega)] at this
  · intro e; rw [e]

private theorem run (R : RunContext) (fresh : Felt) (t : Int) (x : Felt) :
    Executable.run R fresh (.trim t) [[x]] =
      some (if x = Felt.ofInt t then (0, []) else (1, [[x]])) := by
  have code : Executable.step R fresh (.trim t) [[x]] =
      if h : x = Felt.ofInt t then some ⟨0, [], ⟨x, rfl⟩, ⟨x, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
      else some ⟨1, [[x]], ⟨x, rfl⟩, ⟨x, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩ := rfl
  rw [Executable.run, code]
  split <;> rfl

/-- The family record. -/
def rule : Direct.Rule where
  key := "trim"
  names := [name true, name false]
  version := version
  L := Shape
  deq := inferInstance
  specialize := specialize
  Nominal := Nominal
  nominal := fun _ _ _ => by unfold Nominal; infer_instance
  Legal := Legal
  legal := fun _ => by unfold Legal; infer_instance
  impl := fun l => .trim l.t
  sem := fun l => boundedTrim l.t
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  exact := true
  det := fun l _ _ => boundedTrim_det l.t
  Dom := fun _ xs => ∃ x, xs = [[x]]
  dom := fun _ _ _ _ _ pre _ => pre
  inhabited := fun _ _ => ⟨[[0]], 0, rfl⟩
  total := fun l _ R fresh _ ⟨x, e⟩ => by
    rw [e, run]
    rfl
  Law := Law
  law := fun l legal xs b ys _ rel => by
    obtain ⟨x, rfl, h⟩ := rel
    rcases h with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩
    · refine ⟨fun _ => rfl, nofun, fun z lo hi e => ?_⟩
      simp only [List.cons.injEq, and_true] at e
      subst e
      exact ⟨⟨fun _ => (encode legal lo hi).mp hx, fun _ => rfl⟩, nofun⟩
    · refine ⟨nofun, fun _ => rfl, fun z lo hi e => ?_⟩
      simp only [List.cons.injEq, and_true] at e
      subst e
      have ne : z ≠ l.t := fun eq => hx ((encode legal lo hi).mpr eq)
      refine ⟨⟨nofun, fun eq => absurd eq ne⟩, fun _ => ?_⟩
      unfold Remaining
      unfold Shape.t at ne
      split <;> rename_i m <;> simp only [m, ite_true, ite_false, Bool.false_eq_true] at ne <;> omega

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

/-- Standalone execution of `bounded_int_trim_max<u8>` at a non-trimmed operand. -/
theorem witness_max : Direct.Realized rule ⟨0, 256, true⟩ [[5]] := by
  refine Direct.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩]]) (s := ⟨1, 12, 10⟩) (t := ⟨1001, 13, 10⟩)
    (n := 2) (mem := Direct.image (trimCode 255 ⟨.fp, 0⟩ 1000) [(10, 5), (12, 5 - Felt.ofInt 255)])
    (by change Legal _; unfold Legal; decide) rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨5, rfl⟩, by simp [RcHyp],
      fun _ => rfl⟩ ?_ (by decide)
  derive_family (trimCode 255 ⟨.fp, 0⟩ 1000)

/-- Standalone execution of `bounded_int_trim_min<u8>` at a non-trimmed operand. -/
theorem witness_min : Direct.Realized rule ⟨0, 256, false⟩ [[5]] := by
  refine Direct.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩]]) (s := ⟨1, 12, 10⟩) (t := ⟨1001, 12, 10⟩)
    (n := 1) (mem := Direct.image (trimCode 0 ⟨.fp, 0⟩ 1000) [(10, 5)])
    (by change Legal _; unfold Legal; decide) rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨5, rfl⟩, by simp [RcHyp],
      fun _ => rfl⟩ ?_ (by decide)
  derive_family (trimCode 0 ⟨.fp, 0⟩ 1000)

end HairyCairoChecker.Math.Trim
