import HairyCairoSpec.Math.Composite

/-! # Unboxed nominal sum elimination

An input carries the whole enum's ID, a natural selector and a complete
right-aligned body. Inactive cells are arbitrary. The branch determines
the exact nominal output and payload extent, including empty variants.
-/

namespace HairyCairoSpec.Math.Inspect

open Composite

/-- The snapshot-specific declaration costs the same as an ordinary match. -/
def snapshotVersion := "hc-math/enum-snapshot/v1"

/-- Immediate arms, after applying snapshot normalization when applicable. -/
structure Layout where
  /-- The concrete operand type. -/
  id : Nat
  /-- Result type and width in branch order. -/
  arms : List Slot
  /-- Modern multiway dispatch chooses a binary path. -/
  modern : Bool
  deriving DecidableEq, Repr

/-- Number of nonempty or empty payload alternatives. -/
def Layout.count (l : Layout) := l.arms.length

/-- Exact order, preserving distinct empty variants. -/
def Layout.widths (l : Layout) := l.arms.map Prod.snd

/-- Largest member width, excluding the selector. -/
def Layout.capacity (l : Layout) := l.widths.foldl max 0

/-- The standalone argument frame must fit even at its furthest cell. -/
def Fits (l : Layout) : Prop := 0 < l.count ∧ l.count ≤ 127 ∧ l.capacity + 1 ≤ 32767

instance (l : Layout) : Decidable (Fits l) := by unfold Fits; infer_instance

/-- Only used with a checked in-range index. -/
def Layout.arm (l : Layout) (k : Nat) := l.arms.getD k (0,0)

private theorem max_bound (xs : List Nat) (b : Nat) :
    b ≤ xs.foldl max b ∧ ∀ x ∈ xs, x ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨prior,later⟩ := ih (max b a)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) prior,?_⟩
    intro x member
    rcases List.mem_cons.mp member with rfl|m
    · exact Nat.le_trans (Nat.le_max_right ..) prior
    · exact later x m

variable {l : Layout} {k : Nat}

theorem member (hk : k < l.count) : l.arms[k]? = some (l.arm k) ∧
    l.widths.getD k 0 = (l.arm k).2 ∧ (l.arm k).2 ≤ l.capacity := by
  have idx : k < l.arms.length := hk
  have h : l.arm k = l.arms[k] := by simp [Layout.arm,List.getElem?_eq_getElem idx]
  rw [h]
  refine ⟨List.getElem?_eq_getElem idx,?_,?_⟩
  · simp [Layout.widths,List.getElem?_eq_getElem idx]
  · exact (max_bound l.widths 0).2 _ (List.mem_map_of_mem (List.getElem_mem idx))

/-- For a binary search over ordinal indices, a one chooses the lower
group and a zero chooses the upper group. No inactive cell is inspected. -/
def path (count index : Nat) : List Nat :=
  if count < 2 then []
  else
    let half := count / 2
    if index < half then 1 :: path half index
    else 0 :: path (count - half) (index - half)
termination_by count

/-- Scratch cells for a constructive execution. Arbitrary exiting executions
are not required to use these particular witness values. -/
def choices (l : Layout) (k : Nat) : List Nat :=
  if l.modern && 2 < l.count then path l.count k else []

/-- The exact path length, including the final jump for nonzero long arms. -/
def steps (l : Layout) (k : Nat) : Nat :=
  if l.count = 1 then 0 else if l.count = 2 then 1
  else (choices l k).length + if k = 0 then 1 else 2

/-- The full branch observation. -/
structure Effect (α : Type) where
  /-- Exact variant index. -/
  branch : Nat
  /-- Nominal arm type and ordered payload. -/
  output : Nat × List α
  /-- Consumed temporary cells. -/
  advance : Nat
  /-- All executed instructions. -/
  cost : Nat
  deriving DecidableEq, Repr

variable {α : Type}

/-- Ignore precisely the unused prefix of the body. -/
def answer (l : Layout) (k : Nat) (body : List α) : Effect α :=
  let m := l.arm k
  ⟨k,(m.1,body.drop (l.capacity - m.2)),(choices l k).length,steps l k⟩

theorem width (hk : k < l.count) {body : List α} (len : body.length = l.capacity) :
    Struct.stamp (answer l k body).output = l.arm k := by
  have fit := (member hk).2.2
  simp [Struct.stamp,answer,len,Nat.sub_sub_self fit]

/-- Reject selectors that do not represent a constructor of this type. -/
def decode (l : Layout) (tag : Nat) : Option Nat :=
  (List.range l.count).find? fun i => selector l.count i == tag

theorem decode_iff (l : Layout) (tag k : Nat) :
    decode l tag = some k ↔ k < l.count ∧ selector l.count k = tag := by
  constructor
  · intro h
    unfold decode at h
    have selected := List.find?_some h
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),eq_of_beq selected⟩
  · rintro ⟨hk,rfl⟩
    unfold decode
    cases h : (List.range l.count).find? _ with
    | none =>
      exact False.elim ((List.find?_eq_none.mp h) k (List.mem_range.mpr hk) (by simp))
    | some j =>
      have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
      have selected := List.find?_some h
      exact congrArg some ((distinct hj hk).mp (eq_of_beq selected))

/-- Executable mathematical rule for the original type, tag and body. -/
def run (l : Layout) (id tag : Nat) (body : List α) : Option (Effect α) :=
  if Fits l ∧ id = l.id ∧ body.length = l.capacity then
    (decode l tag).map fun i => answer l i body
  else none

theorem run_iff (l : Layout) (id tag : Nat) (body : List α) (e : Effect α) :
    run l id tag body = some e ↔ Fits l ∧ id = l.id ∧ body.length = l.capacity ∧
      ∃ i, i < l.count ∧ selector l.count i = tag ∧ answer l i body = e := by
  unfold run
  split <;> simp_all [Option.map_eq_some_iff,decode_iff,and_assoc]

/-- Match inverts the independent constructor, including all empty and
right-aligned members. There is no assumption on the payload cells. -/
theorem roundtrip (fit : Fits l) (hk : k < l.count) (embed : Nat → α)
    {v : List α} (size : v.length = (l.arm k).2) :
    let arm : Variant := ⟨l.id,l.count,k,l.capacity,l.arm k⟩
    run l l.id (selector l.count k) (arm.encode embed v).tail =
      some ⟨k,((l.arm k).1,v),(choices l k).length,steps l k⟩ := by
  apply (run_iff ..).mpr
  refine ⟨fit,rfl,?_,k,hk,rfl,?_⟩
  · simp [Variant.encode,Variant.padding,size,Nat.sub_add_cancel (member hk).2.2]
  · simp [Variant.encode,Variant.padding,answer]

end HairyCairoSpec.Math.Inspect
