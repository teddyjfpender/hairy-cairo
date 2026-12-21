import HairyCairoChecker.Math.DirectRun
import HairyCairoChecker.Math.HeapDirect

/-! # Boxes, generic over the payload width

`unbox<T>` and `into_box<T>` for a payload type `T` of any width `n`, the
width the registry reads from the program's size table.

* unbox: the result is exactly the `n` cells the box pointer addresses in
  the run's write-once memory. The box may sit at any cell reference.
* into_box: the returned pointer addresses exactly the `n` input cells in
  the same memory (the empty payload uses address one). The payload may sit
  at any cell references and the pointer is the allocation hint's choice.

Together they give `intoBox_unbox`: opening a box made here returns the
original payload. No claim is made about who owns the cells, about the
payload's type validity or about where the operand came from.
`const_as_box` and `local_into_box` lower through helpers and are not part
of this family.
-/

namespace HairyCairoChecker.Math.Box

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/box/v1"

/-- The operation and the payload width chosen by the registry. -/
inductive Shape where
  /-- Read a box. -/
  | unbox (n : Nat)
  /-- Make a box. -/
  | into (n : Nat)
  deriving DecidableEq, Repr

/-- Exact generic name of each operation. -/
def name : Shape → String
  | .unbox _ => "unbox"
  | .into _ => "into_box"

/-- Recover the shape from the registry's own selection. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Shape :=
  match p.implFor d ctx with
  | some (.unbox n) => some (.unbox n)
  | some (.intoBox n) => some (.into n)
  | _ => none

/-- Registry implementation. -/
def impl : Shape → Impl
  | .unbox n => .unbox n
  | .into n => .intoBox n

/-- The Sierra relation over the heap. -/
def sem : Shape → HeapSem
  | .unbox n => unbox n
  | .into n => intoBox n

/-- Inputs with an outcome in a heap. -/
def Dom : Shape → Heap → List Value → Prop
  | .unbox n, H, xs => ∃ p v, xs = [[p]] ∧ H.read p n = some v
  | .into n, H, xs => ∃ v p, xs = [v] ∧ v.length = n ∧ H.read p n = some v ∧ (n = 0 → p = 1)

/-- Reading of an outcome: the payload is the memory at the pointer. -/
def Law : Shape → Heap → List Value → Nat → List Value → Prop
  | .unbox n, H, xs, b, ys => b = 0 ∧ ∀ p, xs = [[p]] → ∃ v, ys = [v] ∧ H.read p n = some v
  | .into n, H, xs, b, ys => b = 0 ∧ ∀ v, xs = [v] → ∃ p, ys = [[p]] ∧ H.read p n = some v

private theorem dom (l : Shape) (H : Heap) (xs : List Value) (b : Nat) (ys : List Value)
    (rel : (sem l H).rel b xs ys) : Dom l H xs := by
  cases l with
  | unbox n =>
    obtain ⟨_, p, v, rfl, read, _⟩ := rel
    exact ⟨p, v, rfl, read⟩
  | into n =>
    obtain ⟨_, v, p, rfl, _, read, one⟩ := rel
    have len : v.length = n := by
      unfold Heap.read at read
      simpa using mapM_length read
    exact ⟨v, p, rfl, len, read, one⟩

private theorem law (l : Shape) (H : Heap) (xs : List Value) (b : Nat) (ys : List Value)
    (rel : (sem l H).rel b xs ys) : Law l H xs b ys := by
  cases l with
  | unbox n =>
    obtain ⟨rfl, p, v, rfl, read, rfl⟩ := rel
    refine ⟨rfl, fun q e => ?_⟩
    simp only [List.cons.injEq, and_true] at e
    subst e
    exact ⟨v, rfl, read⟩
  | into n =>
    obtain ⟨rfl, v, p, rfl, rfl, read, _⟩ := rel
    refine ⟨rfl, fun w e => ?_⟩
    simp only [List.cons.injEq, and_true] at e
    subst e
    exact ⟨p, rfl, read⟩

private theorem total (l : Shape) (R : RunContext) (xs : List Value) (inside : Dom l R.heap xs) :
    ∃ fresh, (Executable.run R fresh (impl l) xs).isSome := by
  cases l with
  | unbox n =>
    obtain ⟨p, v, rfl, read⟩ := inside
    refine ⟨0, ?_⟩
    change (Option.map _ (Executable.step R 0 (.unbox n) [[p]])).isSome
    show (Option.map _ (match h : R.heap.read p n with
      | some xs => some (⟨0, [xs], ⟨p, rfl⟩, ⟨rfl, p, xs, rfl, h, rfl⟩⟩ :
          Executable.Witness ((Impl.unbox n).sem R) [[p]])
      | none => none)).isSome
    split
    · rfl
    · next h => rw [read] at h; cases h
  | into n =>
    obtain ⟨v, p, rfl, len, read, one⟩ := inside
    refine ⟨p, ?_⟩
    have ok : v.length = n ∧ R.heap.read p n = some v ∧ (n ≠ 0 ∨ p = 1) := by
      refine ⟨len, read, ?_⟩
      by_cases z : n = 0
      · exact .inr (one z)
      · exact .inl z
    have code : Executable.step R p (.intoBox n) [v] =
        if h : v.length = n ∧ R.heap.read p n = some v ∧ (n ≠ 0 ∨ p = 1) then
          some ⟨0, [[p]], ⟨v, rfl, h.1⟩, ⟨rfl, v, p, rfl, rfl, h.2.1,
            fun hn => h.2.2.resolve_left (fun nz => nz hn)⟩⟩
        else none := rfl
    change (Option.map _ (Executable.step R p (.intoBox n) [v])).isSome
    rw [code]
    simp only [ok]
    rfl

private theorem det (l : Shape) (e : (match l with | .unbox _ => true | .into _ => false) = true)
    (H : Heap) : (sem l H).Deterministic := by
  cases l with
  | unbox n => exact unbox_det n H
  | into n => cases e

/-- The family record. `into_box` leaves the pointer to the allocation
hint, so the family is not exact as a whole; `unbox` is deterministic in
each heap (`unbox_det`). -/
def rule : HeapDirect.Rule where
  key := "box"
  names := ["unbox", "into_box"]
  version := version
  L := Shape
  deq := inferInstance
  specialize := specialize
  Nominal := fun _ d l => d.generic = name l ∧ d.args.length = 1
  nominal := fun _ _ _ => inferInstance
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  exact := false
  det := fun _ _ e => absurd e (by decide)
  Dom := Dom
  dom := fun l _ H xs b ys _ rel => dom l H xs b ys rel
  inhabited := fun l _ => by
    cases l with
    | unbox n =>
      exact ⟨fun _ => some 0, [[0]], 0, List.replicate n 0, rfl, by
        unfold Heap.read
        induction n with
        | zero => rfl
        | succ k ih => simp [List.range_succ, List.mapM_append, ih, List.replicate_succ']⟩
    | into n =>
      refine ⟨fun _ => some 0, [List.replicate n 0], List.replicate n 0, 1, rfl, by simp, ?_,
        fun _ => rfl⟩
      unfold Heap.read
      induction n with
      | zero => rfl
      | succ k ih => simp [List.range_succ, List.mapM_append, ih, List.replicate_succ']
  total := fun l _ R xs inside => total l R xs inside
  Law := Law
  law := fun l _ H xs b ys _ rel => law l H xs b ys rel

/-- The unbox rule is deterministic in every heap. -/
theorem unbox_exact (n : Nat) (H : Heap) : (rule.sem (.unbox n) H).Deterministic := det (.unbox n) rfl H

/-- The layout family. -/
def family : Layout.Family := HeapDirect.family rule

/-- Standalone execution of `unbox` on a two-cell payload `[7, 9]` stored at 100. -/
theorem witness_unbox : HeapDirect.Realized rule (Shape.unbox 2) [[100]] := by
  refine HeapDirect.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩]])
    (s := ⟨1, 60, 50⟩) (t := ⟨1, 60, 50⟩) (n := 0)
    (mem := fun a => some ((([(50, 100), (100, 7), (101, 9)] : List (Nat × Felt)).lookup a).getD 0))
    trivial rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨100, rfl⟩,
      by simp [RcHyp], fun _ => rfl⟩ (.done _) (by decide)

private def intoCode : List Instr :=
  ((intoBoxImpl 2 [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩]]).map (·.code)).getD []

/-- Standalone execution of `into_box` on the two cells `[7, 9]`. The
allocation hint's pointer 100 and the two stored cells are explicit. -/
theorem witness_into : HeapDirect.Realized rule (Shape.into 2) [[7, 9]] := by
  refine HeapDirect.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩]])
    (s := ⟨1, 60, 50⟩) (t := ⟨3, 61, 50⟩) (n := 2)
    (mem := Direct.image intoCode [(50, 7), (51, 9), (60, 100), (100, 7), (101, 9)])
    trivial rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨[7, 9], rfl, rfl⟩,
      by simp [RcHyp], fun _ => rfl⟩ ?_ (by decide)
  derive_family intoCode

end HairyCairoChecker.Math.Box
