import HairyCairoChecker.Math.DirectRun

/-! # Array descriptor reads, generic over the element width

`array_pop_front<T>`, `array_snapshot_pop_front<T>`, `array_pop_front_consume<T>`,
`array_get<T>` and `array_len<T>` for an element type `T` of any width `n`
(positive for `array_len`). The registry reads `n` from the program's size
table. Each row states pointer arithmetic on the two-cell descriptor only:

* pop: branch 0 exactly when the descriptor `[a, b]` is nonempty (`a ≠ b`),
  with the rest `[a + n, b]` and a box at `a`; otherwise branch 1 with the
  descriptor (nothing when consuming);
* get: the range-check pointer advances by one; branch 0 returns a box at
  `a + i * n`, under the in-range condition of the Sierra relation;
* len: the only `q` with `q * n = b - a` in the field, so `b - a` for one-cell
  elements and the number of elements when the segment holds whole elements.

The descriptor and range-check cells may sit at any reference, the buffer
may carry any offset and the failure target may be any displacement
(`arrayPopFrontImpl_sound`, `arrayGetImpl_sound`, `arrayLenImpl_sound`).

No claim is made about what the segment holds, whether the descriptor is
well formed or owned, or where its operands came from. Ownership and
contents belong to the ownership rules; reading a box is `hc-math/box/v1`.
Allocation and append of elements wider than one field cell are not part of
this family (`hc-math/array/v1` keeps its exact felt252 scope).
-/

namespace HairyCairoChecker.Math.ArrayRead

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/array-read/v1"

/-- The read operation and the element width chosen by the registry. -/
inductive Shape where
  /-- Pop the first element; `consume` drops the empty descriptor. -/
  | pop (n : Nat) (consume : Bool)
  /-- Bounds-checked box at an index. -/
  | get (n : Nat)
  /-- Length in elements. -/
  | len (n : Nat)
  deriving DecidableEq, Repr

/-- Exact generic names admitted for each shape. -/
def names : Shape → List String
  | .pop _ false => ["array_pop_front", "array_snapshot_pop_front"]
  | .pop _ true => ["array_pop_front_consume"]
  | .get _ => ["array_get"]
  | .len _ => ["array_len"]

/-- Every generic name of the family. -/
def inventory : List String :=
  ["array_pop_front", "array_snapshot_pop_front", "array_pop_front_consume", "array_get", "array_len"]

/-- Recover the shape from the registry's own selection. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Shape :=
  match p.implFor d ctx with
  | some (.arrayPopFront n consume) => some (.pop n consume)
  | some (.arrayGet n) => some (.get n)
  | some (.arrayLen n) => some (.len n)
  | _ => none

/-- Registry implementation. -/
def impl : Shape → Impl
  | .pop n consume => .arrayPopFront n consume
  | .get n => .arrayGet n
  | .len n => .arrayLen n

/-- The heap-independent Sierra relation. -/
def sem : Shape → LibfuncSem
  | .pop n consume => arrayPopFront n consume
  | .get n => arrayGet n
  | .len n => arrayLength n

/-- The length of `T` with a width in the field is unique. -/
theorem length_det {n : Nat} (pos : 0 < n) (small : n < PRIME) : (arrayLength n).Deterministic := by
  unfold arrayLength
  split
  · exact arrayLen_det
  · rintro ins b b' ws ws' - ⟨rfl, a, e, q, rfl, rfl, h⟩ ⟨rfl, _, _, q', same, rfl, h'⟩
    simp only [List.cons.injEq, and_true] at same
    obtain ⟨rfl, rfl⟩ := same
    have nz : Felt.ofNat' n ≠ 0 := by
      intro zero
      have eq := congrArg Fin.val zero
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt small, show (0 : Felt).val = 0 by rfl] at eq
      omega
    have eq : q = q' := CairoPrime.mul_cancel nz (by rw [Fin.mul_comm, h, Fin.mul_comm, h'])
    rw [eq]
    exact ⟨rfl, rfl⟩

/-- The in-range and out-of-range conditions of `array_get`. -/
def GetCase (n : Nat) (a b i : Felt) : Prop :=
  (b - a - (i * Felt.ofNat' n + 1)).val < 2 ^ 128 ∨ (i * Felt.ofNat' n - (b - a)).val < 2 ^ 128

/-- Inputs with an outcome. -/
def Dom : Shape → List Value → Prop
  | .pop _ _, xs => ∃ a b, xs = [[a, b]]
  | .get n, xs => ∃ rc a b i, xs = [[rc], [a, b], [i]] ∧ i.val < 2 ^ 32 ∧ GetCase n a b i
  | .len _, xs => ∃ a b, xs = [[a, b]]

/-- A length needs a width that is invertible in the field. -/
def Legal : Shape → Prop
  | .len n => 0 < n ∧ n < PRIME
  | _ => True

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> unfold Legal <;> infer_instance

private theorem det (l : Shape) (legal : Legal l) : (sem l).Deterministic := by
  cases l with
  | pop n c => exact arrayPopFront_det n c
  | get n => exact arrayGet_det n
  | len n => exact length_det legal.1 legal.2

private theorem dom (l : Shape) (legal : Legal l) (xs : List Value) (b : Nat) (ys : List Value)
    (pre : (sem l).pre xs) (rel : (sem l).rel b xs ys) : Dom l xs := by
  cases l with
  | pop n c => exact pre
  | len n =>
    change (arrayLength n).pre xs at pre
    unfold arrayLength at pre
    split at pre <;> exact pre
  | get n =>
    obtain ⟨rc, a, e, i, rfl, h⟩ := rel
    obtain ⟨rc', a', e', i', eq, bound⟩ := pre
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := eq
    refine ⟨rc, a, e, i, rfl, bound, ?_⟩
    rcases h with ⟨_, ok, _⟩ | ⟨_, bad, _⟩
    · exact .inl ok
    · exact .inr bad

private theorem total (l : Shape) (legal : Legal l) (R : RunContext) (fresh : Felt) (xs : List Value)
    (inside : Dom l xs) : (Executable.run R fresh (impl l) xs).isSome := by
  cases l with
  | pop n c =>
    obtain ⟨a, b, rfl⟩ := inside
    have code : Executable.step R fresh (.arrayPopFront n c) [[a, b]] =
        if h : a = b then some ⟨1, if c then [] else [[a, b]], ⟨a, b, rfl⟩,
          ⟨a, b, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩
        else some ⟨0, [[a + Felt.ofNat' n, b], [a]], ⟨a, b, rfl⟩,
          ⟨a, b, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩ := rfl
    change (Option.map _ (Executable.step R fresh (.arrayPopFront n c) [[a, b]])).isSome
    rw [code]
    split <;> rfl
  | len n =>
    obtain ⟨a, b, rfl⟩ := inside
    rw [Executable.run, Option.isSome_map]
    exact Executable.length_total R fresh legal.1 legal.2 a b
  | get n =>
    obtain ⟨rc, a, b, i, rfl, bound, h⟩ := inside
    have code : Executable.step R fresh (.arrayGet n) [[rc], [a, b], [i]] =
        let off := i * Felt.ofNat' n
        if h : i.val < 2 ^ 32 then
          if ok : (b - a - (off + 1)).val < 2 ^ 128 then
            some ⟨0, [[rc + 1], [a + off]], ⟨rc, a, b, i, rfl, h⟩,
              ⟨rc, a, b, i, rfl, .inl ⟨rfl, ok, rfl⟩⟩⟩
          else if bad : (off - (b - a)).val < 2 ^ 128 then
            some ⟨1, [[rc + 1]], ⟨rc, a, b, i, rfl, h⟩,
              ⟨rc, a, b, i, rfl, .inr ⟨rfl, bad, rfl⟩⟩⟩
          else none
        else none := rfl
    change (Option.map _ (Executable.step R fresh (.arrayGet n) [[rc], [a, b], [i]])).isSome
    rw [code]
    simp only [bound, ↓reduceDIte]
    split
    · rfl
    · next ok =>
      have bad := h.resolve_left ok
      simp only [bad, ↓reduceDIte]
      rfl

private theorem inhabited (l : Shape) : ∃ xs, Dom l xs := by
  cases l with
  | pop => exact ⟨[[0, 0]], 0, 0, rfl⟩
  | len => exact ⟨[[0, 0]], 0, 0, rfl⟩
  | get n =>
    refine ⟨[[0], [0, 0], [0]], 0, 0, 0, 0, rfl, by decide, .inr ?_⟩
    rw [Felt.val_sub, Felt.val_mul]
    simp [PRIME_eq]

/-- The family record. Its law is the Sierra relation itself: the
descriptor arithmetic is the whole claim. -/
def rule : Direct.Rule where
  key := "arrayRead"
  names := inventory
  version := version
  L := Shape
  deq := inferInstance
  specialize := specialize
  Nominal := fun _ d l => d.generic ∈ names l ∧ d.args.length = 1
  nominal := fun _ _ _ => inferInstance
  Legal := Legal
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  exact := true
  det := fun l legal _ => det l legal
  Dom := Dom
  dom := dom
  inhabited := fun l _ => inhabited l
  total := total
  Law := fun l xs b ys => (sem l).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

private def popCode := eqCode ⟨.fp, 1⟩ (.deref ⟨.fp, 0⟩) 1000

/-- Standalone execution of the nonempty pop of a two-cell element from the
descriptor `[10, 14]`. The difference cell holds the nonzero length. -/
theorem witness_pop (consume : Bool) : Direct.Realized rule (Shape.pop 2 consume) [[10, 14]] := by
  cases consume <;>
  · refine Direct.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩]])
      (s := ⟨1, 60, 50⟩) (t := ⟨6, 61, 50⟩) (n := 2)
      (mem := Direct.image popCode [(50, 10), (51, 14), (60, 4)])
      trivial rfl
      ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨10, 14, rfl⟩,
        by simp [RcHyp], fun _ => rfl⟩ ?_ (by decide)
    derive_family popCode

/-- Standalone execution of the pop from the empty descriptor `[10, 10]`,
which takes the relative jump to the failure target. -/
theorem witness_empty (consume : Bool) : Direct.Realized rule (Shape.pop 2 consume) [[10, 10]] := by
  cases consume <;>
  · refine Direct.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩]])
      (s := ⟨1, 60, 50⟩) (t := ⟨1001, 61, 50⟩) (n := 3)
      (mem := Direct.image popCode [(50, 10), (51, 10), (60, 0)])
      trivial rfl
      ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨10, 10, rfl⟩,
        by simp [RcHyp], fun _ => rfl⟩ ?_ (by decide)
    derive_family popCode

private def getRefs : List RefExpr :=
  [[.deref ⟨.fp, 0⟩], [.deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩], [.deref ⟨.fp, 3⟩]]

private def getCode : List Instr := ((arrayGetImpl 2 1000 getRefs).map (·.code)).getD []

/-- Standalone execution of `array_get` at index one of the two-element
descriptor `[10, 14]`, with the range-checked difference at the pointer 200. -/
theorem witness_get : Direct.Realized rule (Shape.get 2) [[200], [10, 14], [1]] := by
  refine Direct.realized (T := 1000) (rs := getRefs) (s := ⟨1, 60, 50⟩) (t := ⟨14, 65, 50⟩) (n := 6)
    (mem := Direct.image getCode [(50, 200), (51, 10), (52, 14), (53, 1),
      (60, 4), (61, 2), (62, 1), (63, 3), (64, 1), (200, 1)])
    trivial rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl,
      ⟨200, 10, 14, 1, rfl, by decide⟩, ?_, fun _ => rfl⟩ ?_ (by decide)
  · intro cell k h p hp j hj v hv
    cases h
    cases hp
    change j < 1 at hj
    change some _ = some v at hv
    cases hv
    revert hj
    revert j
    decide
  · derive_family getCode

/-- Standalone execution of `array_get` one past the end of the same descriptor. -/
theorem witness_outside : Direct.Realized rule (Shape.get 2) [[200], [10, 14], [2]] := by
  refine Direct.realized (T := 1000) (rs := getRefs) (s := ⟨1, 60, 50⟩) (t := ⟨1001, 64, 50⟩) (n := 6)
    (mem := Direct.image getCode [(50, 200), (51, 10), (52, 14), (53, 2),
      (60, 4), (61, 4), (62, 0), (63, 0), (200, 0)])
    trivial rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl,
      ⟨200, 10, 14, 2, rfl, by decide⟩, ?_, fun _ => rfl⟩ ?_ (by decide)
  · intro cell k h p hp j hj v hv
    cases h
    cases hp
    change j < 1 at hj
    change some _ = some v at hv
    cases hv
    revert hj
    revert j
    decide
  · derive_family getCode

/-- Standalone execution of `array_len` on a one-cell descriptor `[10, 13]`. No code runs. -/
theorem witness_len : Direct.Realized rule (Shape.len 1) [[10, 13]] := by
  refine Direct.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩]])
    (s := ⟨1, 60, 50⟩) (t := ⟨1, 60, 50⟩) (n := 0)
    (mem := Direct.image [] [(50, 10), (51, 13)])
    (show 0 < 1 ∧ 1 < PRIME by decide) rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨10, 13, rfl⟩,
      by simp [RcHyp], fun _ => rfl⟩ ?_ (by decide)
  exact .done _

private def lenRefs : List RefExpr := [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩]]

private def lenCode : List Instr := ((arrayLengthImpl 3 lenRefs).map (·.code)).getD []

/-- Standalone execution of `array_len` on two elements of three cells, `[10, 16]`. -/
theorem witness_wide : Direct.Realized rule (Shape.len 3) [[10, 16]] := by
  refine Direct.realized (T := 1000) (rs := lenRefs)
    (s := ⟨1, 60, 50⟩) (t := ⟨2, 61, 50⟩) (n := 1)
    (mem := Direct.image lenCode [(50, 10), (51, 16), (60, 6)])
    (show 0 < 3 ∧ 3 < PRIME by decide) rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨10, 16, rfl⟩,
      by simp [RcHyp], fun _ => rfl⟩ ?_ (by decide)
  derive_family lenCode

end HairyCairoChecker.Math.ArrayRead
