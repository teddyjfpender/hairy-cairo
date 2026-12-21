import HairyCairoChecker.Math.Direct
import HairyCairoSpec.Math.Narrowing

/-! # Receipt-free strict unsigned downcast, generic over its layout

Every `downcast` declaration the registry lowers to the zero-based
unsigned builder (`Impl.downcast F T`) with `0 < T < F ≤ 2^128`. The
source and target may be machine integers or `BoundedInt`, the operand
and range-check pointer may sit at any FP or AP offset, the pointer may
carry any buffer offset and the failure target may be any displacement:
`Impl.direct_sound` covers every built fragment. The branch is
`Narrowing.branch T x`, success keeps the operand and both arms advance
the pointer by one.

Unlike the receipt-bound site rule (`Downcast.lean`), this family does not
check the producers of the operands or the value of the consumed
range-check word at the actual references. It is therefore not in
`Coverage.families`: `downcast` rows still require the checked receipt,
which `tools/check_narrowing.lean` enforces.
-/

namespace HairyCairoChecker.Math.Narrowed

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1
open HairyCairoSpec.Math.Narrowing (Legal branch)

/-- The source and target cardinalities selected by the registry. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option (Nat × Nat) :=
  match p.implFor d ctx with
  | some (.downcast F T) => some (F, T)
  | _ => none

/-- Branch and outputs as integers. -/
def Law (l : Nat × Nat) (xs : List Value) (b : Nat) (ys : List Value) : Prop :=
  ∀ p x, xs = [[p], [x]] →
    b = branch l.2 x.val ∧ ys = if x.val < l.2 then [[p + 1], [x]] else [[p + 1]]

private theorem run (R : RunContext) (fresh : Felt) (F T : Nat) (p x : Felt) (hx : x.val < F) :
    Executable.run R fresh (.downcast F T) [[p], [x]] =
      some (if x.val < T then (0, [[p + 1], [x]]) else (1, [[p + 1]])) := by
  have code : Executable.step R fresh (.downcast F T) [[p], [x]] =
      if h : x.val < F then
        if ok : x.val < T then
          some ⟨0, [[p + 1], [x]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, .inl ⟨rfl, ok, rfl⟩⟩⟩
        else
          some ⟨1, [[p + 1]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, .inr ⟨rfl, Nat.le_of_not_lt ok, rfl⟩⟩⟩
      else none := rfl
  rw [Executable.run, code, dite_eq_left_of_eq_true (eq_true hx)]
  split <;> rfl

/-- The family record. -/
def rule : Direct.Rule where
  key := "downcast"
  names := ["downcast"]
  version := HairyCairoSpec.Math.Narrowing.version
  L := Nat × Nat
  deq := inferInstance
  specialize := specialize
  Nominal := fun _ d _ => d.generic = "downcast"
  nominal := fun _ _ _ => inferInstance
  Legal := fun l => Legal l.1 l.2
  legal := fun _ => inferInstance
  impl := fun l => .downcast l.1 l.2
  sem := fun l => downcast l.1 l.2
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  exact := true
  det := fun l _ _ => downcast_det l.1 l.2
  Dom := fun l xs => ∃ p x, xs = [[p], [x]] ∧ x.val < l.1
  dom := fun _ _ _ _ _ pre _ => pre
  inhabited := fun _ h => ⟨[[0], [0]], 0, 0, rfl, Nat.lt_trans h.1 h.2.1⟩
  total := fun l _ R fresh _ ⟨p, x, e, hx⟩ => by
    rw [e, run R fresh l.1 l.2 p x hx]
    rfl
  Law := Law
  law := fun l _ xs b ys _ rel p x e => by
    obtain ⟨p', x', e', h⟩ := rel
    rw [e] at e'
    simp only [List.cons.injEq, and_true] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases h with ⟨rfl, lt, rfl⟩ | ⟨rfl, ge, rfl⟩
    · simp [branch, lt]
    · simp [branch, Nat.not_lt.mpr ge]

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

end HairyCairoChecker.Math.Narrowed
