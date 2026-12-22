import HairyCairoChecker.SierraCasm.Sierra

/-! # Receipt-free layout families

A family is one rule per CASM builder or libfunc family, parameterized
over a layout: offsets, widths, variant counts or member shapes. Its
meaning is proved once for every layout. At a concrete invocation the only
work is the executable evaluation of a decidable admission predicate.

No kernel report, producer graph or source proof enters a family's
admission. A family that needs one belongs to the packet route instead.
The relaxation from the receipt-bound to the receipt-free claim is the
theorem `complete`, not a comment.
-/

namespace HairyCairoChecker.Math.Layout

open HairyCairoChecker.V1

/-- One generic rule. `Declared` must be decidable from the program, the
declaration and the builder's statement context alone. -/
structure Family where
  /-- Stable name, used only to withhold a family in tests. -/
  key : String
  /-- Exact generic Sierra names. -/
  names : List String
  /-- Reported rules version, a function of the declaration only. -/
  version : V1.Decl → String
  /-- Layout parameters recovered from the declaration. -/
  L : Type
  /-- Layouts are compared exactly. -/
  deq : DecidableEq L
  /-- Recover the layout from the nominal declaration and, for amounts only
  the metadata knows (a constant gas charge), the builder's statement context. -/
  specialize : V1.Sierra → V1.Decl → V1.ImplCtx → Option L
  /-- Per-site admission, including the selected builder and any standalone trace. -/
  Declared : V1.Sierra → V1.Decl → V1.ImplCtx → L → Prop
  /-- The checker evaluates admission. -/
  decidable : ∀ p d ctx l, Decidable (Declared p d ctx l)
  /-- What a covered row means for every admissible input of the layout. -/
  Meaning : V1.Sierra → V1.Decl → V1.ImplCtx → L → Prop
  /-- Proved once, over every layout. -/
  agree : ∀ {p d ctx l}, Declared p d ctx l → Meaning p d ctx l

variable {F : Family} {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx}

/-- The exact name, the recovered layout and the family's admission. -/
def Family.Admits (F : Family) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : F.L) : Prop :=
  d.generic ∈ F.names ∧ F.specialize p d ctx = some l ∧ F.Declared p d ctx l

instance instDecidableAdmits (F : Family) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : F.L) :
    Decidable (F.Admits p d ctx l) :=
  have := F.decidable p d ctx l
  have := F.deq
  by unfold Family.Admits; infer_instance

/-- Fail closed on an unknown name, an unrecovered layout or a failed admission. -/
def resolve (F : Family) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) :
    Option {l // F.Admits p d ctx l} := do
  let l ← F.specialize p d ctx
  if ok : F.Admits p d ctx l then some ⟨l,ok⟩ else none

/-- A covered row carries the family's universal meaning. -/
theorem complete {l : F.L} (h : F.Admits p d ctx l) : F.Meaning p d ctx l := F.agree h.2.2

/-- Resolution is exactly admission of the recovered layout. -/
theorem resolve_iff {l : F.L} :
    (∃ h, resolve F p d ctx = some ⟨l,h⟩) ↔ F.Admits p d ctx l := by
  constructor
  · rintro ⟨h,_⟩
    exact h
  · intro ok
    refine ⟨ok,?_⟩
    simp [resolve,ok.2.1,ok]

/-- Test-only selection. The production classifier is the empty withholding
and equals it definitionally (`Coverage.classify_eq`). -/
structure Withhold where
  /-- Independent rule names or family keys to skip. -/
  rules : List String := []

/-- Skip a named rule when withheld. -/
def gate {α : Type} (w : Withhold) (name : String) (x : Option α) : Option α :=
  match w.rules.contains name with
  | true => none
  | false => x

theorem gate_nil {α : Type} (name : String) (x : Option α) : gate {} name x = x := rfl

end HairyCairoChecker.Math.Layout
