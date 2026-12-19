import HairyCairoSpec.Refine.MathStore
import HairyCairoSpec.Refine.AutomaticOutcome

/-! # Physical stores of the single-field, two-arm result

This is a specialization of the polymorphic stack movement law. Every
selector and payload is transported, including the inactive cell preceding
a right-aligned field. No memory pointed to by an error descriptor is read,
allocated or validated by a store.
-/

namespace HairyCairoSpec.Refine.MathStoreResult

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Math.Store TypedFlow

/-- Complete physical representation, separate from the ordinary type domain. -/
inductive Physical where
  /-- One active field on the right. Only constructors require zero padding. -/
  | success (padding value : Felt)
  /-- Opaque descriptor. No validity claim about an underlying allocation. -/
  | failure (start past : Felt)
  deriving DecidableEq

/-- The exact three cells in memory order. -/
def cells : Physical → List Felt
  | .success pad x => [0,pad,x]
  | .failure a b => [1,a,b]

/-- The arm and its active cells, before the store's own fallthrough. -/
def active : Physical → Nat × List Felt
  | .success _ x => (0,[x])
  | .failure a b => (1,[a,b])

/-- Reject wrong widths and invalid selectors before erasing the type. -/
def read : List Felt → Option Physical
  | [s,a,b] =>
    if s = 0 then some (.success a b)
    else if s = 1 then some (.failure a b)
    else none
  | _ => none

variable {x : List Felt} {v : Physical}

theorem read_iff : read x = some v ↔ x = cells v := by
  constructor
  · intro h
    unfold read at h
    split at h <;> try contradiction
    split at h
    · next eq => cases h; rw [eq]; rfl
    · split at h <;> try contradiction
      next eq => cases h; rw [eq]; rfl
  · rintro rfl
    cases v <;> simp [cells, read, show (1 : Felt) ≠ 0 by decide]

theorem width (v : Physical) : (cells v).length = 3 := by cases v <;> rfl

/-- Exhaust the actual two-arm selector and width precondition. -/
theorem domain_iff : (enumMatch2 2 1 2).pre [x] ↔ ∃ v, x = cells v := by
  constructor
  · rintro ⟨s, inner, eq, len, branch⟩
    rcases inner with _ | ⟨a, (_ | ⟨b, (_ | ⟨_,_⟩)⟩)⟩ <;> simp at len
    simp only [List.cons.injEq, and_true] at eq
    rcases branch with rfl | rfl
    · exact ⟨.success a b, eq⟩
    · exact ⟨.failure a b, eq⟩
  · rintro ⟨v, rfl⟩
    cases v with
    | success a b => exact ⟨0,[a,b],rfl,rfl,.inl rfl⟩
    | failure a b => exact ⟨1,[a,b],rfl,rfl,.inr rfl⟩

/-- Matching after a move projects exactly the intended active payload. -/
theorem active_iff (v : Physical) (b : Nat) (ys : List (List Felt)) :
    (enumMatch2 2 1 2).rel b [cells v] ys ↔ b = (active v).1 ∧ ys = [(active v).2] := by
  cases v <;> simp [enumMatch2, cells, active, and_assoc, show (1 : Felt) ≠ 0 by decide,
    show (0 : Felt) ≠ 1 by decide]

/-- The real success constructor initializes the padding to zero. -/
theorem success_init (pad x : Felt) :
    (enumInit 0 1).rel 0 [[x]] [cells (.success pad x)] ↔ pad = 0 := by
  simp [enumInit, cells, show Felt.ofInt 0 = 0 by rfl]

theorem failure_init (a b : Felt) : (enumInit 1 0).rel 0 [[a,b]] [cells (.failure a b)] :=
  ⟨rfl, [a,b], rfl, rfl⟩

/-- The single-element failure family is included even at field wrap. -/
theorem failure_family (p : Felt) :
    Outcome.render p (.failure none 0) = [cells (.failure p (p+1))] := rfl

/-- Only the constructor-shaped success is an automatic success result. -/
theorem post_iff (id data : Nat) :
    (successTy id (.mk (some data) [.field])).Valid x ↔ ∃ a, x = cells (.success 0 a) := by
  change Good [.zero,.zero,.field] x ↔ _
  constructor
  · rintro (_ | ⟨ha, (_ | ⟨hb, (_ | ⟨_, h⟩)⟩)⟩)
    cases h
    exact ⟨_, by rw [show _ = (0 : Felt) from ha, show _ = (0 : Felt) from hb]; rfl⟩
  · rintro ⟨a,rfl⟩
    exact .cons rfl (.cons rfl (.cons trivial .nil))

/-- The independent movement law fixes branch, result, every write and cost. -/
theorem model (id : Nat) (v : Physical) :
    run ⟨id,3,true,false⟩ [(id,cells v)] = some (MathStore.answer id (cells v)) :=
  MathStore.model _ (by simp [Legal]) (width v)

/-- The actual all-exits theorem reads back the original physical value,
including every inactive cell. -/
theorem frame {id : Nat} {c : Compiled} {m : Memory} {s t : Registers} {steps : Nat}
    (h : MathStore.Corresponds c m s t steps (cells v) (MathStore.answer id (cells v))) :
    t.ap = s.ap + 3 ∧ steps = 3 ∧
      ([s.ap+0,s.ap+1,s.ap+2].mapM m).bind read = some v := by
  cases v <;>
    exact ⟨h.ap, h.count, by
      rw [Option.bind_eq_some_iff]
      refine ⟨_, ?_, read_iff.mpr rfl⟩
      simp only [List.mapM_cons, List.mapM_nil, h.cells 0 (by change 0 < 3; decide), h.cells 1 (by change 1 < 3; decide),
        h.cells 2 (by change 2 < 3; decide), Option.bind_eq_bind, Option.bind_some]
      rfl⟩

/-- Actual instruction words and a standalone run for every representation. -/
theorem realized (id : Nat) (v : Physical) : MathStore.Realized id (cells v) :=
  MathStore.realized id (by rw [width]; decide)

end HairyCairoSpec.Refine.MathStoreResult
