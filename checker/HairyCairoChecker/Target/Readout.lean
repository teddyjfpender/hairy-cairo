import HairyCairoChecker.Target.Artifact
import HairyCairoChecker.Target.Typing

/-! # Reading the returned cells

A verifier sees cells, not Sierra values. `readout` turns them into the outcome that the declared
result types allow. It proposes a few outcomes and keeps one only if the types admit it and it
renders to exactly these cells (`readout_sound`). Anything else is `malformed`, never a success.

The address of a panic payload is free, so it is not observed. The payload's contents are in
memory, which `readout` does not see: it says only that a panic occurred. The reader that compares
the words is `spoken` (Target/Words.lean).
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Target

/-- What a run shows. -/
inductive Seen where
  /-- A result of the declared type. A panic keeps its range-check pointer and padding. -/
  | outcome (o : Outcome)
  /-- Cells that no declared outcome explains. -/
  | malformed (cells : List Felt)
  /-- Some result cell has no address. -/
  | absent
  deriving DecidableEq

/-- Split cells by declared sizes. Extra cells are kept, so that they are noticed. -/
def group : List Nat → List Felt → List Sierra.Value
  | [], [] => []
  | [], xs => [xs]
  | n :: ns, xs => xs.take n :: group ns (xs.drop n)

theorem group_flatten (vs : List Sierra.Value) : group (vs.map List.length) vs.flatten = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [group, ih]

instance (goal : Post) (o : Outcome) : Decidable (goal.Admit o) := by
  cases goal <;> cases o <;> simp only [Post.Admit] <;> infer_instance

/-- `Typing.Allowed`, decided. -/
def admits (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) (o : Outcome) : Bool :=
  match mode, o with
  | .deterministic, .success vs => (Automatic.outputDomains p f).any fun ts => decide (Typed ts vs)
  | .deterministic, _ => false
  | .family, o => (AutomaticOutcome.declaredPost p f).any fun goal => decide (goal.Admit o)

theorem admits_iff {p : V1.Sierra} {mode : Semantic.Mode} {f : SFunc} {o : Outcome} :
    admits p mode f o = true ↔ Typing.Allowed p f o mode := by
  cases mode with
  | deterministic =>
    cases o <;> simp [admits, Typing.Allowed, Option.any_eq_true]
  | family => simp [admits, Typing.Allowed, Option.any_eq_true]

/-- The outcomes that could have these cells. -/
def candidates (ns : List Nat) (cells : List Felt) : List Outcome :=
  [.success (group ns cells), .payload, .failure none (cells.length - 3),
    .failure cells.head? (cells.length - 4)]

/-- Where a panic result keeps the address of its payload. -/
def address (cells : List Felt) : Felt := cells[cells.length - 2]?.getD 0

/-- The outcome is of a declared type, and these are its cells. -/
def explains (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) (cells : List Felt)
    (o : Outcome) : Bool :=
  admits p mode f o && (o.render (address cells)).map List.length == widths p f &&
    (o.render (address cells)).flatten == cells

/-- Read the cells returned by `f`. -/
def decode (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) : Option (List Felt) → Seen
  | none => .absent
  | some cells =>
    match (candidates (widths p f) cells).find? (explains p mode f cells) with
    | some o => .outcome o
    | none => .malformed cells

/-- **The canonical view.** Fixed by the declaration, the policy and the cells. -/
def readout (p : V1.Sierra) (mode : Semantic.Mode) : View (Input p) Seen := fun i => decode p mode i.f

variable {p : V1.Sierra} {mode : Semantic.Mode} {i : Input p}

/-- **An outcome is reported only if the declared type allows it and it has these cells.** -/
theorem readout_sound {cells : List Felt} {o : Outcome}
    (h : readout p mode i (some cells) = .outcome o) :
    Typing.Allowed p i.f o mode ∧ ∃ x, (o.render x).flatten = cells := by
  unfold readout decode at h
  dsimp only at h
  split at h
  · rename_i found
    cases h
    have ok := List.find?_some found
    simp only [explains, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨admits_iff.mp ok.1.1, _, ok.2⟩
  · cases h

/-- The grouping is determined by the sizes. -/
theorem same_groups : ∀ {xs ys : List Sierra.Value}, xs.map List.length = ys.map List.length →
    xs.flatten = ys.flatten → xs = ys
  | xs, ys, shape, flat => by
    rw [← group_flatten xs, ← group_flatten ys, shape, flat]

private theorem address_render (o : Outcome) (x : Felt) :
    o.render (address (o.render x).flatten) = o.render x := by
  cases o with
  | success => rfl
  | payload => simp [Outcome.render, address]
  | failure rc n =>
    have : address (Outcome.render x (.failure rc n)).flatten = x := by
      cases rc <;> simp [Outcome.render, address]
    rw [this]

private theorem proposed (o : Outcome) (x : Felt) :
    o ∈ candidates ((o.render x).map List.length) (o.render x).flatten := by
  cases o with
  | success vs => simp [candidates, Outcome.render, group_flatten]
  | payload => simp [candidates]
  | failure rc n => cases rc <;> simp [candidates, Outcome.render]

/-- **The view is faithful.** Every allowed outcome is read back, for every payload address. The
premise says that declared sizes agree with the decoded types. `shapesOk` checks it. -/
theorem readout_render {o : Outcome} (allowed : Typing.Allowed p i.f o mode) (x : Felt)
    (shape : (o.render x).map List.length = widths p i.f) :
    readout p mode i (some (o.render x).flatten) = .outcome o := by
  have good : explains p mode i.f (o.render x).flatten o = true := by
    simp [explains, admits_iff.mpr allowed, address_render, shape]
  unfold readout decode
  dsimp only
  split
  · rename_i z found
    have ok := List.find?_some found
    simp only [explains, Bool.and_eq_true, beq_iff_eq] at ok
    have groups := same_groups (ok.1.2.trans shape.symm) ok.2
    rw [Typing.Allowed.unique allowed (admits_iff.mp ok.1.1) groups.symm]
  · rename_i none
    have no := List.find?_eq_none.mp none o (shape ▸ proposed o x)
    exact absurd good no

/-! ## The sizes check -/

/-- Result sizes of a return family. -/
def familySizes : Post → List Nat
  | .payload => [2]
  | .ordinary data => [1, data.cells.length]
  | .result id data rc => (successPost id data rc).map (·.cells.length)

theorem family_sizes {goal : Post} {o : Outcome} (fits : goal.Admit o) (x : Felt) :
    (o.render x).map List.length = familySizes goal := by
  cases goal with
  | payload => cases o <;> first | rfl | contradiction
  | ordinary data =>
    cases o with
    | success vs => exact Typed.sizes (show Typed [scalar .rc, data] vs from fits)
    | _ => contradiction
  | result id t rc =>
    cases o with
    | payload => contradiction
    | success vs => exact Typed.sizes (show Typed (successPost id t rc) vs from fits)
    | failure r n =>
      obtain ⟨rfl, rfl⟩ := (show r.isSome = rc ∧ n = t.cells.length - 2 from fits)
      cases r <;>
        simp [familySizes, Outcome.render, successPost, successTy, Ty.cells, scalar] <;> omega

/-- Result sizes according to the decoded types. -/
def shapes (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) : Option (List Nat) :=
  match mode with
  | .deterministic => (Automatic.outputDomains p f).map (·.map (·.cells.length))
  | .family => (AutomaticOutcome.declaredPost p f).map familySizes

/-- The decoded types and the declared sizes agree. -/
def shapesOk (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) : Bool :=
  shapes p mode f == some (widths p f)

theorem shape_of_allowed {f : SFunc} {o : Outcome} (ok : shapesOk p mode f = true)
    (allowed : Typing.Allowed p f o mode) (x : Felt) :
    (o.render x).map List.length = widths p f := by
  have ok : shapes p mode f = some (widths p f) := by simpa [shapesOk] using ok
  refine Option.some.inj (Eq.trans ?_ ok)
  cases mode with
  | deterministic =>
    obtain ⟨vs, ts, rfl, outs, typed⟩ := allowed
    simp [shapes, outs, Outcome.render, typed.sizes]
  | family =>
    obtain ⟨goal, post, fits⟩ := allowed
    simp only [shapes, post, Option.map_some, Option.some.injEq]
    exact family_sizes fits x

end HairyCairoChecker.V1.Target
