import HairyCairoSpec.Felt

/-! # Libfunc semantics

A Sierra value is represented by a list of field elements, one per cell of its type
(`Sierra/Types.lean` gives the sizes). A libfunc is specified as a relation between its input
values and, for each branch, its output values; `pre` is the typing of the inputs (what a
well-typed Sierra program guarantees). The relations for the M1 libfuncs live in
`Sierra/Libfuncs/`; their CASM implementations are proved to refine them in `Refine/Libfuncs/`.

A `RangeCheck` input is one cell, the builtin pointer; a libfunc that consumes `k` checks
returns the pointer plus `k`. The builtin's contract (every cell it covers holds a value below
`2^128`) is a hypothesis of the refinement (`Refine/Implements.lean`, `RcHyp`).
-/

namespace HairyCairoSpec.Sierra

/-- A value: one field element per cell. -/
abbrev Value := List Felt

/-- The semantics of a libfunc. -/
structure LibfuncSem where
  /-- Number of branches. -/
  branches : Nat
  /-- Typing of the inputs. -/
  pre : List Value → Prop
  /-- `rel b ins outs`: branch `b` may map `ins` to `outs`. -/
  rel : Nat → List Value → List Value → Prop

/-- A libfunc is deterministic when the inputs fix the branch and the outputs. Every M1 libfunc
is; a deterministic relation plus a refinement proof is what makes every hint observably
constrained (`Refine.hintsConstrained`). -/
def LibfuncSem.Deterministic (sem : LibfuncSem) : Prop :=
  ∀ ins b b' outs outs', sem.pre ins → sem.rel b ins outs → sem.rel b' ins outs' →
    b = b' ∧ outs = outs'

end HairyCairoSpec.Sierra
