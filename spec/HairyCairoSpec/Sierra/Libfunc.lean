import HairyCairoSpec.Felt

/-! # Libfunc semantics

A Sierra value is represented by a list of field elements, one per cell of its type
(`Sierra/Types.lean` gives the sizes). A libfunc is specified as a relation between its input
values and, for each branch, its output values; `pre` is the typing of the inputs (what a
well-typed Sierra program guarantees). The relations for the M1 libfuncs live in
`Sierra/Libfuncs/`; their CASM implementations are proved to refine them in `Refine/Libfuncs/`.

`rangeCheck` names the input that is the range-check pointer, if any: the refinement may then
assume the cells it consumes from that pointer were range-checked by the builtin
(`Refine/Implements.lean`, `RcValid`), which is the contract of the `range_check` builtin.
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
  /-- Index of the range-check pointer among the inputs, if any. -/
  rangeCheck : Option Nat := none

/-- A libfunc is deterministic when the inputs fix the branch and the outputs. Every M1 libfunc
is; a deterministic relation plus a refinement proof is what makes every hint observably
constrained (`Refine.hintsConstrained`). -/
def LibfuncSem.Deterministic (sem : LibfuncSem) : Prop :=
  ∀ ins b b' outs outs', sem.pre ins → sem.rel b ins outs → sem.rel b' ins outs' →
    b = b' ∧ outs = outs'

end HairyCairoSpec.Sierra
