import HairyCairoSpec.Refine.Reserved
import HairyCairoSpec.Sierra.Libfuncs.Diagnostic

/-! # Diagnostic requests at the VM boundary

The emitted host request is derived from the exact input references.
The VM step proof accounts for the instruction, no return values and
zero allocation. Actual host output is outside the specification.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The hint operands checked by the registry, including static pointer offsets. -/
inductive DiagnosticHint where
  /-- Record the immediate flag. -/
  | trace (flag : Int)
  /-- Print the span delimited by the supplied array. -/
  | print (first : CellRef) (i : Nat) (last : CellRef) (j : Nat)
  deriving Repr, DecidableEq

/-- The host receives the endpoints after applying both offsets. -/
def DiagnosticHint.eval (mem : Memory) (s : Registers) :
    DiagnosticHint → Option Diagnostic.Request
  | .trace n => some (.trace n)
  | .print first i last j => do
    let start ← first.read mem s
    let stop ← last.read mem s
    return .print (start + Felt.ofInt i) (stop + Felt.ofInt j)

/-- Derive the unique hint from the declaration and the register environment. -/
def diagnosticHint : Diagnostic.Op → List RefExpr → Option DiagnosticHint
  | .trace n, [] => some (.trace n)
  | .print, [[a, b]] => do
    let (first, i) ← RefExpr.asBuffer [a]
    let (last, j) ← RefExpr.asBuffer [b]
    return .print first i last j
  | _, _ => none

variable {op : Diagnostic.Op} {ins : List RefExpr} {hint : DiagnosticHint}
    {c : Compiled} {mem : Memory} {s : Registers} {vs : List Value}

/-- Evaluating the actual hint operands gives the specified Sierra request. -/
theorem diagnosticHint_request (h : diagnosticHint op ins = some hint)
    (inputs : evalRefs mem s ins = some vs) :
    ∃ event, hint.eval mem s = some event ∧ Diagnostic.request op vs = some event := by
  unfold diagnosticHint at h
  split at h
  · cases h
    cases inputs
    exact ⟨_, rfl, rfl⟩
  · rename_i a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨⟨f, i⟩, hf, ⟨l, j⟩, hl, rfl⟩ := h
    simp only [evalRefs, RefExpr.eval, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at inputs
    obtain ⟨_, ⟨u, hu, _, ⟨v, hv, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩ := inputs
    have sing {e : CellExpr} {x} (h : e.eval mem s = some x) :
        RefExpr.eval mem s [e] = some [x] := by simp [RefExpr.eval, h]
    obtain ⟨p, hp, h₁⟩ := RefExpr.eval_asBuffer hf (sing hu)
    obtain ⟨q, hq, h₂⟩ := RefExpr.eval_asBuffer hl (sing hv)
    cases h₁
    cases h₂
    refine ⟨_, ?_, rfl⟩
    simp [DiagnosticHint.eval, hp, hq]
  · cases h

/-- A diagnostic executes ap += 0, with one hint at the instruction. -/
def diagnosticImpl (op : Diagnostic.Op) (ins : List RefExpr) : Option Compiled :=
  diagnosticHint op ins >>= fun _ => reserved 0 [] []

theorem diagnosticImpl_sound (h : diagnosticImpl op ins = some c) :
    c.Implements (Diagnostic.meaning op) ins := by
  obtain ⟨hint, hh, body⟩ := Option.bind_eq_some_iff.mp h
  apply reserved_sound (sem := fun _ => Diagnostic.meaning op) body
  intro mem s vs e _
  obtain ⟨event, -, request⟩ := diagnosticHint_request hh e.inputs
  exact ⟨[], rfl, rfl, rfl, event, request⟩

theorem diagnosticImpl_constrained (h : diagnosticImpl op ins = some c) :
    c.HintsConstrained (Diagnostic.meaning op) ins :=
  hintsConstrained (Diagnostic.meaning_det op) (diagnosticImpl_sound h)

end HairyCairoSpec.Refine
