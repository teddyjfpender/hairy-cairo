import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.Reserved
import HairyCairoSpec.Sierra.Libfuncs.Cheatcode

/-! # Two-cell test-runner response

The only instruction advances AP by two. The host sees the selector
and the dereferenced span, then fills the two cells at the original AP.
The statement theorem accounts for this exact record. The contents of
the reply depend on the separately stated external handler contract.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The four hint operands are two input references and the fixed
response locations at the entry AP and AP+1. -/
structure CheatcodeHint where
  /-- Selector from the libfunc specialization. -/
  selector : Int
  /-- Dereferenced input start. -/
  first : CellRef
  /-- Dereferenced input end. -/
  stop : CellRef
  deriving DecidableEq, Repr

/-- The builder and the hint renderer admit only two dereferences. -/
def cheatcodeHint (selector : Int) : List RefExpr → Option CheatcodeHint
  | [[.deref first, .deref stop]] => some ⟨selector, first, stop⟩
  | _ => none

/-- Evaluate the request on the actual entry state. -/
def CheatcodeHint.eval (hint : CheatcodeHint) (mem : Memory) (s : Registers) :
    Option Cheatcode.Request := do
  let a ← hint.first.read mem s
  let b ← hint.stop.read mem s
  return ⟨hint.selector, ⟨a, b⟩, s.ap⟩

/-- The two output references before the AP adjustment. -/
def cheatcodeOutputs : List RefExpr := [[.deref (tmp 0), .deref (tmp 1)]]

/-- No VM assertions constrain the two host-supplied values. -/
def cheatcodeImpl (selector : Int) (ins : List RefExpr) : Option Compiled :=
  cheatcodeHint selector ins >>= fun _ => reserved 2 [] cheatcodeOutputs

variable {selector : Int} {ins : List RefExpr} {c : Compiled} {hint : CheatcodeHint}
  {mem : Memory} {s : Registers} {vs ws : List Value}

private theorem slot (mem : Memory) (s : Registers) (i : Nat) :
    (tmp i).read mem s = mem (s.ap + i) := by
  rw [read_ap mem s i (by omega), show ((s.ap : Int)+i).toNat = s.ap+i by omega]

/-- The request uses the actual input span and the *entry* stack location.
The returned span selects the two cells written at that location. -/
theorem cheatcode_record (h : cheatcodeHint selector ins = some hint)
    (inputs : evalRefs mem s ins = some vs) (outputs : evalRefs mem s cheatcodeOutputs = some ws) :
    ∃ req, hint.eval mem s = some req ∧ req.slot = s.ap ∧
      Cheatcode.Record mem selector vs ws req := by
  unfold cheatcodeHint at h
  split at h
  case h_2 => cases h
  cases h
  simp only [cheatcodeOutputs, evalRefs, RefExpr.eval, List.mapM_cons, List.mapM_nil,
    CellExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at inputs outputs
  obtain ⟨_, ⟨a, ha, _, ⟨b, hb, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩ := inputs
  obtain ⟨_, ⟨x, hx, _, ⟨y, hy, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩ := outputs
  rw [slot] at hx hy
  exact ⟨⟨selector, ⟨a,b⟩, s.ap⟩, by simp [CheatcodeHint.eval, ha, hb], rfl, rfl, rfl,
    ⟨x,y⟩, ⟨hx,hy⟩, rfl⟩

theorem cheatcodeImpl_sound (h : cheatcodeImpl selector ins = some c) :
    c.ImplementsH (Cheatcode.meaning selector) ins := by
  obtain ⟨hint, hh, body⟩ := Option.bind_eq_some_iff.mp h
  apply reserved_sound body
  intro mem s vs e _
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (e.total s.ap)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (e.total (s.ap+1))
  have first : (tmp 0).read mem s = some x := (CellRef.read_ap0 mem s).trans hx
  have last : (tmp 1).read mem s = some y := by
    rw [slot, hy]
  have out : evalRefs mem s cheatcodeOutputs = some [[x,y]] := by
    simp [cheatcodeOutputs, evalRefs, RefExpr.eval, CellExpr.eval, first, last]
  obtain ⟨req, _, _, recd⟩ := cheatcode_record hh e.inputs out
  exact ⟨_, out, rfl, req, recd⟩

/-- External interpretation of the exact invocation. The runner must
provide the transcript at this AP, with the evaluated selector and span. -/
theorem cheatcode_handled {host : Cheatcode.Handler} {req : Cheatcode.Request}
    (h : cheatcodeHint selector ins = some hint) (inputs : evalRefs mem s ins = some vs)
    (outputs : evalRefs mem s cheatcodeOutputs = some ws) (request : hint.eval mem s = some req)
    (valid : Cheatcode.Contract host mem req) :
    req.slot = s.ap ∧ ∃ (start answer : Cheatcode.Span) (input output : Value),
      vs = start.values ∧ ws = answer.values ∧ start.Contains mem input ∧
      answer.Contains mem output ∧ host selector input output := by
  obtain ⟨_, eq, slot, recd⟩ := cheatcode_record h inputs outputs
  cases Option.some.inj (eq.symm.trans request)
  exact ⟨slot, recd.handled valid⟩

end HairyCairoSpec.Refine
