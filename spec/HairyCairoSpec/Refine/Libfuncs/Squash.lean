import HairyCairoSpec.Refine.Squash.Inputs

/-! # Dictionary squash refinement

The invocation has an unknown AP delta. The dynamic accounting witness
records the actual number of distinct-key and repeated-access iterations,
the comparison routes, the final stack height and the step count. No
fixed AP value or fixed step count is inferred from the certificate.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace Squash

/-- These references read the final five stack cells. -/
def outputs : List RefExpr :=
  [[.deref ⟨.ap,-5⟩], [.deref ⟨.ap,-4⟩], [.deref ⟨.ap,-3⟩],
   [.deref ⟨.ap,-2⟩, .deref ⟨.ap,-1⟩]]

/-- Code and exit shape. The dynamic proof supplies the AP and step
data instead of reading the branch's fixed-cost fields. -/
def compiled (x : Inputs) : Compiled :=
  ⟨x.push.emit 0 ++ body, [⟨.fallthrough, 0, 0, outputs⟩], 0, none⟩

theorem size (x : Inputs) : (compiled x).size = x.width + 180 := by
  change codeSize (x.push.emit 0 ++ body) = _
  rw [← body_size]
  simp only [Inputs.width, codeSize, List.map_append, List.sum_append]

/-- The same protocol determines the step count and the AP movement. -/
def account : Accounting := fun H vs b ws n d =>
  b = 0 ∧ ∃ r g a e r' g' a' p q u,
    vs = [[r], [g], [a], [e]] ∧ ws = [[r'], [g'], [a'], [p, q]] ∧
    Dictionary.Trace H r g a e r' g' a' p q u ∧ n = u.steps ∧ d = u.space

private theorem output_values (w : Walk) (p f : Nat) :
    evalRefs w.mem ⟨w.base + w.size, p+5, f⟩ outputs =
      some [[get w.mem p], [get w.mem (p+1)], [get w.mem (p+2)],
        [get w.mem (p+3), get w.mem (p+4)]] := by
  have cell : ∀ i : Nat, CellRef.read w.mem ⟨w.base+w.size, p+5, f⟩
      ⟨.ap, (i : Int) - 5⟩ = some (get w.mem (p+i)) := by
    intro i
    exact ((Slot.a i).read w.mem _ p f 5 0).trans (w.read _)
  have h0 : CellRef.read w.mem ⟨w.base+w.size, p+5, f⟩ ⟨.ap, -5⟩ = some (get w.mem p) := cell 0
  have h1 : CellRef.read w.mem ⟨w.base+w.size, p+5, f⟩ ⟨.ap, -4⟩ = some (get w.mem (p+1)) := cell 1
  have h2 : CellRef.read w.mem ⟨w.base+w.size, p+5, f⟩ ⟨.ap, -3⟩ = some (get w.mem (p+2)) := cell 2
  have h3 : CellRef.read w.mem ⟨w.base+w.size, p+5, f⟩ ⟨.ap, -2⟩ = some (get w.mem (p+3)) := cell 3
  have h4 : CellRef.read w.mem ⟨w.base+w.size, p+5, f⟩ ⟨.ap, -1⟩ = some (get w.mem (p+4)) := cell 4
  simp [outputs, evalRefs, RefExpr.eval, CellExpr.eval, h0, h1, h2, h3, h4]

/-- The whole body from the pushed inputs to its exit, with the protocol of the run. -/
theorem Layout.execute {w : Walk} {n a f : Nat} (h : Layout w)
    (run : w.At n 4 (a+4) f) (small : f < 2 ^ 64) :
    ∃ p u, n + 4 = u.steps ∧ p + 5 = a + u.space ∧
      Dictionary.Trace w.mem (get w.mem a) (get w.mem (a+1)) (get w.mem (a+2))
        (get w.mem (a+3)) (get w.mem p) (get w.mem (p+1)) (get w.mem (p+2))
        (get w.mem (p+3)) (get w.mem (p+4)) u ∧
      w.stop = ⟨w.base + w.size, p+5, f⟩ := by
  obtain ⟨_, rfl, link, call⟩ := h.call4 run
  obtain ⟨_, p, u, eq, ap, trace, back⟩ := h.destruct (f := a) link small call
  obtain ⟨m, rfl, done⟩ := h.jump6 back
  rw [← h.size] at done
  obtain ⟨rfl, stop⟩ := Walk.finish done
  exact ⟨p, u, by omega, ap, trace, stop⟩

theorem dynamic {x : Inputs} {ins : List RefExpr} (shape : inputs ins = some x)
    (valid : (x.push.emit 0).all Instr.valid = true) :
    (compiled x).Dynamic account dictSquash.atRun ins := by
  intro limit mem s t n vs setting fit frame run exit
  rw [size] at fit run exit
  obtain ⟨load, tail⟩ := loaded_appendCode.mp setting.loaded
  obtain ⟨m, rfl, pushed, rest⟩ := enter_body valid load run exit
  have first := inputs_values shape setting.inputs pushed
  subst vs
  let base := s.pc + x.width - 4
  have lower := x.range
  have endEq : base + 184 = s.pc + (x.width + 180) := by unfold base; omega
  let w : Walk := ⟨mem, t, base, 184, by omega, by
    unfold InRange at *
    unfold base at *
    omega, setting.total⟩
  have start : w.base + 4 = s.pc + x.width := by
    change base + 4 = _
    unfold base
    omega
  have layout : Layout w := Layout.of_loaded rfl (by rw [start]; exact tail)
  have exec : w.At m 4 (s.ap+4) s.fp := by
    unfold Walk.At
    rw [start]
    apply rest.mono
    intro v hv
    exact ⟨by change v.pc < base + 184; rw [endEq]; exact hv.1.2, hv.2⟩
  obtain ⟨p, u, steps, ap, trace, stop⟩ := layout.execute (a := s.ap) exec frame
  change t = ⟨base + 184, p+5, s.fp⟩ at stop
  refine ⟨0, [[get mem p], [get mem (p+1)], [get mem (p+2)],
    [get mem (p+3), get mem (p+4)]], ⟨.fallthrough, 0, 0, outputs⟩, u.space,
    rfl, ?_, ?_, ?_, ?_, ⟨rfl, _, _, _, _, _, _, _, _, _, u, rfl, rfl, trace⟩,
    ⟨rfl, _, _, _, _, _, _, _, _, _, u, rfl, rfl, trace, steps, rfl⟩⟩
  · rw [stop, size]; exact endEq
  · rw [stop]; exact ap
  · rw [stop]
  rw [stop]
  exact output_values w p s.fp

end Squash

/-- Instantiate the four pushes and the fixed recursive body. -/
def dictSquashImpl (ins : List RefExpr) : Option Compiled := do
  let x ← Squash.inputs ins
  if (x.push.emit 0).all Instr.valid then some (Squash.compiled x) else none

theorem dictSquashImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : dictSquashImpl ins = some c) : c.Dynamic Squash.account dictSquash.atRun ins := by
  unfold dictSquashImpl at h
  obtain ⟨x, shape, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i valid
    cases h
    exact Squash.dynamic shape valid
  cases h

end HairyCairoSpec.Refine
