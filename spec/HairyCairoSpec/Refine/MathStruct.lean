import HairyCairoSpec.Math.Struct
import HairyCairoSpec.Refine.Libfuncs.Locals

/-! # Reference and value preservation of nominal products

The split widths must match the lengths of the ordered field values.
The same partition law holds for arbitrary deferred reference expressions,
including the zero-width members that have no physical memory cells.
-/

namespace HairyCairoSpec.Refine.MathStruct

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Math.Struct

variable {α : Type} {op : Op} {widths : List Nat} {vs : List Value} {c : Compiled}
  {mem : Memory} {s t : Registers} {rs : List RefExpr} {steps : Nat}

/-- The reference partition for any list of fields is exactly invertible. -/
theorem partition (fields : List (List α)) :
    splitBy (fields.map List.length) fields.flatten = fields := by
  induction fields with
  | nil => rfl
  | cons _ _ ih => simp [splitBy, ih]

/-- No reference is duplicated, permuted or lost on a complete split. -/
theorem consume {xs : List α} (size : xs.length = widths.sum) :
    (splitBy widths xs).flatten = xs := by
  induction widths generalizing xs with
  | nil => simp_all [splitBy]
  | cons w ws ih =>
    simp only [List.sum_cons] at size
    simp [splitBy, ih (xs := xs.drop w) (by simp [size])]

/-- Arguments after erasing nominal tags. -/
def inputs (op : Op) (vs : List (List α)) : List (List α) :=
  if op = .pack then vs else [vs.flatten]

/-- Results after erasing nominal tags. -/
def outputs (op : Op) (vs : List (List α)) : List (List α) :=
  if op = .pack then [vs.flatten] else vs

theorem input_cells (op : Op) (layout : Layout) (ms : List (Packet α)) :
    (input op layout ms).map Prod.snd = inputs op (ms.map Prod.snd) := by
  cases op <;> simp [input, inputs, product, List.flatMap_def]

theorem output_cells (op : Op) (layout : Layout) (ms : List (Packet α)) :
    (answer op layout ms).outputs.map Prod.snd = outputs op (ms.map Prod.snd) := by
  cases op <;> simp [answer, outputs, product, List.flatMap_def]

/-- The Sierra relation for each direction. -/
def sem (op : Op) (widths : List Nat) : LibfuncSem :=
  if op = .pack then structConstruct else structDeconstruct widths

/-- Admission and exact results for the Sierra relation. -/
theorem relation (op : Op) (size : vs.map List.length = widths) :
    (sem op widths).pre (inputs op vs) ∧
      ∀ b ys, (sem op widths).rel b (inputs op vs) ys ↔ b = 0 ∧ ys = outputs op vs := by
  subst widths
  cases op <;> simp [sem, inputs, outputs, structConstruct, structDeconstruct, partition]

/-- The actual reference builders, including the width check on deconstruction. -/
def build (op : Op) (widths : List Nat) (rs : List RefExpr) : Option Compiled :=
  if op = .pack then structConstructImpl rs else structDeconstructImpl widths rs

/-- A single fallthrough with no instruction, pointer movement, or builtin use. -/
def empty (outs : List RefExpr) : Compiled :=
  ⟨[], [⟨.fallthrough, 0, 0, outs⟩], 0, none⟩

private theorem implements (built : build op widths rs = some c) :
    c.Implements (sem op widths) rs := by
  unfold sem build at *
  split at built <;> rename_i h
  · rw [ite_eq_left h]
    exact structConstructImpl_sound built
  · rw [ite_eq_right h]
    exact structDeconstructImpl_sound built

private theorem sizes (evaluated : evalRefs mem s rs = some vs) :
    rs.map List.length = vs.map List.length := by
  induction rs generalizing vs with
  | nil => cases evaluated; rfl
  | cons _ _ ih =>
    obtain ⟨v, as, hv, ha, rfl⟩ := evalRefs_cons.mp evaluated
    simp [ih ha, mapM_length hv]

private theorem preserves (built : build op widths rs = some c) :
    ∃ refs, c = empty refs ∧ refs.flatten = rs.flatten := by
  unfold build at built
  split at built
  · cases built
    exact ⟨_, rfl, by simp⟩
  · unfold structDeconstructImpl at built
    split at built <;> try contradiction
    split at built <;> try contradiction
    next size =>
      cases built
      exact ⟨_, rfl, by simp [consume size]⟩

/-- A complete local effect with no writes, no control transfer and the exact
ordered references at the declared field boundaries. -/
structure Corresponds (op : Op) (widths : List Nat) (c : Compiled) (rs : List RefExpr)
    (mem : Memory) (s t : Registers) (steps : Nat) (xs : List Value) (e : Effect Felt) : Prop where
  /-- The actual branch and evaluated output references. -/
  result : c.Outcome (sem op widths) mem s t steps xs e.branch (e.outputs.map Prod.snd)
  /-- PC, AP and FP do not move. -/
  unchanged : t = s
  /-- The effect has no writes. -/
  writes : e.writes = []
  /-- No allocation. -/
  advance : e.advance = 0
  /-- No executed instructions. -/
  count : steps = e.steps ∧ steps = 0
  /-- The output references are exactly the same expressions, re-grouped in order. -/
  references : ∃ out, c = empty out ∧ out.flatten = rs.flatten ∧
    out.map List.length = e.outputs.map (fun m => m.2.length)

/-- Every exiting run agrees with the entire effect, for arbitrary evaluable input references. -/
theorem all_exits (layout : Layout) {ms : List (Packet Felt)}
    (size : (ms.map Prod.snd).map List.length = widths)
    (built : build op widths rs = some c)
    (setting : c.Setting (sem op widths) rs mem s ((input op layout ms).map Prod.snd))
    (trace : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Corresponds op widths c rs mem s t steps ((input op layout ms).map Prod.snd) (answer op layout ms) := by
  rw [input_cells] at setting ⊢
  obtain ⟨b, ys, result⟩ := implements built mem s t steps _ setting trace exit
  have exactResult := (relation op size).2 b ys
  obtain ⟨rfl, rfl⟩ := exactResult.mp (by
    obtain ⟨_, _, _, _, _, _, _, rel⟩ := result
    exact rel)
  obtain ⟨refs, rfl, cells⟩ := preserves built
  obtain ⟨rfl, rfl⟩ := trace.stop (by simp [empty, InRange, Compiled.size, codeSize_nil])
  refine ⟨?_, rfl, rfl, rfl, ⟨rfl,rfl⟩, refs, rfl, cells, ?_⟩
  · rw [output_cells]
    exact result
  · obtain ⟨br, found, _, _, _, _, vals, _⟩ := result
    cases found
    rw [sizes vals, ← output_cells op layout, List.map_map]
    rfl

/-- An initial frame with all input cells immediately below AP. -/
def state (n : Nat) : Registers := ⟨0, 1+n, 1⟩

/-- Total memory with exactly the ordered input at addresses 1 through n. -/
def image (xs : List Felt) : Memory := fun i => some ((0 :: xs)[i]?.getD 0)

/-- The operands in the standalone frame. A zero-width member still has an argument. -/
def operands (op : Op) (widths : List Nat) : List RefExpr :=
  let r := stackRef widths.sum
  if op = .pack then splitBy widths r else [r]

/-- Reference-only fragment on precisely those operands. -/
def fragment (op : Op) (widths : List Nat) : Compiled :=
  let r := stackRef widths.sum
  empty (if op = .pack then [r] else splitBy widths r)

theorem built (op : Op) (widths : List Nat) :
    build op widths (operands op widths) = some (fragment op widths) := by
  have size : (stackRef widths.sum).length = widths.sum := by simp [stackRef]
  cases op <;> simp [build, operands, fragment, empty, structConstructImpl,
    structDeconstructImpl, size, consume size]

theorem ready (op : Op) (size : vs.map List.length = widths) (fit : widths.sum ≤ 32767) :
    (fragment op widths).Setting (sem op widths) (operands op widths) (image vs.flatten)
      (state widths.sum) (inputs op vs) := by
  have len : vs.flatten.length = widths.sum := by simp [← size]
  have read : (stackRef widths.sum).eval (image vs.flatten) (state widths.sum) = some vs.flatten := by
    rw [← len]
    apply stackRef_eval (a := 1) rfl
    intro i h
    simp [image, Nat.add_comm 1, List.getElem?_eq_getElem h]
  refine ⟨?_, by change (0 : Nat) < 2^64; decide, ?_, ?_, ?_, (relation op size).1,
    ?_, fun _ => rfl⟩
  · intro i h
    cases h
  · change 1 + widths.sum < 2^64
    omega
  · simp [fragment, empty, InRange, Compiled.size, codeSize_nil, Exit.pc]
  · unfold operands inputs
    split
    · rw [eval_splitBy read, ← size, partition]
    · simp [evalRefs, read]
  · intro cell k h
    contradiction

/-- Actual selected builder, a physical stack and the full agreement of the exiting run. -/
def Realized (op : Op) (layout : Layout) (ms : List (Packet Felt)) : Prop :=
  let ws := layout.fields.map Prod.snd
  let c := fragment op ws
  let s := state ws.sum
  let mem := image (ms.map Prod.snd).flatten
  let rs := operands op ws
  let args := (input op layout ms).map Prod.snd
  build op ws rs = some c ∧ c.Setting (sem op ws) rs mem s args ∧
    RunIn mem (InRange s.pc c.size) 0 s s ∧ ¬ InRange s.pc c.size s.pc ∧
    Corresponds op ws c rs mem s s 0 args (answer op layout ms)

/-- A standalone execution for every member sequence of the specified sizes. -/
theorem realized (op : Op) {layout : Layout} {ms : List (Packet Felt)}
    (shape : ms.map stamp = layout.fields) (fit : (layout.fields.map Prod.snd).sum ≤ 32767) :
    Realized op layout ms := by
  have size : (ms.map Prod.snd).map List.length = layout.fields.map Prod.snd := by
    rw [← shape, List.map_map, List.map_map]
    rfl
  have setting := ready op size fit
  rw [← input_cells op layout] at setting
  have outside : ¬ InRange (state (layout.fields.map Prod.snd).sum).pc
      (fragment op (layout.fields.map Prod.snd)).size (state (layout.fields.map Prod.snd).sum).pc := by
    simp [InRange, fragment, empty, Compiled.size, codeSize_nil]
  exact ⟨built .., setting, .done _, outside, all_exits layout size (built ..) setting (.done _) outside⟩

end HairyCairoSpec.Refine.MathStruct
