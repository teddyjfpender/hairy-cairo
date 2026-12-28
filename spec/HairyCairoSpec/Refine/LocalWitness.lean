import HairyCairoSpec.Refine.Implements

/-! # A local frame for constructive range-check witnesses

Code occupies the first 64 addresses at most. An FP-relative input block
starts at 64 and temporary cells start at 67. The disjoint range-check
segment starts at 128. Every address has one immutable value, including holes.
This constructs standalone executions for arbitrary mathematical operands.
It makes no placement assumption about an enclosing program.
-/

namespace HairyCairoSpec.Refine.LocalWitness

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The local runner supplies the pointer, separately from mathematical data. -/
def pointer : Felt := Felt.ofNat' 128

/-- Two arguments and the range-check pointer. -/
def binary : List RefExpr :=
  [[.deref ⟨.fp, 0⟩], [.deref ⟨.fp, 1⟩], [.deref ⟨.fp, 2⟩]]

/-- One argument and the range-check pointer. -/
def unary : List RefExpr := binary.take 2

/-- The frame has three slots. The last may be unused. -/
def start : Registers := ⟨0, 67, 64⟩

/-- Code, frame and range-check cells in disjoint regions. -/
def image (code : List Instr) (cells checks : List Felt) : Memory := fun i =>
  some (if i < 64 then Felt.ofInt ((wordsOf code)[i]?.getD 0)
    else if i < 128 then (pointer :: cells)[i - 64]?.getD 0 else checks[i - 128]?.getD 0)

/-- A terminating machine run together with the non-semantic premises
of the implementation theorem. Admission of the data is proved separately. -/
def ConstructedAt (s : Registers) (c : Compiled) (rs : List RefExpr) (xs : List Sierra.Value) : Prop :=
  ∃ mem t n, RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∀ sem : LibfuncSem, sem.pre xs → c.Setting sem rs mem s xs

/-- Frame for a primitive with a range-check input. -/
abbrev Constructed := ConstructedAt start

/-- Frame for a primitive with two scalar inputs at most and no range checks. -/
def plain : Registers := ⟨0, 12, 10⟩

/-- The range-check segment holds the given cells, and zero behind them. -/
theorem image_checks {code : List Instr} {cells checks : List Felt} {n : Nat}
    (range : ∀ v ∈ checks, v.val < 2^128) : RcValid (image code cells checks) pointer n := by
  intro j _ v hv
  change image _ _ _ (128 + j) = some v at hv
  have hv' : checks[j]?.getD 0 = v := by
    simpa [image, show ¬128 + j < 64 by omega, show ¬128 + j < 128 by omega] using hv
  rw [← hv']
  cases he : checks[j]? with
  | none => decide
  | some x => exact range x (List.mem_of_getElem? he)

theorem construct {c : Compiled} {rs : List RefExpr} {xs : List Sierra.Value}
    (cells checks : List Felt)
    (short : (wordsOf c.code).length ≤ 64)
    (outside : ∀ br ∈ c.branches, ¬ InRange start.pc c.size (br.exit.pc start.pc c.size))
    (inputs : evalRefs (image c.code cells checks) start rs = some xs)
    (rc : c.rcBase = some (⟨.fp, 0⟩, 0))
    (range : ∀ v ∈ checks, v.val < 2 ^ 128)
    (trace : ∃ t n, RunIn (image c.code cells checks) (InRange start.pc c.size) n start t ∧
      ¬ InRange start.pc c.size t.pc) : Constructed c rs xs := by
  obtain ⟨t, n, run, exited⟩ := trace
  refine ⟨_, t, n, run, exited, fun _ pre =>
    ⟨?_, by decide, by decide, outside, inputs, pre, ?_, fun _ => rfl⟩⟩
  · intro i hi
    simp [start, image, Nat.lt_of_lt_of_le hi short, List.getElem?_eq_getElem hi]
  · rintro cell k h p hp
    rw [rc] at h
    cases h
    change some pointer = some p at hp
    cases hp
    exact image_checks range

end HairyCairoSpec.Refine.LocalWitness
