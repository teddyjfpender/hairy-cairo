import HairyCairoChecker.Math.Direct
import HairyCairoChecker.Source.Construct

/-! # Standalone executions of fixed-layout families

A concrete frame for one admitted layout and input: the actual builder
output from word 1, the input cells and any hint cells. `derive_family`
follows the code and closes every side condition. The generic refinement
then supplies the outcome and the rule's law.
-/

namespace HairyCairoChecker.Math.Direct

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value

/-- The fragment from word 1 and explicit cells elsewhere. Every address has a value. -/
def image (code : List Instr) (cells : List (Nat × Felt)) : Memory := fun a =>
  some ((cells.lookup a).getD (Felt.ofInt ((0 :: wordsOf code)[a]?.getD 0)))

/-- A complete standalone execution of the builder output, with its exact outcome and law. -/
def Realized (D : Rule) (l : D.L) (xs : List Value) : Prop :=
  ∃ T rs c mem s t n, (D.impl l).build T rs = some c ∧ c.Setting (D.sem l) rs mem s xs ∧
    RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∃ b ys, c.Outcome (D.sem l) mem s t n xs b ys ∧ D.Law l xs b ys

variable {D : Rule} {l : D.L}

/-- The outcome and law of a constructed run follow from the generic proof. -/
theorem realized (legal : D.Legal l) {T : Int} {rs : List RefExpr} {c : Compiled} {mem : Memory}
    {s t : Registers} {n : Nat} {xs : List Value}
    (built : (D.impl l).build T rs = some c) (setting : c.Setting (D.sem l) rs mem s xs)
    (run : RunS mem (fun r => InRange s.pc c.size r.pc) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Realized D l xs := by
  have run' := run.toRunIn (P := InRange s.pc c.size) fun _ h => h
  obtain ⟨b, ys, out⟩ := refines built mem s t n xs setting run' exit
  have rel : (D.sem l).rel b xs ys := by
    obtain ⟨_, _, _, _, _, _, _, r⟩ := out
    exact r
  exact ⟨T, rs, c, mem, s, t, n, built, setting, run', exit, b, ys, out,
    D.law l legal xs b ys (D.dom l legal xs b ys setting.typed rel) rel⟩

end HairyCairoChecker.Math.Direct
