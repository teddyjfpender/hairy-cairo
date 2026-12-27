import HairyCairoChecker.Math.Direct
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # Standalone executions of fixed-layout families

A concrete frame for one admitted layout and input: the actual builder
output from word 1, the input cells and any hint cells. `follow` executes
the code with the verified machine step. The generic refinement then supplies
the outcome and the rule's law.
-/

namespace HairyCairoChecker.Math.Direct

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value

/-- The fragment from word 1 and explicit cells elsewhere. Every address has a value. -/
def image (code : List Instr) (cells : List (Nat × Felt)) : Memory := fun a =>
  some ((cells.lookup a).getD (Felt.ofInt ((0 :: wordsOf code)[a]?.getD 0)))

/-- Cells behind the code leave every word of the code in place. -/
theorem image_loaded {code : List Instr} {cells : List (Nat × Felt)}
    (behind : cells.all (fun c => decide ((wordsOf code).length < c.1)) = true) :
    Loaded (image code cells) 1 (wordsOf code) := by
  intro i h
  have free : cells.lookup (1 + i) = none := List.lookup_eq_none_iff.mpr fun c mem => by
    have := of_decide_eq_true (List.all_eq_true.mp behind c mem)
    exact bne_iff_ne.mpr (by omega)
  rw [image, free, Nat.add_comm 1 i]
  simp [h]

/-- A complete standalone execution of the builder output, with its exact outcome and law. -/
def Realized (D : Rule) (l : D.L) (xs : List Value) : Prop :=
  ∃ T rs c mem s t n, (D.impl l).build T rs = some c ∧ c.Setting (D.sem l) rs mem s xs ∧
    RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∃ b ys, c.Outcome (D.sem l) mem s t n xs b ys ∧ D.Law l xs b ys

/-- Execute `n` instructions, with every state before the last one live. -/
def follow (mem : Memory) (live : Registers → Prop) [DecidablePred live] :
    (n : Nat) → (s : Registers) → Option {t // RunS mem live n s t}
  | 0, s => some ⟨s, .done s⟩
  | n + 1, s =>
    if h : live s then
      (V1.Automatic.hop mem s).bind fun u =>
        (follow mem live n u.val).map fun t => ⟨t.val, .step h u.property t.property⟩
    else none

/-- Whether `n` live instructions lead to exactly these registers. -/
def reaches (mem : Memory) (live : Registers → Prop) [DecidablePred live] (n : Nat) (s t : Registers) : Bool :=
  (follow mem live n s).any fun u => decide (u.val = t)

theorem followed {mem : Memory} {live : Registers → Prop} [DecidablePred live] {n : Nat} {s t : Registers}
    (ok : reaches mem live n s t = true) : RunS mem live n s t := by
  obtain ⟨u, _, e⟩ := (Option.any_eq_true ..).mp ok
  exact of_decide_eq_true e ▸ u.property

variable {D : Rule} {l : D.L}

/-- The outcome and law of a constructed run follow from the generic proof. -/
theorem realized (legal : D.Legal l) {T : Int} {rs : List RefExpr} {c : Compiled} {mem : Memory}
    {s t : Registers} {n : Nat} {xs : List Value}
    (built : (D.impl l).build T rs = some c) (setting : c.Setting (D.sem l) rs mem s xs)
    (run : RunS mem (fun r => InRange s.pc c.size r.pc) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Realized D l xs := by
  have run' := run.toRunIn (P := InRange s.pc c.size) fun _ h => h
  obtain ⟨b, ys, out⟩ := refines built mem s t n xs setting run' exit
  exact ⟨T, rs, c, mem, s, t, n, built, setting, run', exit, b, ys, out,
    D.law l legal xs b ys (D.dom l legal xs b ys setting.typed out.rel) out.rel⟩

end HairyCairoChecker.Math.Direct
