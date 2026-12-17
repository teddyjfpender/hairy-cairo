import HairyCairoSpec.Casm.Semantics

/-! # Runs of a code fragment

A libfunc body is a fragment of straight code placed at some pc. Its proof talks about runs that
start at the fragment's entry and stay inside it until they leave: `RunIn mem inside n s t` is a
run of `n` VM steps from `s` to `t` in which every state but the last has its pc in `inside`.
Every such run is a `Run` (`RunIn.toRun`), so the statements proved about `RunIn` are statements
about the normative VM.

`stepAt` is the workhorse of the libfunc proofs: at a state whose pc holds a known instruction,
the first step of a run does what `Instr.Sem` says.
-/

namespace HairyCairoSpec.Casm

/-- A run whose states, except the last, all have their pc in `inside`. -/
inductive RunIn (mem : Memory) (inside : Nat → Prop) : Nat → Registers → Registers → Prop where
  /-- Stop here. -/
  | done (s : Registers) : RunIn mem inside 0 s s
  /-- Take a step from inside, then continue. -/
  | step {n : Nat} {s t u : Registers} :
      inside s.pc → Step mem s t → RunIn mem inside n t u → RunIn mem inside (n + 1) s u

/-- `[base, base + len)`. -/
def InRange (base len : Nat) (pc : Nat) : Prop := base ≤ pc ∧ pc < base + len

instance (base len pc : Nat) : Decidable (InRange base len pc) := by
  unfold InRange; exact inferInstance

namespace RunIn

variable {mem : Memory} {inside : Nat → Prop}

/-- Forgetting the bound gives a VM run. -/
theorem toRun {n : Nat} {s t : Registers} (h : RunIn mem inside n s t) : Run mem n s t := by
  induction h with
  | done s => exact .refl s
  | step _ hs _ ih => exact .step hs ih

/-- A run that has left the region has stopped. -/
theorem stop {n : Nat} {s t : Registers} (h : RunIn mem inside n s t) (hout : ¬ inside s.pc) :
    n = 0 ∧ t = s := by
  cases h with
  | done => exact ⟨rfl, rfl⟩
  | step hin _ _ => exact absurd hin hout

/-- A run from a state that is not its last state takes a first step. -/
theorem first {n : Nat} {s u : Registers} (h : RunIn mem inside n s u) (hne : u.pc ≠ s.pc) :
    ∃ t m, n = m + 1 ∧ inside s.pc ∧ Step mem s t ∧ RunIn mem inside m t u := by
  cases h with
  | done => exact absurd rfl hne
  | step hin hs hr => exact ⟨_, _, rfl, hin, hs, hr⟩

end RunIn

/-- `Loaded` over a cons of instructions. -/
theorem loaded_cons {mem : Memory} {pc : Nat} {i : Instr} {is : List Instr} :
    Loaded mem pc (wordsOf (i :: is)) ↔ Loaded mem pc i.words ∧ Loaded mem (pc + i.size) (wordsOf is) := by
  simp only [wordsOf, List.flatMap_cons]
  rw [Loaded.append, Instr.words_length]

/-- `Loaded` over an append of instruction lists. -/
theorem loaded_appendCode {mem : Memory} {pc : Nat} {is js : List Instr} :
    Loaded mem pc (wordsOf (is ++ js)) ↔
      Loaded mem pc (wordsOf is) ∧ Loaded mem (pc + codeSize is) (wordsOf js) := by
  simp only [wordsOf, List.flatMap_append]
  rw [Loaded.append]
  have : (List.flatMap Instr.words is).length = codeSize is := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [codeSize, List.flatMap_cons, Instr.words_length] at *
  rw [this]

theorem codeSize_cons (i : Instr) (is : List Instr) : codeSize (i :: is) = i.size + codeSize is := by
  simp [codeSize]

theorem codeSize_nil : codeSize [] = 0 := rfl

theorem Instr.size_pos (i : Instr) : 0 < i.size := by
  unfold Instr.size; split <;> omega

theorem Instr.size_le (i : Instr) : i.size ≤ 2 := by
  unfold Instr.size; split <;> omega

end HairyCairoSpec.Casm
