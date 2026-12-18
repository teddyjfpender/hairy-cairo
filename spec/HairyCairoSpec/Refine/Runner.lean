import HairyCairoSpec.Refine.Env
import HairyCairoSpec.Refine.Glue

/-! # Runtime return instructions

A cost-table fetch in upstream CASM calls the word immediately after the
program. The runner places a RET there and the builtin price pointer in
the next word. Treat both the call and return as real VM steps. The caller
does not get to assume what an arbitrary instruction at that address does.

A plain execution can be restricted to the original code interval. A run
with the runner enabled can additionally execute a loaded RET at the end
of the program. Only an invocation certified with that specific helper
can include that address in its local run.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Program counter allowed for the whole run. Selecting false recovers
the original code-only condition. -/
def programPc (mem : Memory) (enabled : Bool) (base codeSize limit pc : Nat) : Prop :=
  InRange base codeSize pc ∨
    (enabled = true ∧ pc = limit ∧ Loaded mem pc retInstr.words)

/-- The region of a single invocation, optionally including its helper. -/
def fragmentPc (helper : Option Nat) (start size pc : Nat) : Prop :=
  InRange start size pc ∨ ∃ k, helper = some k ∧ pc = start + k

/-- The helper must be the loaded RET instruction. -/
def helperPc (mem : Memory) (start size k pc : Nat) : Prop :=
  InRange start size pc ∨ (pc = start + k ∧ Loaded mem pc retInstr.words)

/-- Per-invocation proof for a call to a runtime helper. The next ap
bound is a direct consequence of the whole program's reachable-state
bound. The frame bound follows from the stack discipline of calls. -/
def Compiled.WithRet (c : Compiled) (k : Nat) (sem : ExecSem) (ins : List RefExpr) : Prop :=
  ∀ mem s t n vals,
    c.Setting (sem ⟨mem, s.pc + k⟩) ins mem s vals →
    s.pc + k < 2 ^ 64 → s.fp < 2 ^ 64 →
    (0 < c.size → ∀ v, Step mem s v → v.ap < 2 ^ 64) →
    RunIn mem (helperPc mem s.pc c.size k) n s t →
    ¬ fragmentPc (some k) s.pc c.size t.pc →
    ∃ b outs, c.Outcome (sem ⟨mem, s.pc + k⟩) mem s t n vals b outs

/-- Ordinary proofs only read the heap. A helper proof must additionally
establish its contract for the physical end of the loaded bytecode. -/
def Compiled.Realizes (c : Compiled) (helper : Option Nat) (sem : ExecSem)
    (ins : List RefExpr) : Prop :=
  match helper with
  | none => ∀ limit, c.ImplementsH (fun H => sem ⟨H, limit⟩) ins
  | some k => c.WithRet k sem ins

/-- Compose either kind of proof with the invocation's placement and
the actual run in its fragment of the program. -/
theorem Compiled.Realizes.outcome {c : Compiled} {helper : Option Nat} {sem : ExecSem}
    {ins : List RefExpr} {mem : Memory} {s t : Registers} {n : Nat} {vals : List Value}
    {base size offset limit : Nat} {enabled : Bool}
    (proof : c.Realizes helper sem ins)
    (place : helper.all (fun k => offset + k == limit) = true)
    (start : s.pc = base + offset) (within : size ≤ limit) (bounded : base + limit < 2 ^ 64)
    (setting : c.Setting (sem ⟨mem, base + limit⟩) ins mem s vals)
    (frame : s.fp < 2 ^ 64)
    (after : 0 < c.size → ∀ v, Step mem s v → v.ap < 2 ^ 64)
    (run : RunIn mem (fun pc => fragmentPc helper s.pc c.size pc ∧
      programPc mem enabled base size (base + limit) pc) n s t)
    (exit : ¬ fragmentPc helper s.pc c.size t.pc) :
    ∃ b outs, c.Outcome (sem ⟨mem, base + limit⟩) mem s t n vals b outs := by
  cases helper with
  | none =>
    apply proof (base + limit) mem s t n vals setting
    · exact run.mono fun pc h => by simpa [fragmentPc] using h.1
    · exact fun h => exit (Or.inl h)
  | some k =>
    have pk : offset + k = limit := by simpa using place
    have addr : s.pc + k = base + limit := by omega
    rw [← addr] at setting ⊢
    apply proof mem s t n vals setting (by omega) frame after _ exit
    apply run.mono
    rintro pc ⟨here, allowed⟩
    rcases here with h | ⟨_, eq, h⟩
    · exact Or.inl h
    cases eq
    refine Or.inr ⟨h, ?_⟩
    rcases allowed with inside | ⟨_, _, load⟩
    · unfold InRange at inside; omega
    · exact load

end HairyCairoSpec.Refine
