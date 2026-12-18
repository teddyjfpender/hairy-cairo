import HairyCairoSpec.Refine.Soundness
import HairyCairoSpec.Refine.Glue

/-! # Runtime return instructions

A cost-table fetch in upstream CASM calls the word immediately after the
program. The runner places a RET there and the builtin price pointer in
the next word. Treat both the call and return as real VM steps. The caller
does not get to assume what an arbitrary instruction at that address does.

A plain execution can be restricted to the original code interval. A run
with helper calls enabled can additionally execute a loaded RET in the
constant segments or at the end of the program. Only an invocation certified with that specific helper
can include that address in its local run.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Program counter allowed for the whole run. Selecting false recovers
the original code-only condition. -/
def programPc (mem : Memory) (enabled : Bool) (base codeSize limit pc : Nat) : Prop :=
  InRange base codeSize pc ∨
    (enabled = true ∧ base + codeSize ≤ pc ∧ pc ≤ limit ∧ Loaded mem pc retInstr.words)

/-- A helper either belongs to the runner or anchors a constant segment.
For a constant, record the position and exact word sequence to be read. -/
inductive RetTarget where
  /-- The external RET immediately after the bytecode. -/
  | runtime
  /-- A RET followed by zero or more constants in the bytecode. -/
  | constant (skip : Nat) (words : List Int)
  deriving Repr, DecidableEq

/-- A relative CALL and the data needed by its body. -/
structure RetSite where
  /-- Word offset of the RET from the CALL. -/
  delta : Nat
  /-- Whether the RET provides a runtime service or anchors static data. -/
  kind : RetTarget := .runtime
  deriving Repr, DecidableEq

/-- Both the helper and any data used by this invocation must be in
the checked layout. Code ends before any helper. -/
def RetSite.placed (site : RetSite) (codeSize offset : Nat) (ws : List Int) : Bool :=
  let k := offset + site.delta
  codeSize ≤ k && k ≤ ws.length &&
    match site.kind with
    | .runtime => k == ws.length
    | .constant skip words =>
      (ws.drop k).take retInstr.words.length == retInstr.words &&
      k + 1 + skip + words.length ≤ ws.length &&
      (ws.drop (k + 1 + skip)).take words.length == words

theorem RetSite.bounds {r : RetSite} {size offset : Nat} {ws : List Int}
    (h : r.placed size offset ws = true) :
    size ≤ offset + r.delta ∧ offset + r.delta ≤ ws.length := by
  simp only [placed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The precondition on data for the local proof. This is discharged
from the actual loaded bytecode in Realizes.outcome. -/
def RetTarget.cells (kind : RetTarget) (mem : Memory) (pc : Nat) : Prop :=
  match kind with
  | .runtime => True
  | .constant skip words =>
    pc + 1 + skip < 2 ^ 64 ∧ Loaded mem (pc + 1 + skip) words

/-- The region of a single invocation, optionally including its helper. -/
def fragmentPc (helper : Option RetSite) (start size pc : Nat) : Prop :=
  InRange start size pc ∨ ∃ k, helper = some k ∧ pc = start + k.delta

/-- The helper must be the loaded RET instruction. -/
def helperPc (mem : Memory) (start size k pc : Nat) : Prop :=
  InRange start size pc ∨ (pc = start + k ∧ Loaded mem pc retInstr.words)

/-- Per-invocation proof for a call to a runtime helper. The next ap
bound is a direct consequence of the whole program's reachable-state
bound. The frame bound follows from the stack discipline of calls. -/
def Compiled.WithRet (c : Compiled) (k : Nat) (sem : ExecSem) (ins : List RefExpr)
    (kind : RetTarget := .runtime) : Prop :=
  ∀ mem s t n vals,
    c.Setting (sem ⟨mem, s.pc + k⟩) ins mem s vals →
    kind.cells mem (s.pc + k) → s.pc + k < 2 ^ 64 → s.fp < 2 ^ 64 →
    (0 < c.size → ∀ v, Step mem s v → v.ap < 2 ^ 64) →
    RunIn mem (helperPc mem s.pc c.size k) n s t →
    ¬ fragmentPc (some ⟨k, kind⟩) s.pc c.size t.pc →
    ∃ b outs, c.Outcome (sem ⟨mem, s.pc + k⟩) mem s t n vals b outs

/-- Ordinary proofs only read the heap. A helper proof must additionally
establish its contract for the physical end of the loaded bytecode. -/
def Compiled.Realizes (c : Compiled) (helper : Option RetSite) (sem : ExecSem)
    (ins : List RefExpr) : Prop :=
  match helper with
  | none => ∀ limit, c.ImplementsH (fun H => sem ⟨H, limit⟩) ins
  | some ⟨k, .runtime⟩ => c.WithRet k sem ins
  | some ⟨k, .constant skip words⟩ =>
    ∀ limit, c.WithRet k (fun r => sem ⟨r.heap, limit⟩) ins (.constant skip words)

/-- Compose either kind of proof with the invocation's placement and
the actual run in its fragment of the program. -/
theorem Compiled.Realizes.outcome {c : Compiled} {helper : Option RetSite} {sem : ExecSem}
    {ins : List RefExpr} {mem : Memory} {s t : Registers} {n : Nat} {vals : List Value}
    {base size offset : Nat} {ws : List Int} {enabled : Bool}
    (proof : c.Realizes helper sem ins)
    (place : helper.all (fun r => r.placed size offset ws) = true)
    (start : s.pc = base + offset) (load : Loaded mem base ws)
    (bounded : base + ws.length < 2 ^ 64)
    (setting : c.Setting (sem ⟨mem, base + ws.length⟩) ins mem s vals)
    (frame : s.fp < 2 ^ 64)
    (after : 0 < c.size → ∀ v, Step mem s v → v.ap < 2 ^ 64)
    (run : RunIn mem (fun pc => fragmentPc helper s.pc c.size pc ∧
      programPc mem enabled base size (base + ws.length) pc) n s t)
    (exit : ¬ fragmentPc helper s.pc c.size t.pc) :
    ∃ b outs, c.Outcome (sem ⟨mem, base + ws.length⟩) mem s t n vals b outs := by
  cases helper with
  | none =>
    apply proof (base + ws.length) mem s t n vals setting
    · exact run.mono fun pc h => by simpa [fragmentPc] using h.1
    · exact fun h => exit (Or.inl h)
  | some site =>
    have atSite : site.placed size offset ws = true := place
    have bounds := RetSite.bounds atSite
    have localRun : RunIn mem (helperPc mem s.pc c.size site.delta) n s t := by
      apply run.mono
      rintro pc ⟨here, allowed⟩
      rcases here with h | ⟨_, eq, h⟩
      · exact Or.inl h
      cases eq
      refine Or.inr ⟨h, ?_⟩
      rcases allowed with inside | ⟨_, _, _, ret⟩
      · unfold InRange at inside; omega
      · exact ret
    obtain ⟨k, kind⟩ := site
    change size ≤ offset + k ∧ offset + k ≤ ws.length at bounds
    cases kind with
    | runtime =>
      simp only [RetSite.placed, Bool.and_eq_true, beq_iff_eq] at atSite
      have addr : s.pc + k = base + ws.length := by omega
      rw [← addr] at setting ⊢
      exact proof mem s t n vals setting trivial (by omega) frame after localRun exit
    | constant skip cells =>
      simp only [RetSite.placed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at atSite
      have data := Loaded.slice load (vs := cells) (a := offset + k + 1 + skip)
        ⟨atSite.2.1.2, atSite.2.2⟩
      rw [show base + (offset + k + 1 + skip) = s.pc + k + 1 + skip by omega] at data
      exact proof (base + ws.length) mem s t n vals setting ⟨by omega, data⟩
        (by omega) frame after localRun exit

end HairyCairoSpec.Refine
