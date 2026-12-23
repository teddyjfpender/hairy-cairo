import HairyCairoSpec.Refine.Reference
import HairyCairoSpec.Sierra.Libfunc

/-! # What it means for CASM to implement a libfunc

A libfunc implementation, specialised to the references of its arguments, is a `Compiled`:
the instructions it emits and, per branch, where control leaves, how `ap` moves, how many steps
it takes and where the outputs are. `Compiled.Implements sem ins` is obligation OBL-LF-REFINE
together with OBL-LF-AP and the step count of OBL-LF-COST (`docs/spec/04-certificates.md` §4.3):

> For every memory that holds the code and gives the inputs values allowed by `sem.pre`, every
> VM run from the entry that leaves the code leaves through a declared exit `b`, with `ap`
> moved by the declared amount, `fp` unchanged, after the declared number of steps, and with
> outputs whose values `sem.rel b` allows.

The memory is universally quantified, so every value a prover could supply through a hint is
covered. When the Sierra relation is deterministic and ignores the heap, `hintsConstrained`
proves that runs on the same input values agree on the branch and on every output value.
Memory-backed relations constrain the record in the actual heap. A witness-producing
operation can also defer its value check to the following verifier. `Deferred.lean` proves
that the checked continuation strengthens the local relation to the exact result.

Hypotheses the glue discharges (`Refine/Glue.lean`, certificate checks):
* `s.pc` and `s.ap` are below `2^64` (addresses are real addresses);
* every exit lies outside the fragment (branch targets are the starts of other statements);
* the range-check cells the code reads are range-checked (`RcHyp`): the pointer's segment
  holds values below `2^128` up to where the code reads.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Where a branch leaves the fragment. -/
inductive Exit where
  /-- Falls through to the next statement. -/
  | fallthrough
  /-- Leaves by the relative jump at offset `at` with immediate `offset`. -/
  | jump (at_ : Nat) (offset : Int)
  deriving DecidableEq, Repr

/-- The pc an exit reaches, for a fragment of `size` words at `base`. -/
def Exit.pc (base size : Nat) : Exit → Nat
  | .fallthrough => base + size
  | .jump j k => (base + j + (Felt.ofInt k).val) % PRIME

/-- Exact path length can depend on an internal conditional jump even
when both of its arms reach the same Sierra exit. The test is evaluated
in the entry frame of the write-once memory. -/
inductive StepCount where
  /-- A path with a fixed instruction count. -/
  | fixed (n : Nat)
  /-- The two exact counts for a zero or nonzero test of the named cell. -/
  | test (cell : CellRef) (z nz : Nat)
  /-- Concatenate exact counts for consecutive blocks. -/
  | thenDo (first next : StepCount)
  /-- Count a conditional instruction and the selected nested arm. -/
  | fork (cell : CellRef) (z nz : StepCount)
  deriving DecidableEq, Repr

instance : Coe Nat StepCount := ⟨.fixed⟩
instance (n : Nat) : OfNat StepCount n := ⟨.fixed n⟩

/-- Number of instructions on the path selected by this run's memory. -/
def StepCount.eval (mem : Memory) (s : Registers) : StepCount → Nat
  | .fixed n => n
  | .test cell z nz => if cell.read mem s = some 0 then z else nz
  | .thenDo a b => a.eval mem s + b.eval mem s
  | .fork cell z nz => 1 + (if cell.read mem s = some 0 then z.eval mem s else nz.eval mem s)

@[simp] theorem StepCount.eval_fixed (mem : Memory) (s : Registers) (n : Nat) :
    StepCount.eval mem s (.fixed n) = n := rfl

/-- Worst-case number of steps on this branch, independent of the prover. -/
def StepCount.upper : StepCount → Nat
  | .fixed n => n
  | .test _ z nz => max z nz
  | .thenDo a b => a.upper + b.upper
  | .fork _ z nz => 1 + max z.upper nz.upper

theorem StepCount.eval_le_upper (steps : StepCount) (mem : Memory) (s : Registers) :
    steps.eval mem s ≤ steps.upper := by
  induction steps with
  | fixed => exact Nat.le_refl _
  | test =>
    simp only [StepCount.eval, StepCount.upper]
    split <;> omega
  | thenDo a b ha hb => exact Nat.add_le_add ha hb
  | fork c z nz hz hn =>
    simp only [StepCount.eval, StepCount.upper]
    split <;> omega

/-- How many range-check cells an invocation relies on. The count may depend on the path: an
internal conditional tests one cell, and each arm checks its own number of cells. As with
`StepCount`, the test is evaluated in the entry frame of the write-once memory, so the count is
a fact about the run and not a choice of the prover's annotation. -/
inductive RcUses where
  /-- The same cells on every path. -/
  | fixed (n : Nat)
  /-- The cells relied on when the named cell is zero, and when it is not. -/
  | test (cell : CellRef) (z nz : Nat)
  deriving DecidableEq, Repr

instance : Coe Nat RcUses := ⟨.fixed⟩
instance (n : Nat) : OfNat RcUses n := ⟨.fixed n⟩

/-- The cells relied on by the path this run's memory selects. -/
def RcUses.eval (mem : Memory) (s : Registers) : RcUses → Nat
  | .fixed n => n
  | .test cell z nz => if cell.read mem s = some 0 then z else nz

/-- The maximum over all paths. -/
def RcUses.upper : RcUses → Nat
  | .fixed n => n
  | .test _ z nz => max z nz

@[simp] theorem RcUses.eval_fixed (mem : Memory) (s : Registers) (n : Nat) :
    RcUses.eval mem s (.fixed n) = n := rfl

theorem RcUses.eval_le_upper (u : RcUses) (mem : Memory) (s : Registers) :
    u.eval mem s ≤ u.upper := by
  cases u with
  | fixed => exact Nat.le_refl _
  | test =>
    simp only [RcUses.eval, RcUses.upper]
    split <;> omega

/-- The zero arm of a path-dependent count. -/
theorem RcUses.eval_zero {mem : Memory} {s : Registers} {cell : CellRef} {z nz : Nat}
    (h : cell.read mem s = some 0) : (RcUses.test cell z nz).eval mem s = z := by
  simp [RcUses.eval, h]

/-- The nonzero arm of a path-dependent count. -/
theorem RcUses.eval_nonzero {mem : Memory} {s : Registers} {cell : CellRef} {z nz : Nat}
    (h : cell.read mem s ≠ some 0) : (RcUses.test cell z nz).eval mem s = nz := by
  simp [RcUses.eval, h]

/-- One branch of an implementation. -/
structure BranchImpl where
  /-- How control leaves. -/
  exit : Exit
  /-- `ap` increase on this branch. -/
  apChange : Nat
  /-- VM steps on this branch. -/
  steps : StepCount
  /-- Output references, evaluated at the exit state. -/
  outs : List RefExpr
  deriving DecidableEq, Repr

/-- A libfunc implementation specialised to its argument references. -/
structure Compiled where
  /-- The instructions. -/
  code : List Instr
  /-- One entry per Sierra branch, in order. -/
  branches : List BranchImpl
  /-- Range-check cells the executed path relies on. -/
  rcUses : RcUses := 0
  /-- The range-check pointer argument, as upstream's `buffer`: the cell holding the pointer and
  the offset already added to it, so a path reads `[[cell] + offset + j]` only
  for `j` below its own count. -/
  rcBase : Option (CellRef × Nat) := none
  deriving DecidableEq, Repr

/-- Size of the code in words. -/
def Compiled.size (c : Compiled) : Nat := codeSize c.code

/-- Every cell in `[p, p + k)` that holds a value holds one below `2^128`. -/
def RcValid (mem : Memory) (p : Felt) (k : Nat) : Prop :=
  ∀ j, j < k → ∀ v, mem (p.val + j) = some v → v.val < 2 ^ 128

/-- The range-check hypothesis of an implementation at entry state `s`: the cells the path from
`s` relies on through its range-check pointer were range-checked by the builtin. The path is the
one this memory selects. A cell only another path uses is not assumed checked, because the
pointer this path hands on need not cover it. -/
def RcHyp (mem : Memory) (s : Registers) (c : Compiled) : Prop :=
  ∀ cell k, c.rcBase = some (cell, k) → ∀ p, cell.read mem s = some p → RcValid mem p (k + c.rcUses.eval mem s)

/-- A window that covers every path covers the executed one. -/
theorem RcHyp.of_upper {mem : Memory} {s : Registers} {c : Compiled}
    (h : ∀ cell k, c.rcBase = some (cell, k) → ∀ p, cell.read mem s = some p →
      RcValid mem p (k + c.rcUses.upper)) : RcHyp mem s c := by
  intro cell k hb p hp j hj
  have := c.rcUses.eval_le_upper mem s
  exact h cell k hb p hp j (by omega)

/-- The conclusion for one run: it left through branch `b`, as declared. -/
def Compiled.Outcome (c : Compiled) (sem : LibfuncSem) (mem : Memory) (s t : Registers) (n : Nat)
    (vals : List Value) (b : Nat) (outs : List Value) : Prop :=
  ∃ br, c.branches[b]? = some br ∧
    t.pc = br.exit.pc s.pc c.size ∧ t.ap = s.ap + br.apChange ∧ t.fp = s.fp ∧ n = br.steps.eval mem s ∧
    evalRefs mem t br.outs = some outs ∧ sem.rel b vals outs

/-- The hypotheses under which a run from `s` is considered. -/
structure Compiled.Setting (c : Compiled) (sem : LibfuncSem) (ins : List RefExpr)
    (mem : Memory) (s : Registers) (vals : List Value) : Prop where
  /-- The code is in memory at the entry. -/
  loaded : Loaded mem s.pc (wordsOf c.code)
  /-- Registers are real addresses. -/
  pcBound : s.pc < 2 ^ 64
  /-- Registers are real addresses. -/
  apBound : s.ap < 2 ^ 64
  /-- Every exit is outside the code. -/
  exitsOutside : ∀ br ∈ c.branches, ¬ InRange s.pc c.size (br.exit.pc s.pc c.size)
  /-- The inputs have these values. -/
  inputs : evalRefs mem s ins = some vals
  /-- The inputs are well typed. -/
  typed : sem.pre vals
  /-- The consumed range-check cells were checked by the builtin. -/
  rc : RcHyp mem s c
  /-- Memory is total: every address holds a value. The AIR's memory is a function on a
  contiguous range, holes included, so every execution's memory extends to a total one with the
  same runs. Only `alloc_local` needs this (its cells are written later, by `store_local`). -/
  total : ∀ a, (mem a).isSome

/-- **OBL-LF-REFINE, -AP and the step count of -COST.** -/
def Compiled.Implements (c : Compiled) (sem : LibfuncSem) (ins : List RefExpr) : Prop :=
  ∀ (mem : Memory) (s t : Registers) (n : Nat) (vals : List Value),
    c.Setting sem ins mem s vals →
    RunIn mem (InRange s.pc c.size) n s t → ¬ InRange s.pc c.size t.pc →
    ∃ b outs, c.Outcome sem mem s t n vals b outs

/-- **OBL-LF-REFINE for a relation that reads the heap.** The heap the relation reads is the
run's own memory: Cairo memory is write-once, so the cells a box or an array occupies hold, at
every step, what the code that wrote them wrote (`Sierra.Heap`). For a relation that ignores the
heap this is `Implements` (`Compiled.Implements.heap`). -/
def Compiled.ImplementsH (c : Compiled) (sem : HeapSem) (ins : List RefExpr) : Prop :=
  ∀ (mem : Memory) (s t : Registers) (n : Nat) (vals : List Value),
    c.Setting (sem mem) ins mem s vals →
    RunIn mem (InRange s.pc c.size) n s t → ¬ InRange s.pc c.size t.pc →
    ∃ b outs, c.Outcome (sem mem) mem s t n vals b outs

/-- A refinement of a heap-independent relation is one for every heap. -/
theorem Compiled.Implements.heap {c : Compiled} {sem : LibfuncSem} {ins : List RefExpr}
    (h : c.Implements sem ins) : c.ImplementsH (fun _ => sem) ins := h

/-- **OBL-LF-HINT, as a property of whole runs.** Two runs from the same input values, whatever
the hints wrote, leave through the same branch with the same output values. -/
def Compiled.HintsConstrained (c : Compiled) (sem : LibfuncSem) (ins : List RefExpr) : Prop :=
  ∀ (mem₁ mem₂ : Memory) (s₁ s₂ t₁ t₂ : Registers) (n₁ n₂ : Nat) (vals : List Value),
    c.Setting sem ins mem₁ s₁ vals → c.Setting sem ins mem₂ s₂ vals →
    RunIn mem₁ (InRange s₁.pc c.size) n₁ s₁ t₁ → ¬ InRange s₁.pc c.size t₁.pc →
    RunIn mem₂ (InRange s₂.pc c.size) n₂ s₂ t₂ → ¬ InRange s₂.pc c.size t₂.pc →
    ∃ b outs, c.Outcome sem mem₁ s₁ t₁ n₁ vals b outs ∧ c.Outcome sem mem₂ s₂ t₂ n₂ vals b outs

/-- A refinement of a deterministic libfunc constrains every hint. -/
theorem hintsConstrained {c : Compiled} {sem : LibfuncSem} {ins : List RefExpr}
    (hdet : sem.Deterministic) (h : c.Implements sem ins) : c.HintsConstrained sem ins := by
  intro mem₁ mem₂ s₁ s₂ t₁ t₂ n₁ n₂ vals h₁ h₂ r₁ o₁ r₂ o₂
  obtain ⟨b₁, outs₁, hc₁⟩ := h mem₁ s₁ t₁ n₁ vals h₁ r₁ o₁
  obtain ⟨b₂, outs₂, hc₂⟩ := h mem₂ s₂ t₂ n₂ vals h₂ r₂ o₂
  have rel₁ : sem.rel b₁ vals outs₁ := by obtain ⟨_, _, _, _, _, _, _, r⟩ := hc₁; exact r
  have rel₂ : sem.rel b₂ vals outs₂ := by obtain ⟨_, _, _, _, _, _, _, r⟩ := hc₂; exact r
  obtain ⟨rfl, rfl⟩ := hdet vals b₁ b₂ outs₁ outs₂ h₁.typed rel₁ rel₂
  exact ⟨b₁, outs₁, hc₁, hc₂⟩

/-- An implementation with no code: the run is empty and the single branch falls through. -/
theorem implements_of_noCode {outs : List RefExpr} {sem : LibfuncSem} {ins : List RefExpr}
    (h : ∀ mem s vals, evalRefs mem s ins = some vals → sem.pre vals →
      ∃ ovs, evalRefs mem s outs = some ovs ∧ sem.rel 0 vals ovs) :
    (Compiled.mk [] [⟨.fallthrough, 0, 0, outs⟩] 0 none).Implements sem ins := by
  intro mem s t n vals hs hrun _
  have hout : ¬ InRange s.pc (Compiled.size ⟨[], [⟨.fallthrough, 0, 0, outs⟩], 0, none⟩) s.pc := by
    simp [InRange, Compiled.size, codeSize_nil]
  obtain ⟨ovs, hovs, hrel⟩ := h mem s vals hs.inputs hs.typed
  obtain ⟨rfl, rfl⟩ := hrun.stop hout
  exact ⟨0, ovs, _, rfl, by simp [Exit.pc, Compiled.size, codeSize_nil], by simp, rfl, rfl, hovs, hrel⟩

end HairyCairoSpec.Refine
