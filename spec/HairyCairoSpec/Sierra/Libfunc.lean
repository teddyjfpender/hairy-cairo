import HairyCairoSpec.Felt

/-! # Libfunc semantics

A Sierra value is represented by a list of field elements, one per cell of its type
(`Sierra/Types.lean` gives the sizes). A libfunc is specified as a relation between its input
values and, for each branch, its output values; `pre` is the typing of the inputs (what a
well-typed Sierra program guarantees). The relations for the M1 libfuncs live in
`Sierra/Libfuncs/`; their CASM implementations are proved to refine them in `Refine/Libfuncs/`.

Most relations relate values only. Boxes and arrays are different: their contents live in the
heap, and a libfunc that reads one (`unbox`) needs it. Such a libfunc is specified by a relation
*per heap* (`HeapSem`). The heap is write-once (Cairo memory): a fixed map from addresses to
values, so a relation that reads it at an address reads what every write there wrote, and the
pointer model of boxes and arrays (`Sierra/Libfuncs/Array.lean`, `Sierra/Libfuncs/Box.lean`)
needs no store threaded through the execution.

A `RangeCheck` input is one cell, the builtin pointer; a libfunc that consumes `k` checks
returns the pointer plus `k`. The builtin's contract (every cell it covers holds a value below
`2^128`) is a hypothesis of the refinement (`Refine/Implements.lean`, `RcHyp`).
-/

namespace HairyCairoSpec.Sierra

/-- A value: one field element per cell. -/
abbrev Value := List Felt

/-- The semantics of a libfunc. -/
structure LibfuncSem where
  /-- Number of branches. -/
  branches : Nat
  /-- Typing of the inputs. -/
  pre : List Value → Prop
  /-- `rel b ins outs`: branch `b` may map `ins` to `outs`. -/
  rel : Nat → List Value → List Value → Prop

/-- A libfunc is deterministic when the inputs fix the branch and the outputs. Every M1 libfunc
is; a deterministic relation plus a refinement proof is what makes every hint observably
constrained (`Refine.hintsConstrained`). -/
def LibfuncSem.Deterministic (sem : LibfuncSem) : Prop :=
  ∀ ins b b' outs outs', sem.pre ins → sem.rel b ins outs → sem.rel b' ins outs' →
    b = b' ∧ outs = outs'

/-- The heap: a write-once map from addresses to values. Segments (arrays, boxes) are ranges of
addresses; which addresses a segment gets is the runner's choice, so the relations that allocate
leave it open. -/
abbrev Heap := Nat → Option Felt

/-- The `n` cells of the heap from pointer `p` on, if every one holds a value. -/
def Heap.read (H : Heap) (p : Felt) (n : Nat) : Option Value :=
  (List.range n).mapM fun i => H (p.val + i)

/-- A libfunc whose relation reads the heap. A relation that does not read it is `fun _ => sem`. -/
abbrev HeapSem := Heap → LibfuncSem

/-- A program runs in one heap. The runner places a return instruction
at the word immediately after the relocated program and the pointer to
its builtin prices in the following word. The end address is fixed by
the actual load base and bytecode length. -/
structure RunContext where
  /-- The write-once memory of the execution. -/
  heap : Heap
  /-- First address after the loaded bytecode. -/
  limit : Nat

/-- The statement relation in a particular execution. -/
abbrev ExecSem := RunContext → LibfuncSem

/-- Ordinary heap operations are independent of the load address. -/
def HeapSem.atRun (sem : HeapSem) : ExecSem := fun ctx => sem ctx.heap

end HairyCairoSpec.Sierra
