import HairyCairoChecker.Source.Frame
import HairyCairoChecker.Source.ProgramProof

/-!
# Runs of straight-line functions

A function without builtins runs in one interval of the code. For a given trace in that interval, this file
proves that the frame stays live, that every prefix of the trace is covered, and that the strict evaluator gives
the same result. `RangeTrace` does the same for a function with range checks.
-/

namespace HairyCairoChecker.Source.Leaf

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm HairyCairoChecker.V1

/-- Word offsets exclude the load base. The final PC includes the base. -/
structure Body where
  /-- The complete code image of the enclosing program. -/
  words : List Int
  /-- Entry offset of the selected function. -/
  offset : Nat
  /-- Absolute location of its last RET at load base 1. -/
  last : Nat

/-- Install exact bytecode followed by parameters, frame links and temporaries. -/
def Body.image (b : Body) (stack : List Felt) : Array Felt :=
  (0 :: (b.words.map Felt.ofInt ++ stack)).toArray

/-- Addresses must stay in the body and in the constructed frame. -/
def Body.live (b : Body) (ap : Nat) (s : Registers) : Prop :=
  1 + b.offset ≤ s.pc ∧ s.pc < b.last ∧ s.ap ≤ ap

/-- Check every candidate intermediate PC against every return declaration.
A primitive without an RC base must also consume no range cells. -/
def Body.ready (b : Body) (A : Annot) : Bool :=
  b.last ≤ A.pcOf A.n && Automatic.atReturn A b.last &&
  ((List.range b.last).all fun pc => pc < 1 + b.offset || !(Automatic.atReturn A pc)) &&
    (List.range A.n).all fun i =>
      (A.comp i).all fun c => decide (c.rcBase = none ∧ c.rcUses = 0)

/-- The initial parameter stack follows the actual program words. -/
def Body.start (b : Body) (args : List Sierra.Value) : Registers :=
  let fp := b.words.length + 3 + args.flatten.length
  ⟨1 + b.offset,fp,fp⟩

/-- Bind a single open body to an actual program and a complete return stack.
The saved links and last RET are part of the witness. -/
structure Trace (b : Body) (args vs : List Sierra.Value) (stack : List Felt) (steps : Nat)
    (stop : Registers) : Prop where
  /-- Run before the final RET. -/
  path : RunS (Automatic.memoryAt (b.image stack)) (b.live stop.ap) steps (b.start args) stop
  /-- The correct top-level return in the original frame. -/
  endAt : stop.pc = b.last ∧ stop.fp = (b.start args).fp ∧ stop.ap < 2^64
  /-- Every argument is physically present. -/
  params : (paramCells args.flatten.length).eval (Automatic.memoryAt (b.image stack)) (b.start args)
    = some args.flatten
  /-- The result is read at the returning AP. -/
  result : (stackRef vs.flatten.length).eval (Automatic.memoryAt (b.image stack)) stop = some vs.flatten
  /-- Exact return instruction. -/
  ret : Loaded (Automatic.memoryAt (b.image stack)) stop.pc retInstr.words
  /-- External FP sentinel. -/
  frame : Automatic.memoryAt (b.image stack) (stop.fp-2) = some (Felt.ofNat' stop.ap)
  /-- External PC sentinel. -/
  pc : Automatic.memoryAt (b.image stack) (stop.fp-1) = some (Felt.ofNat' stop.ap)
  /-- Actual step restoring the caller. -/
  last : Step (Automatic.memoryAt (b.image stack)) stop (Automatic.exit stop)

variable {b : Body} {args vs : List Sierra.Value} {stack : List Felt} {steps : Nat} {stop : Registers}

theorem Body.loaded (b : Body) (xs : List Felt) :
    Loaded (Automatic.memoryAt (b.image xs)) 1 b.words :=
  loaded_image b.words xs

theorem Trace.safe {A : Annot} (x : Trace b args vs stack steps stop) (ok : b.ready A) :
    Automatic.Path A (Automatic.memoryAt (b.image stack)) (b.start args).fp steps (b.start args) stop := by
  simp only [Body.ready, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bound,atRet⟩,before⟩,ranges⟩ := ok
  have ret : A.RetPc 1 stop.pc := x.endAt.1.symm ▸ (Automatic.atReturn_iff _ _).mp atRet
  refine path_of x.path (fun u ⟨lo, hi, top⟩ => ⟨by omega, by omega, top, fun h => ?_⟩)
    ret x.endAt.2.1 x.endAt.2.2 fun _ _ _ _ _ => all_unranged ranges
  have own := List.all_eq_true.mp before u.pc (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at own
  have no := own.resolve_left (Nat.not_lt_of_le lo)
  simp [(Automatic.atReturn_iff _ _).mpr h.1] at no

/-- From one symbolic VM construction obtain actual evaluation and total
execution at any legal input. The typed checker fixes the output groups
before the backend relates the evaluator to the physical stack. -/
theorem Trace.execution {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta} {r : Report} {f : SFunc}
    (x : Trace b args vs stack steps stop)
    (ok : Automatic.check p c t md = .ok r)
    (entry : (f,some b.offset) ∈ p.funcs.zip t.entries)
    (code : c.bytecode.toList = b.words) (fits : 1 + b.words.length < 2^64)
    (ready : b.ready (annotOf p c t md r.envs))
    (input : Automatic.Admissible p f args)
    (output : (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some (vs.map List.length)) :
    Automatic.Execution p c t md f args (b.image stack) steps vs r b.offset stop := by
  have len : c.bytecode.size = b.words.length := by rw [← Array.length_toList, code]
  have start : Automatic.start c b.offset args = b.start args := by
    simp only [Automatic.start, Body.start, len]
  have frame : Frame (annotOf p c t md r.envs) (Automatic.memoryAt (b.image stack)) c.bytecode.toList
      steps (Automatic.start c b.offset args) stop args.flatten vs.flatten := by
    rw [start, code]
    exact ⟨x.safe ready, b.loaded stack, x.params, x.result, x.ret, x.frame, x.pc, x.last⟩
  have bound : 1 + c.bytecode.size < 2^64 := by rwa [len]
  exact frame.execution entry bound ok (frame.evaluated entry bound ok input output)

end HairyCairoChecker.Source.Leaf
