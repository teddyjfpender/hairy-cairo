import HairyCairoChecker.Source.ProgramProof

/-! # Reusable execution proof for straight-line functions

A verifier supplies an open trace in a bounded PC interval. This module
proves the interval is live for its original frame, covers every prefix,
and transfers the observed result to the strict evaluator. Functions with
builtins need their own range and environment proofs.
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
    Loaded (Automatic.memoryAt (b.image xs)) 1 b.words := by
  intro i hi
  simp [Automatic.memoryAt, Body.image, Nat.add_comm 1, List.getElem?_append_left, hi]

private theorem prefixState {m : Memory} {P Q : Registers → Prop} {n : Nat} {s t : Registers}
    (run : RunS m P n s t) (endAt : ¬ Q t) :
    ∀ k u, RunS m Q k s u → P u ∨ u = t := by
  induction run with
  | done =>
    intro _ _ other
    cases other with
    | done => exact .inr rfl
    | step live => exact (endAt live).elim
  | step live hs _ ih =>
    intro _ _ other
    cases other with
    | done => exact .inl live
    | step _ step rest =>
      cases Automatic.uniqueStep hs step
      exact ih endAt _ _ rest

theorem Trace.safe {A : Annot} (x : Trace b args vs stack steps stop) (ok : b.ready A) :
    Automatic.Path A (Automatic.memoryAt (b.image stack)) (b.start args).fp steps (b.start args) stop := by
  simp only [Body.ready, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bound,atRet⟩,before⟩,ranges⟩ := ok
  have ret : A.RetPc 1 stop.pc := x.endAt.1.symm ▸ (Automatic.atReturn_iff _ _).mp atRet
  refine ⟨RunS.mono ?_ x.path, ret, x.endAt.2.1, ?_⟩
  · intro u hu
    obtain ⟨lo,hi,_⟩ := hu
    have own := List.all_eq_true.mp before u.pc (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at own
    have no := own.resolve_left (Nat.not_lt_of_le lo)
    refine ⟨.inl ⟨by omega, by omega⟩, fun h => ?_⟩
    simp [(Automatic.atReturn_iff _ _).mpr h.1] at no
  intro i u run
  have done : ¬ A.Live (Automatic.memoryAt (b.image stack)) false 1 (b.start args).fp stop :=
    fun h => h.2 ⟨ret,x.endAt.2.1⟩
  constructor
  · rcases prefixState x.path done i u run with hu | rfl
    · exact Nat.lt_of_le_of_lt hu.2.2 x.endAt.2.2
    · exact x.endAt.2.2
  intro j c _ hj hc ref k base
  have h := List.all_eq_true.mp ranges j (List.mem_range.mpr hj)
  simp only [hc, Option.all_some, decide_eq_true_eq] at h
  rw [h.1] at base
  contradiction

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
  have path := x.safe ready
  have run : Automatic.Run p c t md r f args (Automatic.memoryAt (b.image stack))
      1 (Automatic.start c b.offset args) stop := by
    rw [start]
    exact ⟨⟨b.offset,entry,rfl⟩, code.symm ▸ b.loaded stack, by rw [len]; exact fits,
      fun _ => rfl, rfl, x.params, path.ret, path.frame, false, steps, path.steps,
      fun i u h => (path.safe i u h).1, fun i u j k h => (path.safe i u h).2 j k⟩
  exact ⟨ok,(Automatic.evaluate_iff_stack ok input run output).mpr x.result,
    entry,run,by rw [start]; exact path.steps,x.result,x.ret,x.frame,x.pc,x.last⟩

end HairyCairoChecker.Source.Leaf
