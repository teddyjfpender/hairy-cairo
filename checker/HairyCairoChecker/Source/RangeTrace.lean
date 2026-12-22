import HairyCairoChecker.Source.ProgramProof

/-! # Symbolic execution with checked range accesses

A frame puts the original arguments, saved return links, temporaries
and range segment in one finite image. The checker matches every
range-dependent operation against its site, starting registers and
access width. The trace proves those premises on every live prefix,
including at the returning frame.
-/

namespace HairyCairoChecker.Source.RangeTrace

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm V1

/-- A range-check use with an address in the one frame image. -/
structure Access where
  /-- State at the entry of the actual invocation. -/
  state : Registers
  /-- Physical reference, including AP or FP and signed offset. -/
  cell : CellRef
  /-- Deferred pointer displacement. -/
  offset : Nat
  /-- Exact number of cells consumed. -/
  uses : Nat
  /-- Base of the checked interval, before displacement. -/
  base : Nat

/-- An instruction interval containing one top-level return. -/
structure Body where
  /-- All program words, including the caller or other functions. -/
  words : List Int
  /-- First offset relative to the start of the code image. -/
  entry : Nat
  /-- Absolute address of the final RET with code loaded at one. -/
  last : Nat
  /-- Every possible range-dependent entry in the interval. -/
  accesses : List Access
  /-- Earlier returns on other arms. No executed state can occupy these PCs. -/
  skipped : List Nat

/-- Use the exact operand and displacement from the kernel, with no
exemption for a site sharing a PC with an empty instruction sequence. -/
def Body.covers (b : Body) (pc : Nat) (c : Compiled) : Bool :=
  match c.rcBase with
  | none => c.rcUses == 0
  | some (cell,off) =>
    b.accesses.any fun a => decide (a.state.pc = pc ∧ a.cell = cell ∧
      a.offset = off ∧ a.uses = c.rcUses.upper)

/-- Every covered entry lies at the predicted register state when reached. -/
def Body.position (b : Body) (s : Registers) : Bool :=
  !b.skipped.contains s.pc && b.accesses.all fun a => decide (a.state.pc = s.pc → a.state = s)

/-- All instruction boundaries inside the body and below the range area. -/
def Body.live (b : Body) (endAp : Nat) (s : Registers) : Prop :=
  1 + b.entry ≤ s.pc ∧ s.pc < b.last ∧ s.ap ≤ endAp ∧ b.position s

instance (b : Body) (endAp : Nat) (s : Registers) : Decidable (b.live endAp s) := by
  unfold Body.live
  infer_instance

/-- A nonempty image with no earlier return. The range check is made
for every annotated statement in the closed interval through RET. -/
def Body.ready (b : Body) (A : Annot) : Bool :=
  b.last ≤ A.pcOf A.n && Automatic.atReturn A b.last &&
    (List.range b.last).all (fun pc => pc < 1 + b.entry || b.skipped.contains pc || !(Automatic.atReturn A pc)) &&
    (List.range A.n).all fun i =>
      let pc := 1 + A.pcOf i
      if 1 + b.entry ≤ pc ∧ pc ≤ b.last then (A.comp i).all (b.covers pc) else true

/-- The range-check memory is inside the image. The image starts at
address zero, so addresses beginning at the final AP are disjoint
from every stack cell written during this run. -/
def Access.Valid (a : Access) (image : Array Felt) (endAp : Nat) : Prop :=
  endAp ≤ a.base ∧ a.base + (a.offset + a.uses) ≤ image.size ∧
    a.base + (a.offset + a.uses) < 2^64 ∧
    a.cell.read (Automatic.memoryAt image) a.state = some (Felt.ofNat' a.base) ∧
    RcValid (Automatic.memoryAt image) (Felt.ofNat' a.base) (a.offset + a.uses)

/-- One real access to a bounded range cell, also useful for proving
the read at consecutive branch joins. -/
theorem Access.one {a : Access} {img : Array Felt} {ap : Nat} {z : Felt}
    (length : a.offset + a.uses = 1)
    (room : ap ≤ a.base ∧ a.base + 1 ≤ img.size ∧ a.base + 1 < 2^64)
    (ptr : a.cell.read (Automatic.memoryAt img) a.state = some (Felt.ofNat' a.base))
    (word : Automatic.memoryAt img a.base = some z) (small : z.val < 2^128) :
    a.Valid img ap := by
  unfold Valid
  rw [length]
  refine ⟨room.1,room.2.1,room.2.2,ptr,?_⟩
  intro j hj v value
  have index : (Felt.ofNat' a.base).val = a.base :=
    MathUnsigned.read_nat (show a.base < 2^64 by omega) (by decide)
  rw [index,show j = 0 by omega,Nat.add_zero,word,Option.some.injEq] at value
  exact value ▸ small

/-- Canonical starting frame and top-level FP. -/
def Body.start (b : Body) (args : List Sierra.Value) : Registers :=
  let fp := b.words.length + 3 + args.flatten.length
  ⟨1 + b.entry,fp,fp⟩

/-- A single symbolic witness, with the actual final RET and all
necessary obligations for the automated checker. -/
structure Trace (b : Body) (args vs : List Sierra.Value) (image : Array Felt) (steps : Nat)
    (stop : Registers) : Prop where
  /-- The original program words at base 1. -/
  code : Loaded (Automatic.memoryAt image) 1 b.words
  /-- The return lies in the selected code interval. -/
  fromEntry : 1 + b.entry ≤ b.last
  /-- Steps may take different branches on different inputs. -/
  path : RunS (Automatic.memoryAt image) (b.live stop.ap) steps (b.start args) stop
  /-- Bounded original frame, including every final result. -/
  endAt : stop.pc = b.last ∧ stop.fp = (b.start args).fp ∧ stop.ap < 2^64 ∧
    stop.ap ≤ image.size ∧ b.position stop
  /-- The entire access schedule is realized. -/
  bounds : ∀ a ∈ b.accesses, a.Valid image stop.ap
  /-- The input stack has the source arguments in the original order. -/
  params : (paramCells args.flatten.length).eval (Automatic.memoryAt image) (b.start args)
    = some args.flatten
  /-- All observed groups in ABI order. -/
  result : (stackRef vs.flatten.length).eval (Automatic.memoryAt image) stop = some vs.flatten
  /-- Code at the return site. -/
  ret : Loaded (Automatic.memoryAt image) stop.pc retInstr.words
  /-- Top-level saved frame link. -/
  frame : Automatic.memoryAt image (stop.fp-2) = some (Felt.ofNat' stop.ap)
  /-- Top-level saved return PC. -/
  pc : Automatic.memoryAt image (stop.fp-1) = some (Felt.ofNat' stop.ap)
  /-- The return instruction is executed. -/
  last : Step (Automatic.memoryAt image) stop (Automatic.exit stop)

variable {b : Body} {args vs : List Sierra.Value} {image : Array Felt} {steps : Nat} {stop : Registers}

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

/-- On the actual execution of this image, the range assumption for
any matching statement holds at every visited machine state. -/
private theorem rangeAt {u : Registers} {c : Compiled} (x : Trace b args vs image steps stop)
    (selected : b.covers u.pc c) (position : b.position u) :
    RcHyp (Automatic.memoryAt image) u c := by
  intro cell k base p hp
  simp only [Body.covers,base,List.any_eq_true,decide_eq_true_eq] at selected
  obtain ⟨a,ha,pc,rfl,rfl,uses⟩ := selected
  have position := (Bool.and_eq_true_iff.mp position).2
  have atEntry := (of_decide_eq_true (List.all_eq_true.mp position a ha)) pc
  rw [← atEntry] at hp
  obtain ⟨_,_,_,ptr,valid⟩ := x.bounds a ha
  rw [ptr,Option.some.injEq] at hp
  rw [← hp]
  intro j hj
  have fits := c.rcUses.eval_le_upper (Automatic.memoryAt image) u
  exact valid j (by omega)

theorem Trace.safe {A : Annot} (x : Trace b args vs image steps stop) (ok : b.ready A) :
    Automatic.Path A (Automatic.memoryAt image) (b.start args).fp steps (b.start args) stop := by
  simp only [Body.ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bound,atRet⟩,before⟩,ranges⟩ := ok
  have ret : A.RetPc 1 stop.pc := x.endAt.1.symm ▸ (Automatic.atReturn_iff _ _).mp atRet
  refine ⟨RunS.mono ?_ x.path,ret,x.endAt.2.1,?_⟩
  · intro u hu
    obtain ⟨lo,hi,_,atPC⟩ := hu
    have skip := (Bool.and_eq_true_iff.mp atPC).1
    have own := List.all_eq_true.mp before u.pc (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at own
    have no := own.resolve_left (fun h => by
      rcases h with early | excluded
      · exact Nat.not_lt_of_le lo early
      · rw [excluded] at skip; contradiction)
    refine ⟨.inl ⟨by omega,by omega⟩,fun h => ?_⟩
    simp [(Automatic.atReturn_iff _ _).mpr h.1] at no
  intro i u run
  have done : ¬ A.Live (Automatic.memoryAt image) false 1 (b.start args).fp stop :=
    fun h => h.2 ⟨ret,x.endAt.2.1⟩
  have state : u.ap < 2^64 ∧ u.pc ≤ b.last ∧ b.position u := by
    rcases prefixState x.path done i u run with hu | rfl
    · exact ⟨Nat.lt_of_le_of_lt hu.2.2.1 x.endAt.2.2.1,Nat.le_of_lt hu.2.1,hu.2.2.2⟩
    · exact ⟨x.endAt.2.2.1,Nat.le_of_eq x.endAt.1,x.endAt.2.2.2.2⟩
  refine ⟨state.1,fun j c pc hj hc => ?_⟩
  have h := List.all_eq_true.mp ranges j (List.mem_range.mpr hj)
  have extra : 1 + b.entry ≤ u.pc := by
    rcases prefixState x.path done i u run with hu | rfl
    · exact hu.1
    · rw [x.endAt.1]
      exact x.fromEntry
  simp only [← pc,ite_eq_left (And.intro extra state.2.1),hc,Option.all_some] at h
  exact rangeAt x h state.2.2

/-- Lift a symbolic body to the original typed program and its actual
execution. The checker fixes grouping and Sierra semantics. -/
theorem Trace.execution {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta} {r : Report} {f : SFunc}
    (x : Trace b args vs image steps stop)
    (ok : Automatic.check p c t md = .ok r)
    (entry : (f,some b.entry) ∈ p.funcs.zip t.entries)
    (code : c.bytecode.toList = b.words) (fits : 1 + b.words.length < 2^64)
    (ready : b.ready (annotOf p c t md r.envs))
    (input : Automatic.Admissible p f args)
    (output : (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some (vs.map List.length)) :
    Automatic.Execution p c t md f args image steps vs r b.entry stop := by
  have len : c.bytecode.size = b.words.length := by rw [← Array.length_toList,code]
  have entryAt : Automatic.start c b.entry args = b.start args := by
    simp only [Automatic.start,Body.start,len]
  have path := x.safe ready
  have run : Automatic.Run p c t md r f args (Automatic.memoryAt image)
      1 (Automatic.start c b.entry args) stop := by
    rw [entryAt]
    exact ⟨⟨b.entry,entry,rfl⟩,code.symm ▸ x.code,by rw [len];exact fits,
      fun _ => rfl,rfl,x.params,path.ret,path.frame,false,steps,path.steps,
      fun i u h => (path.safe i u h).1,fun i u j k h => (path.safe i u h).2 j k⟩
  exact ⟨ok,(Automatic.evaluate_iff_stack ok input run output).mpr x.result,
    entry,run,by rw [entryAt];exact path.steps,x.result,x.ret,x.frame,x.pc,x.last⟩

end HairyCairoChecker.Source.RangeTrace
