import HairyCairoChecker.Source.RangeTrace

/-!
# Cutting a run that a prover chose

`Tail` is the rest of an arbitrary returning run, with its memory, its bounds and its range checks. The lemmas
advance it by a step, by an instruction or by a push, and split it where a call returns. The files `*Law` use
them to show what every accepted run must have checked, so nothing here refers to a constructed image.
-/

namespace HairyCairoChecker.Source.RangeRun

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine V1

/-- A half-open interval of code with no returning instruction. -/
def noReturn (A : Annot) (lo hi : Nat) : Bool :=
  (List.range' lo (hi-lo)).all fun k => !(Automatic.atReturn A (1+k))

/-- Every suffix of the original run still has its prefix obligations. -/
structure Tail (A : Annot) (m : Memory) (base : Nat) (live : Registers → Prop)
    (s t : Registers) : Prop where
  /-- Original finite machine path. -/
  steps : ∃ n, RunS m live n s t
  /-- Allocation pointer bound through the end. -/
  ap : ∀ n u, RunS m live n s u → u.ap < 2^64
  /-- The precise range-check condition at every active PC. -/
  rc : ∀ n u i c, RunS m live n s u → u.pc = base + A.pcOf i → i < A.n →
    A.comp i = some c → RcHyp m u c

variable {A : Annot} {mem : Memory} {base : Nat} {live : Registers → Prop}
  {s t u : Registers} {i lo hi : Nat}

/-- The return PC cannot be hidden anywhere inside the protected interval. -/
theorem outside (none : noReturn A lo hi) (ret : A.RetPc base t.pc) :
    ¬ (base + lo ≤ t.pc ∧ t.pc < base + hi) := by
  intro inside
  obtain ⟨j,hj,here,pos⟩ := ret
  change t.pc = base + A.pcOf j at pos
  have h := List.all_eq_true.mp none (A.pcOf j) (List.mem_range'_1.mpr (by omega))
  have r : A.RetPc 1 (1+A.pcOf j) := ⟨j,hj,here,rfl⟩
  rw [(Automatic.atReturn_iff _ _).mpr r] at h
  contradiction

theorem Tail.after {n k : Nat} (run : Tail A mem base live s t)
    (front : RunS mem live n s u) (suffix : RunS mem live k u t) :
    Tail A mem base live u t :=
  ⟨⟨k,suffix⟩,fun _ _ p => run.ap _ _ (front.append p),
    fun _ _ j c p => run.rc _ _ j c (front.append p)⟩

/-- Extract a checked CPU step without predicting any witness cells. -/
theorem Tail.next (run : Tail A mem base live s t) (ne : s ≠ t) :
    ∃ u, Step mem s u ∧ Tail A mem base live u t := by
  obtain ⟨_,path⟩ := run.steps
  cases path with
  | done => exact (ne rfl).elim
  | step inside step more => exact ⟨_,step,run.after (.step inside step (.done _)) more⟩

/-- Split the actual trace at its first exit. The suffix inherits all
bounds, even if it takes a branch back into the original block. -/
theorem Tail.split (run : Tail A mem base live s t) {size : Nat}
    (exit : ¬ InRange s.pc size t.pc) :
    ∃ n u, RunIn mem (InRange s.pc size) n s u ∧ ¬ InRange s.pc size u.pc ∧
      Tail A mem base live u t := by
  obtain ⟨_,path⟩ := run.steps
  obtain ⟨n,u,_,front,rest,cut⟩ := RunS.split (fun w => InRange s.pc size w.pc) path
  refine ⟨n,u,front.toRunIn (fun _ h => h.1),?_,run.after (front.mono (fun _ h => h.2)) rest⟩
  rcases cut with gone | ⟨rfl,_⟩
  · exact gone
  · exact exit

/-- Discharge the local setting directly from the global hypotheses,
including exact code, AP limit, RC checks and totality of this memory. -/
theorem Tail.setting {c : Compiled} {sem : Sierra.LibfuncSem} {refs : List RefExpr}
    {xs : List Sierra.Value} (run : Tail A mem base live s t)
    (index : i < A.n) (pc : s.pc = base + A.pcOf i) (compiled : A.comp i = some c)
    (loaded : Loaded mem s.pc (wordsOf c.code)) (bound : s.pc < 2^64)
    (exits : ∀ br ∈ c.branches, ¬ InRange s.pc c.size (br.exit.pc s.pc c.size))
    (args : evalRefs mem s refs = some xs) (pre : sem.pre xs)
    (total : ∀ a, (mem a).isSome) :
    c.Setting sem refs mem s xs :=
  ⟨loaded,bound,run.ap 0 s (.done _),exits,args,pre,run.rc 0 s i c (.done _) pc index compiled,total⟩

/-- The next decoded instruction has exactly the checked operand behavior. -/
theorem Tail.instruction {ins : Instr} (run : Tail A mem base live s t)
    (ne : s ≠ t) (load : Loaded mem s.pc ins.words) (ok : ins.valid) :
    ∃ u, Tail A mem base live u t ∧ ins.Sem mem s u := by
  obtain ⟨u,step,rest⟩ := run.next ne
  exact ⟨u,rest,Instr.sem_of_step ok load step⟩

/-- A materialized expression at the top of the stack. -/
def push (r : ResOperand) : Instr := ⟨.assertEq ⟨.ap,0⟩ r,true⟩

/-- Extract an actual one-cell push and the equation satisfied by its result. -/
theorem Tail.pushed {v : ResOperand} (run : Tail A mem base live s t) (ne : s ≠ t)
    (load : Loaded mem s.pc (push v).words) (ok : (push v).valid) :
    ∃ u z, Tail A mem base live u t ∧ u.pc = s.pc + (push v).size ∧ u.ap = s.ap + 1 ∧
      u.fp = s.fp ∧ CellRef.read mem u ⟨.ap,-1⟩ = some z ∧ v.eval mem s = some z := by
  obtain ⟨u,rest,⟨z,read,eq⟩,pc,ap,fp⟩ := run.instruction ne load ok
  have shift : u.ap = s.ap + 1 := ap
  exact ⟨u,z,rest,pc,shift,fp,(read_moved shift fp (by decide)).trans read,eq⟩

end HairyCairoChecker.Source.RangeRun
