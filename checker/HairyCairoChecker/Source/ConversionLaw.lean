import HairyCairoChecker.Source.ConversionFrames
import HairyCairoChecker.Source.RangeRun

/-! # Exact builtin cells for every returning conversions execution

No honest witness is assumed here. Cut the actual machine trace at
each choice and apply the checked downcast theorem to that prefix.
Both join arms materialize the advanced pointer in the same stack
slot. The caller is handled by following its own CALL into this body.
-/

namespace HairyCairoChecker.Source.ConversionLaw

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.Source.Conversions HairyCairoSpec.Math.Narrowing V1
open ConversionFrames (words field field_val)
open RangeRun MathDowncast

/-- Physical addresses are taken from the actual cursor at each read. -/
def readCells (mem : Memory) (p : Felt) : Option (List Nat) := do
  return [(← mem p.val).val,(← mem (p+1).val).val,(← mem (p+1+1).val).val]

/-- Under explicit pointer headroom these are ordinary consecutive addresses.
No assumption that an arbitrary input pointer is below a host limit. -/
theorem contiguous (mem : Memory) (rc : Felt) (room : rc.val+3 < PRIME) :
    readCells mem rc = (do
      return [(← mem rc.val).val,(← mem (rc.val+1)).val,(← mem (rc.val+2)).val]) := by
  have one : (1 : Felt).val = 1 := rfl
  have step : (rc+1).val = rc.val+1 := Felt.val_add_of_lt (by rw [one];omega)
  have next : (rc+1+1).val = rc.val+2 := by
    rw [Felt.val_add_of_lt (by rw [step,one];omega),step,one]
  unfold readCells
  rw [next,step]

/-- Require this exact checked implementation at the declared index. -/
def Site (A : Annot) (i pc : Nat) (l : Layout) (dst : Nat) : Prop :=
  i < A.n ∧ A.pcOf i = pc ∧ A.comp i = some (compiled l dst)

instance (A : Annot) (i pc : Nat) (l : Layout) (dst : Nat) : Decidable (Site A i pc l dst) := by
  unfold Site
  infer_instance

/-- Both real entry prefixes and the three exact narrowing sites. -/
def Ready (A : Annot) : Prop :=
  noReturn A 0 77 ∧ noReturn A 78 83 ∧ Site A 1 0 .initial (2^8) ∧
    Site A 13 23 .joined (2^32) ∧ Site A 25 46 .joined (2^64)

instance (A : Annot) : Decidable (Ready A) := by
  unfold Ready
  infer_instance

private structure Program (A : Annot) (mem : Memory) (base : Nat) (t : Registers) : Prop where
  loaded : Loaded mem base words
  fits : base + 109 < 2^64
  total : ∀ a, (mem a).isSome
  ready : Ready A
  ret : A.RetPc base t.pc

variable {A : Annot} {mem : Memory} {base : Nat} {live : Registers → Prop}
  {s t u : Registers} {rc x : Felt} {i off dst : Nat} {l : Layout}

private theorem Program.more (p : Program A mem base t)
    (here : base ≤ s.pc ∧ s.pc < base+77) : s ≠ t := by
  rintro rfl
  exact outside p.ready.1 p.ret here

private def arm (l : Layout) (success : Bool) : List Instr :=
  [push (.binOp .add (l.rc.shift 2) (.imm 1)),push (.imm (if success then 0 else 1)),
   push (if success then .deref ⟨.fp,-3⟩ else .imm 0)] ++
    if success then [⟨.jump (.imm 8) true,false⟩] else []

private def target (success : Bool) := if success then 10 else 17

private theorem join (success : Bool) (p : Program A mem base t)
    (path : Tail A mem base live s t)
    (here : s.pc = base+off+target success) (room : off+23 ≤ 77)
    (load : Loaded mem s.pc (wordsOf (arm l success)))
    (pointer : (l.rc.shift 2).read mem s = some rc) :
    ∃ w, Tail A mem base live w t ∧ w.pc = base + (off+23) ∧ w.fp = s.fp ∧
      w.ap = s.ap + 3 ∧ CellRef.read mem w ⟨.ap,-3⟩ = some (rc+1) := by
  have which : target success = 10 ∨ target success = 17 := by cases success <;> decide
  unfold arm at load
  simp only [List.cons_append,List.nil_append] at load
  obtain ⟨first,remaining⟩ := loaded_cons.mp load
  obtain ⟨u,z,afterPtr,pc,ap,fp,ptr,value⟩ := path.pushed (p.more (by omega)) first
    (by cases l <;> decide)
  have advance : z = rc+1 := by
    simp only [ResOperand.eval,pointer,DerefOrImm.eval,Option.bind_some,Option.map_some,
      Option.some.injEq] at value
    exact value.symm
  subst z
  rw [← pc] at remaining
  have upc : u.pc = s.pc+2 := pc
  obtain ⟨second,rest⟩ := loaded_cons.mp remaining
  obtain ⟨v,_,afterTag,pc₂,ap₂,fp₂,_⟩ := afterPtr.pushed (p.more (by omega)) second
    (by cases success <;> decide)
  rw [← pc₂] at rest
  have vpc : v.pc = u.pc+2 := pc₂
  obtain ⟨third,suffix⟩ := loaded_cons.mp rest
  obtain ⟨w,_,afterPayload,pc₃,ap₃,fp₃,_⟩ := afterTag.pushed (p.more (by omega)) third
    (by cases success <;> decide)
  have cursor : CellRef.read mem w ⟨.ap,-3⟩ = some (rc+1) :=
    (CellRef.read_shift (show w.ap = u.ap+2 by omega) (fp₃.trans fp₂) ⟨.ap,-1⟩).trans ptr
  rw [← pc₃] at suffix
  have wfp := fp₃.trans (fp₂.trans fp)
  have wap : w.ap = s.ap+3 := by omega
  cases success with
  | false =>
    change s.pc = base+off+17 at here
    change w.pc = v.pc+2 at pc₃
    exact ⟨w,afterPayload,by omega,wfp,wap,cursor⟩
  | true =>
    change s.pc = base+off+10 at here
    change w.pc = v.pc+1 at pc₃
    let jump : Instr := ⟨.jump (.imm 8) true,false⟩
    have call : Loaded mem w.pc jump.words := suffix
    obtain ⟨q,tail,j,h,pos,a,f⟩ := afterPayload.instruction (p.more (by omega)) call (by decide)
    have eight : j = Felt.ofInt 8 := (Option.some.inj h).symm
    subst j
    have next : q.pc = base + (off+23) := by
      rw [pos]
      have bound := p.fits
      apply exit_jump_pc (by omega) (by omega)
      omega
    have same : q.ap = w.ap := a
    exact ⟨q,tail,next,f.trans wfp,same.trans wap,
      (CellRef.read_shift (d := 0) same f ⟨.ap,-3⟩).trans cursor⟩

private def Slices (off : Nat) (l : Layout) (dst : Nat) : Prop :=
  Slice words off (wordsOf (compiled l dst).code) ∧
    ∀ good, Slice words (off+target good) (wordsOf (arm l good))

set_option maxHeartbeats 700000 in
private theorem stage (p : Program A mem base t) (path : Tail A mem base live s t)
    (site : Site A i off l dst) (legal : Legal (2^128) dst)
    (room : off+23 ≤ 77) (slices : Slices off l dst)
    (here : s.pc = base+off) (pointer : l.rc.read mem s = some rc)
    (operand : CellRef.read mem s ⟨.fp,-3⟩ = some x) (hx : x.val < 2^128) :
    columns dst mem rc x ∧
    ∃ w, Tail A mem base live w t ∧ w.pc = base+(off+23) ∧
      CellRef.read mem w ⟨.ap,-3⟩ = some (rc+1) ∧ CellRef.read mem w ⟨.fp,-3⟩ = some x := by
  have fits := p.fits
  have size : (compiled l dst).size = 10 := rfl
  have jump : (s.pc+5+(Felt.ofInt 12).val)%PRIME = s.pc+17 := by
    apply exit_jump_pc (by omega) (by omega)
    omega
  have exits : ∀ br ∈ (compiled l dst).branches,
      ¬ InRange s.pc (compiled l dst).size (br.exit.pc s.pc (compiled l dst).size) := by
    intro br member
    simp only [compiled,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · change ¬ InRange s.pc 10 (s.pc+10)
      unfold InRange
      omega
    · change ¬ InRange s.pc 10 ((s.pc+5+(Felt.ofInt 12).val)%PRIME)
      rw [jump]
      unfold InRange
      omega
  have args : evalRefs mem s (refs l) = some [[rc],[x]] := by
    simp [refs,evalRefs,RefExpr.eval,CellExpr.eval,pointer,operand]
  have pre : (Sierra.downcast (2^128) dst).pre [[rc],[x]] := ⟨rc,x,rfl,hx⟩
  have loaded : Loaded mem s.pc (wordsOf (compiled l dst).code) := here.symm ▸ Loaded.slice p.loaded slices.1
  have setup := path.setting site.1 (by rw [site.2.1,here]) site.2.2 loaded (by omega)
    exits args pre p.total
  have gone : ¬ InRange s.pc (compiled l dst).size t.pc := by
    have never := outside p.ready.1 p.ret
    unfold InRange
    omega
  obtain ⟨n,u,ran,exit,tail⟩ := path.split gone
  obtain ⟨out,cells⟩ := MathDowncast.allExits l legal rc hx mem s u n setup ran exit
  obtain ⟨br,index,pc,ap,fp,_⟩ := out
  have endCast : ∃ good, u.pc = base+off+target good ∧ u.ap = s.ap+2 := by
    rw [MathNarrowing.answer_eq] at index
    simp only [HairyCairoSpec.Math.Narrowing.branch] at index
    split at index
    · cases index
      change u.pc = s.pc+10 at pc
      exact ⟨true,by rw [pc,here];rfl,ap⟩
    · cases index
      change u.pc = (s.pc+5+(Felt.ofInt 12).val)%PRIME at pc
      exact ⟨false,by rw [pc,jump,here];rfl,ap⟩
  obtain ⟨good,pos,shift⟩ := endCast
  have joinLoad : Loaded mem u.pc (wordsOf (arm l good)) := by
    rw [pos,Nat.add_assoc]
    exact Loaded.slice p.loaded (slices.2 good)
  obtain ⟨w,rest,wpc,wfp,wap,cursor⟩ := join good p tail pos room joinLoad
    ((CellRef.read_shift shift fp l.rc).trans pointer)
  exact ⟨cells,w,rest,wpc,cursor,(CellRef.read_shift (d := 5) (by omega)
    (wfp.trans fp) ⟨.fp,-3⟩).trans operand⟩

set_option maxRecDepth 8192 in
private theorem slice8 : Slices 0 .initial (2^8) := by
  refine ⟨?_,fun good => ?_⟩
  · unfold Slice; decide +kernel
  · cases good <;> unfold Slice <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem slice32 : Slices 23 .joined (2^32) := by
  refine ⟨?_,fun good => ?_⟩
  · unfold Slice; decide +kernel
  · cases good <;> unfold Slice <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem slice64 : Slices 46 .joined (2^64) := by
  refine ⟨?_,fun good => ?_⟩
  · unfold Slice; decide +kernel
  · cases good <;> unfold Slice <;> decide +kernel

private theorem child (p : Program A mem base t) (path : Tail A mem base live s t)
    (start : s.pc = base+0) (v : Word) (params : (paramCells 2).eval mem s = some [rc,field v]) :
    readCells mem rc = some (Input.helper v).checks := by
  change RefExpr.eval mem s [.deref ⟨.fp,-4⟩,.deref ⟨.fp,-3⟩] = some [rc,field v] at params
  simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,Option.bind_eq_some_iff] at params
  have small : (field v).val < 2^128 := by rw [field_val]; exact v.isLt
  obtain ⟨⟨a,ha,eq₁,_⟩,u,tail,pos,ptr,arg⟩ :=
    stage p path p.ready.2.2.1 (by decide) (by decide) slice8 start params.1 params.2 small
  obtain ⟨⟨b,hb,eq₂,_⟩,w,rest,next,cursor,operand⟩ :=
    stage p tail p.ready.2.2.2.1 (by decide) (by decide) slice32 pos ptr arg small
  obtain ⟨⟨c,hc,eq₃,_⟩,_⟩ :=
    stage p rest p.ready.2.2.2.2 (by decide) (by decide) slice64 next cursor operand small
  simp [readCells,ha,hb,hc,eq₁,eq₂,eq₃,field_val,Input.checks,Input.operand]

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report} {f : SFunc}

set_option maxRecDepth 8192 in
private theorem extract {args : List Sierra.Value}
    (code : c.bytecode.toList = words) (ready : Ready (annotOf p c cert md r.envs))
    (run : Automatic.Run p c cert md r f args mem base s t) :
    let a := annotOf p c cert md r.envs
    Program a mem base t ∧ ∃ live, Tail a mem base live s t := by
  have size := run.bound
  rw [← Array.length_toList, code] at size
  obtain ⟨enabled,_,trace,ap,checks⟩ := run.trace
  exact ⟨⟨code ▸ run.loaded,size,run.total,ready,run.ret⟩,
    (annotOf p c cert md r.envs).Live mem enabled base s.fp,⟨_,trace⟩,ap,checks⟩

/-- Each returning helper execution uses exactly the three specified builtin
cells, at the incoming pointer, for every legal unsigned integer. -/
theorem helper (v : Word) (code : c.bytecode.toList = words)
    (ready : Ready (annotOf p c cert md r.envs))
    (run : Automatic.Run p c cert md r f [[rc],[field v]] mem base s t)
    (start : s.pc = base+0) : readCells mem rc = some (Input.helper v).checks := by
  obtain ⟨pg,_,path⟩ := extract code ready run
  exact child pg path start v run.params

private theorem Program.beforeCall (pg : Program A mem base t)
    (here : base+78 ≤ s.pc ∧ s.pc < base+83) : s ≠ t := by
  rintro rfl
  exact outside pg.ready.2.1 pg.ret here

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
/-- The same statement for the real caller path through CALL and the
checked helper. Neither the stack arguments nor a nested trace are assumed. -/
theorem caller (code : c.bytecode.toList = words)
    (ready : Ready (annotOf p c cert md r.envs))
    (run : Automatic.Run p c cert md r f [[rc]] mem base s t)
    (start : s.pc = base+78) : readCells mem rc = some Input.caller.checks := by
  obtain ⟨pg,_,path⟩ := extract code ready run
  have input := run.params
  change RefExpr.eval mem s [.deref ⟨.fp,-3⟩] = some [rc] at input
  simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,Option.bind_eq_some_iff] at input
  have first : Loaded mem s.pc (push (.deref ⟨.fp,-3⟩)).words := by
    rw [start]
    exact Loaded.slice pg.loaded (by unfold Slice; decide +kernel)
  obtain ⟨u,y,tail,pc,_,_,ptr,read⟩ := path.pushed (pg.beforeCall (by omega)) first (by decide)
  have same : y = rc := (Option.some.inj (read.symm.trans input))
  subst y
  have here : u.pc = base+79 := by rw [pc,start];rfl
  have second : Loaded mem u.pc (push (.imm sample.val)).words := by
    rw [here]
    exact Loaded.slice pg.loaded (by unfold Slice; decide +kernel)
  obtain ⟨v,z,rest,pos,ap,fp,value,eq⟩ := tail.pushed (pg.beforeCall (by omega)) second (by decide)
  have literal : z = field sample := by
    change some (Felt.ofInt sample.val) = some z at eq
    rw [Felt.ofInt_natCast] at eq
    exact (Option.some.inj eq).symm
  subst z
  have args : (stackRef 2).eval mem v = some [rc,field sample] := by
    have pointer : CellRef.read mem v ⟨.ap,-2⟩ = some rc :=
      (CellRef.read_shift ap fp ⟨.ap,-1⟩).trans ptr
    change RefExpr.eval mem v [.deref ⟨.ap,-2⟩,.deref ⟨.ap,-1⟩] = _
    simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,pointer,value]
  have atCall : v.pc = base+81 := by rw [pos,here];rfl
  obtain ⟨w,step,after⟩ := rest.next (pg.beforeCall (by omega))
  have load : Loaded mem v.pc (callInstr (-81)).words := by
    rw [atCall]
    exact Loaded.slice pg.loaded (by unfold Slice; decide +kernel)
  obtain ⟨_,_,jump,_,frame⟩ := call_step (by decide) load step
  have begin : w.pc = base+0 := by
    have bound := pg.fits
    rw [jump,atCall]
    apply exit_jump_pc (by omega) (by omega)
    omega
  exact child pg after begin sample ((paramCells_eval frame 2).trans args)

end HairyCairoChecker.Source.ConversionLaw
