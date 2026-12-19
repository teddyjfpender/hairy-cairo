import HairyCairoChecker.Source.AddressFrames

/-! # Every returning execution of a checked address conversion

Cut the actual run at the first exit of the 22-word check. The local
math theorem constrains all three range columns and the untrusted flag.
Each continuation must restore the correct cursor and source result at
its own RET. This argument works inside a call or at the outer entry.
-/

namespace HairyCairoChecker.Source.AddressLaw

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.Source.Addresses HairyCairoSpec.Math.Address V1 AddressFrames
open RangeRun

/-- The split may admit distinct witnesses. Every admissible witness
reconstructs the source and forces the zero-test of the selector. -/
def Observed (mem : Memory) (ap : Nat) (rc : Felt) (x : Raw) : Prop :=
  MathAddress.columns mem rc (field x) ∧
    ∃ f, mem (ap+4) = some f ∧ (f = 0 ↔ limit ≤ x.val)

/-- No return can interrupt either arm before its designated RET. -/
def Protected (a : Annot) (k : Kind) : Prop :=
  noReturn a (entry k) (entry k+27) ∧ noReturn a (entry k+28) (entry k+32) ∧
  site k < a.n ∧ a.pcOf (site k) = entry k ∧ a.comp (site k) = some MathAddress.compiled ∧
  Automatic.atReturn a (1+entry k+27) ∧ Automatic.atReturn a (1+entry k+32)

instance (a : Annot) (k : Kind) : Decidable (Protected a k) := by
  unfold Protected
  infer_instance

/-- Verified entry offsets, return-free intervals and actual site information. -/
def Ready (a : Annot) : Prop :=
  Protected a .address ∧ Protected a .hash ∧ noReturn a 71 104

instance (a : Annot) : Decidable (Ready a) := by
  unfold Ready
  infer_instance

/-- Global hypotheses projected from the original checker run. -/
structure Program (a : Annot) (mem : Memory) (base : Nat) (t : Registers) : Prop where
  /-- Exact code loaded. -/
  loaded : Loaded mem base words
  /-- End of the code region is bounded. -/
  bound : base + 105 < 2^64
  /-- Same total memory, throughout nested calls. -/
  total : ∀ i, (mem i).isSome
  /-- Exact protected intervals and sites. -/
  ready : Ready a
  /-- Selected outer return. -/
  ret : a.RetPc base t.pc

variable {a : Annot} {mem : Memory} {base : Nat} {live : Registers → Prop}
  {s t u : Registers} {rc : Felt}

theorem Program.protected (pg : Program a mem base t) (k : Kind) : Protected a k := by
  cases k
  · exact pg.ready.1
  · exact pg.ready.2.1

private theorem Program.more (pg : Program a mem base t) (k : Kind)
    (inside : (base+entry k ≤ s.pc ∧ s.pc < base+entry k+27) ∨
      (base+entry k+28 ≤ s.pc ∧ s.pc < base+entry k+32)) : s ≠ t := by
  rintro rfl
  obtain ⟨lo,hi,_⟩ := pg.protected k
  have first := outside lo pg.ret
  have second := outside hi pg.ret
  omega

-- The actual check determines its range columns and selector in the
-- caller memory. Its two exits have different PC and AP displacements.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
private theorem cast (pg : Program a mem base t) (path : Tail a mem base live s t)
    (k : Kind) (here : s.pc = base + entry k)
    (x : Raw) (params : (paramCells 2).eval mem s = some [rc,field x]) :
    Observed mem s.ap rc x ∧
    ∃ v, Tail a mem base live v t ∧ v.fp = s.fp ∧
      ((x.val < limit ∧ v.pc = s.pc+22 ∧ v.ap = s.ap+5) ∨
       (¬ x.val < limit ∧ v.pc = s.pc+28 ∧ v.ap = s.ap+6)) := by
  have bound := pg.bound
  have off : entry k ≤ 33 := by cases k <;> decide
  have fit : s.pc < 2^64 := by omega
  have load : Loaded mem s.pc (wordsOf MathAddress.compiled.code) := by
    rw [here]
    apply Loaded.slice pg.loaded
    cases k <;> unfold Slice <;> decide +kernel
  have jump : (s.pc+12+(Felt.ofInt 16).val)%PRIME = s.pc+28 := by
    apply exit_jump_pc (by omega) (by omega)
    omega
  have exits : ∀ br ∈ MathAddress.compiled.branches,
      ¬ InRange s.pc MathAddress.compiled.size (br.exit.pc s.pc MathAddress.compiled.size) := by
    intro br h
    simp only [MathAddress.compiled,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · change ¬ InRange s.pc 22 (s.pc+22)
      unfold InRange
      omega
    · change ¬ InRange s.pc 22 ((s.pc+12+(Felt.ofInt 16).val)%PRIME)
      rw [jump]
      unfold InRange
      omega
  obtain ⟨lo,_,idx,pc,code,_⟩ := pg.protected k
  change RefExpr.eval mem s [.deref ⟨.fp,-4⟩,.deref ⟨.fp,-3⟩] = some [rc,field x] at params
  simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,Option.bind_eq_some_iff] at params
  have args : evalRefs mem s MathAddress.refs = some [[rc],[field x]] := by
    simp [MathAddress.refs,evalRefs,RefExpr.eval,CellExpr.eval,params.1,params.2]
  have pre : (Sierra.intoInterval 0 limit 3 3).pre [[rc],[field x]] := ⟨rc,field x,rfl⟩
  have setup := path.setting idx (by rw [pc,here]) code load fit exits args pre pg.total
  have gone : ¬ InRange s.pc MathAddress.compiled.size t.pc := by
    change ¬ InRange s.pc 22 t.pc
    have never := outside lo pg.ret
    unfold InRange
    omega
  obtain ⟨n,v,ran,exit,tail⟩ := path.split gone
  obtain ⟨out,cells⟩ := MathAddress.allExits rc (field x) mem s v n setup ran exit
  obtain ⟨br,index,pos,shift,fp,_⟩ := out
  refine ⟨⟨cells,MathAddress.flag setup ran exit⟩,v,tail,fp,?_⟩
  rw [MathNarrowing.answer_eq] at index
  simp only [Math.Narrowing.branch] at index
  by_cases inside : (field x).val < limit
  · rw [ite_eq_left inside] at index
    cases index
    exact .inl ⟨inside,pos,shift⟩
  · rw [ite_eq_right inside] at index
    cases index
    exact .inr ⟨inside,pos.trans jump,shift⟩

private def begin (good : Bool) := if good then 24 else 28

/-- The RET that ends the selected branch, relative to its helper entry. -/
def finish (good : Bool) := if good then 27 else 32

private def payload (k : Kind) (good : Bool) : ResOperand :=
  if good then .deref ⟨.fp,-3⟩ else .imm k.fallback

set_option maxRecDepth 8192 in
private theorem aligned (pg : Program a mem base t) (path : Tail a mem base live s t)
    (k : Kind) (here : s.pc = base+entry k+22) :
    ∃ v, Tail a mem base live v t ∧ v.pc = base+entry k+24 ∧ v.ap = s.ap+1 ∧ v.fp = s.fp := by
  have load : Loaded mem s.pc pad.words := by
    rw [here,Nat.add_assoc]
    apply Loaded.slice pg.loaded
    cases k <;> unfold Slice <;> decide +kernel
  obtain ⟨v,tail,z,value,pc,ap,fp⟩ := path.instruction (pg.more k (by omega)) load (by decide)
  have one : z = Felt.ofInt 1 := (Option.some.inj value).symm
  have small := path.ap 0 s (.done _)
  have prime := two_pow_251_lt_PRIME
  rw [one,show (Felt.ofInt 1).val = 1 by rfl,Nat.mod_eq_of_lt (by omega)] at ap
  exact ⟨v,tail,by rw [pc,here];rfl,ap,fp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem store (pg : Program a mem base t) (path : Tail a mem base live s t)
    (k : Kind) (good : Bool) (here : s.pc = base+entry k+begin good)
    (ptr : CellRef.read mem s ⟨.fp,-4⟩ = some rc)
    (x : Raw) (input : CellRef.read mem s ⟨.fp,-3⟩ = some (field x))
    (selected : good = decide (x.val < limit)) :
    ∃ w, Tail a mem base live w t ∧ w.pc = base+entry k+finish good ∧
      w.fp = s.fp ∧ w.ap = s.ap+2 ∧ (stackRef 2).eval mem w =
        some [rc+3,Felt.ofNat' (convert k x)] := by
  have which : begin good = 24 ∨ begin good = 28 := by cases good <;> decide
  have first : Loaded mem s.pc advance.words := by
    rw [here,Nat.add_assoc]
    apply Loaded.slice pg.loaded
    cases good <;> cases k <;> unfold Slice <;> decide +kernel
  obtain ⟨v,z,tail,pc,ap,fp,read,eq⟩ := path.pushed (pg.more k (by omega)) first (by decide)
  have next : z = rc+3 := by
    simp only [ResOperand.eval,ptr,DerefOrImm.eval,Option.bind_some,Option.map_some,
      Option.some.injEq] at eq
    exact eq.symm
  subst z
  change v.pc = s.pc+2 at pc
  have second : Loaded mem v.pc (push (payload k good)).words := by
    rw [pc,here,Nat.add_assoc,Nat.add_assoc]
    apply Loaded.slice pg.loaded
    cases good <;> cases k <;> unfold Slice <;> decide +kernel
  obtain ⟨w,y,rest,wpc,wap,wfp,output,eq⟩ := tail.pushed (pg.more k (by omega)) second
    (by cases good <;> cases k <;> decide)
  have number : y = Felt.ofNat' (convert k x) := by
    by_cases success : x.val < limit
    · rw [selected,decide_eq_true success] at eq
      have exactInput : CellRef.read mem v ⟨.fp,-3⟩ = some (field x) :=
        (CellRef.read_shift ap fp ⟨.fp,-3⟩).trans input
      have unchanged : Felt.ofNat' x.val = field x :=
        Fin.ext (Nat.mod_eq_of_lt (show x.val < PRIME from x.isLt))
      rw [convert,embed,ite_eq_left success,Option.getD_some,unchanged]
      exact Option.some.inj (eq.symm.trans exactInput)
    · rw [selected,decide_eq_false success] at eq
      change some (Felt.ofInt k.fallback) = some y at eq
      rw [Felt.ofInt_natCast] at eq
      rw [convert,embed,ite_eq_right success,Option.getD_none]
      exact (Option.some.inj eq).symm
  subst y
  have pointer : CellRef.read mem w ⟨.ap,-2⟩ = some (rc+3) :=
    (CellRef.read_shift wap wfp ⟨.ap,-1⟩).trans read
  refine ⟨w,rest,?_,wfp.trans fp,by omega,?_⟩
  · rw [wpc,pc,here]
    cases good <;> rfl
  · change RefExpr.eval mem w [.deref ⟨.ap,-2⟩,.deref ⟨.ap,-1⟩] = _
    simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,pointer,output]

/-- Cut the complete helper from any returning execution. It may be
followed by an enclosing caller that continues in the same memory. -/
theorem child (pg : Program a mem base t) (path : Tail a mem base live s t)
    (k : Kind) (here : s.pc = base+entry k)
    (x : Raw) (params : (paramCells 2).eval mem s = some [rc,field x]) :
    Observed mem s.ap rc x ∧
    ∃ w, Tail a mem base live w t ∧ w.pc = base+entry k+finish (decide (x.val < limit)) ∧
      w.fp = s.fp ∧ w.ap = s.ap+8 ∧
      (stackRef 2).eval mem w = some [rc+3,Felt.ofNat' (convert k x)] := by
  obtain ⟨checks,v,tail,vfp,out⟩ := cast pg path k here x params
  obtain ⟨z,rest,pc,fp,ap⟩ : ∃ z, Tail a mem base live z t ∧
      z.pc = base+entry k+begin (decide (x.val < limit)) ∧ z.fp = s.fp ∧ z.ap = s.ap+6 := by
    rcases out with ⟨yes,pc,ap⟩ | ⟨no,pc,ap⟩
    · obtain ⟨z,rest,pos,height,frame⟩ := aligned pg tail k (by rw [pc,here])
      rw [decide_eq_true yes]
      exact ⟨z,rest,pos,frame.trans vfp,by omega⟩
    · rw [decide_eq_false no]
      exact ⟨v,tail,by rw [pc,here];rfl,vfp,ap⟩
  change RefExpr.eval mem s [.deref ⟨.fp,-4⟩,.deref ⟨.fp,-3⟩] = some [rc,field x] at params
  simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,Option.bind_eq_some_iff] at params
  obtain ⟨w,after,pos,frame,height,values⟩ := store pg rest k _ pc
    ((CellRef.read_shift ap fp ⟨.fp,-4⟩).trans params.1) x
    ((CellRef.read_shift ap fp ⟨.fp,-3⟩).trans params.2) rfl
  exact ⟨checks,w,after,pos,frame.trans fp,by omega,values⟩

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report} {f : SFunc}

set_option maxRecDepth 8192 in
/-- Extract the generic prefix and suffix obligations without choosing a hint. -/
theorem extract {args : List Sierra.Value} (code : c.bytecode.toList = words)
    (ready : Ready (annotOf p c cert md r.envs))
    (run : Automatic.Run p c cert md r f args mem base s t) :
    let ann := annotOf p c cert md r.envs
    Program ann mem base t ∧ ∃ enabled, Tail ann mem base (ann.Live mem enabled base s.fp) s t := by
  have size := run.bound
  rw [← Array.length_toList,code] at size
  obtain ⟨enabled,_,trace,ap,checks⟩ := run.trace
  exact ⟨⟨code ▸ run.loaded,size,run.total,ready,run.ret⟩,
    enabled,⟨_,trace⟩,ap,checks⟩

/-- Every returning execution of either open helper has valid physical
columns and the prescribed zero-test at the actual selector address. -/
theorem openEntry (k : Kind) (x : Raw) (code : c.bytecode.toList = words)
    (ready : Ready (annotOf p c cert md r.envs))
    (run : Automatic.Run p c cert md r f [[rc],[field x]] mem base s t)
    (here : s.pc = base+entry k) :
    Observed mem s.ap rc x ∧ t.pc = base+entry k+finish (decide (x.val < limit)) ∧
    t.ap = s.ap+8 ∧ (stackRef 2).eval mem t = some [rc+3,Felt.ofNat' (convert k x)] := by
  obtain ⟨pg,_,path⟩ := extract code ready run
  obtain ⟨checks,w,tail,pos,fp,ap,out⟩ := child pg path k here x run.params
  have finalPc : (annotOf p c cert md r.envs).RetPc base w.pc := by
    obtain ⟨_,_,_,_,_,yes,no⟩ := pg.protected k
    have reaches : Automatic.atReturn (annotOf p c cert md r.envs)
        (1+entry k+finish (decide (x.val < limit))) := by
      cases decide (x.val < limit)
      · exact no
      · exact yes
    obtain ⟨j,bound,atRet,pc⟩ := (Automatic.atReturn_iff _ _).mp reaches
    exact ⟨j,bound,atRet,by omega⟩
  have done : w = t := by
    obtain ⟨_,suffix⟩ := tail.steps
    cases suffix with
    | done => rfl
    | step active => exact (active.2 ⟨finalPc,fp⟩).elim
  subst w
  exact ⟨checks,pos,ap,out⟩

end HairyCairoChecker.Source.AddressLaw
