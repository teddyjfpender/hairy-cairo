import HairyCairoChecker.Source.AddressLaw

/-! # All five conversions in the original closed caller

The actual run supplies the argument pushes, CALL frame and child RET.
Thread the returned pointer through the next four calls. Each conversion
must have a valid selector and three independently constrained range cells.
The two addresses and the three failure results remain on the same stack.
-/

namespace HairyCairoChecker.Source.AddressCaller

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.Source.Addresses HairyCairoSpec.Math.Address V1
open AddressFrames AddressLaw RangeRun

/-- The five child calls retain their actual source arguments, outputs,
selector and range segment in the same write-once memory. -/
def One (mem : Memory) (ap : Nat) (rc : Felt) (k : Kind) (x : Raw) : Prop :=
  mem ap = some rc ∧ mem (ap+1) = some (field x) ∧
  Observed mem (ap+4) rc x ∧
  mem (ap+10) = some (rc+3) ∧ mem (ap+11) = some (Felt.ofNat' (convert k x))

/-- Caller stack and builtin layout, comprising twelve stack cells and
three consecutive range cells per checked direct call. -/
def Calls (mem : Memory) (ap : Nat) (rc : Felt) : List (Kind × Raw) → Prop
  | [] => True
  | (k,x) :: rest => One mem ap rc k x ∧ Calls mem (ap+12) (rc+3) rest

variable {a : Annot} {mem : Memory} {base : Nat} {live : Registers → Prop}
  {s t u : Registers} {rc : Felt} {o : Nat} {n d : Int} {ref : CellRef}

private theorem before (pg : Program a mem base t)
    (here : base+71 ≤ s.pc ∧ s.pc < base+104) : s ≠ t := by
  rintro rfl
  exact outside pg.ready.2.2 pg.ret here

set_option maxRecDepth 8192 in
private theorem last (pg : Program a mem base t) (k : Kind) (good : Bool)
    (here : s.pc = base+entry k+finish good) : Loaded mem s.pc retInstr.words := by
  rw [here,Nat.add_assoc]
  apply Loaded.slice pg.loaded
  cases good <;> cases k <;> unfold Slice <;> decide +kernel

private theorem top {off : Int} {ap : Nat} {z : Felt} (h : CellRef.read mem s ⟨.ap,off⟩ = some z)
    (pos : (s.ap : Int) + off = ap) : mem ap = some z := by
  rw [read_ap _ _ _ (by omega),pos,Int.toNat_natCast] at h
  exact h

set_option maxHeartbeats 900000 in
private theorem invoke (pg : Program a mem base t) (path : Tail a mem base live s t)
    (k : Kind) (pos : s.pc = base+o) (room : 71 ≤ o ∧ o ≤ 91)
    (frame : s.fp = t.fp) (depth : s.fp ≤ s.ap) (ptr : ref.read mem s = some rc)
    (valid : (push (.deref ref)).valid)
    (cursor : Slice words o (push (.deref ref)).words)
    (literal : Slice words (o+1) (push (.imm n)).words)
    (branch : Slice words (o+3) (callInstr d).words)
    (jump : ((o+3 : Nat) : Int) + d = entry k) :
    One mem s.ap rc k (raw n) ∧
    ∃ v, Tail a mem base live v t ∧ v.pc = base+(o+5) ∧ v.fp = t.fp ∧
      v.fp ≤ v.ap ∧ v.ap = s.ap+12 ∧ CellRef.read mem v ⟨.ap,-2⟩ = some (rc+3) := by
  have first : Loaded mem s.pc (push (.deref ref)).words := by
    rw [pos]
    exact Loaded.slice pg.loaded cursor
  obtain ⟨q,y,tail,pc,ap,fp,pointer,eq⟩ := path.pushed (before pg (by omega)) first valid
  have same : y = rc := Option.some.inj (eq.symm.trans ptr)
  subst y
  have atNumber : q.pc = base+(o+1) := by rw [pc,pos];rfl
  have second : Loaded mem q.pc (push (.imm n)).words := by
    rw [atNumber]
    exact Loaded.slice pg.loaded literal
  obtain ⟨r,z,more,pc₂,ap₂,fp₂,value,eq⟩ :=
    tail.pushed (before pg (by omega)) second (by rfl)
  have signed : z = field (raw n) :=
    (Option.some.inj (show some (Felt.ofInt n) = some z from eq)).symm.trans (Fin.ext (Felt.val_ofInt n))
  subst z
  have atCall : r.pc = base+(o+3) := by rw [pc₂,atNumber];rfl
  have callCode : Loaded mem r.pc (callInstr d).words := by
    rw [atCall]
    exact Loaded.slice pg.loaded branch
  have args : (stackRef 2).eval mem r = some [rc,field (raw n)] := by
    have shifted : CellRef.read mem r ⟨.ap,-2⟩ = some rc :=
      (CellRef.read_shift ap₂ fp₂ ⟨.ap,-1⟩).trans pointer
    change RefExpr.eval mem r [.deref ⟨.ap,-2⟩,.deref ⟨.ap,-1⟩] = _
    simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,shifted,value]
  obtain ⟨w,call,inside⟩ := more.next (before pg (by omega))
  have validCall : (callInstr d).valid := by rfl
  obtain ⟨_,_,start,height,link⟩ := call_step validCall callCode call
  have bound := pg.bound
  have off : entry k ≤ 33 := by cases k <;> decide
  have begin : w.pc = base+entry k := by
    rw [start,atCall]
    apply exit_jump_pc (by omega) (by omega)
    omega
  obtain ⟨checked,b,resume,ret,keep,amount,out⟩ :=
    child pg inside k begin (raw n) ((paramCells_eval link 2).trans args)
  have ne : b ≠ t := by intro eq;subst b;omega
  obtain ⟨v,step,rest⟩ := resume.next ne
  have small := path.ap 0 s (.done _)
  obtain ⟨rpos,rfp,rap⟩ := call_ret validCall callCode call (by omega) (by omega)
    keep (last pg k _ ret) step
  have output := (stackRef_eval_ap rap 2).trans out
  change RefExpr.eval mem v [.deref ⟨.ap,-2⟩,.deref ⟨.ap,-1⟩] = some [_,_] at output
  simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,Option.bind_eq_some_iff] at output
  rw [show w.ap = s.ap+4 by omega] at checked
  exact ⟨⟨top pointer (by omega),top value (by omega),checked,
    top output.1 (by omega),top output.2 (by omega)⟩,
    v,rest,by omega,by omega,by omega,by omega,output.1⟩

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report} {f : SFunc}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
/-- No part of the builtin witness is inferred from a standalone helper
execution. Each actual child RET restores the parent in this trace. -/
theorem caller (code : c.bytecode.toList = words)
    (ready : Ready (annotOf p c cert md r.envs))
    (run : Automatic.Run p c cert md r f [[rc]] mem base s t)
    (here : s.pc = base+71) : Calls mem s.ap rc samples := by
  obtain ⟨pg,_,path⟩ := extract code ready run
  have ptr := run.params
  change RefExpr.eval mem s [.deref ⟨.fp,-3⟩] = some [rc] at ptr
  simp [RefExpr.eval,CellExpr.eval,List.mapM_cons,Option.bind_eq_some_iff] at ptr
  obtain ⟨first,u,tail,pc,fp,depth,ap,cursor⟩ := invoke (n := 0x123) (d := -74)
    pg path .address here (by decide) run.fp.symm (Nat.le_of_eq run.frame.symm) ptr (by decide)
    (by unfold Slice;decide +kernel) (by unfold Slice;decide +kernel)
    (by unfold Slice;decide +kernel) (by decide)
  obtain ⟨second,w,mid,pos,frame,stack,height,next⟩ := invoke (n := -1) (d := -79)
    pg tail .address pc (by decide) fp depth cursor (by decide)
    (by unfold Slice;decide +kernel) (by unfold Slice;decide +kernel)
    (by unfold Slice;decide +kernel) (by decide)
  obtain ⟨third,y,cont,location,outer,order,after,advanced⟩ := invoke (n := limit) (d := -84)
    pg mid .address pos (by decide) frame stack next (by decide)
    (by unfold Slice;decide +kernel) (by unfold Slice;decide +kernel)
    (by unfold Slice;decide +kernel) (by decide)
  obtain ⟨fourth,z,more,position,parent,bound,amount,lastPtr⟩ := invoke (n := 0x456) (d := -56)
    pg cont .hash location (by decide) outer order advanced (by decide)
    (by unfold Slice;decide +kernel) (by unfold Slice;decide +kernel)
    (by unfold Slice;decide +kernel) (by decide)
  have fifth := (invoke (n := -5) (d := -61)
    pg more .hash position (by decide) parent bound lastPtr (by decide)
    (by unfold Slice;decide +kernel) (by unfold Slice;decide +kernel)
    (by unfold Slice;decide +kernel) (by decide)).1
  rw [amount,after,height,ap] at fifth
  rw [after,height,ap] at fourth
  rw [height,ap] at third
  rw [ap] at second
  exact ⟨first,second,third,fourth,fifth,trivial⟩

end HairyCairoChecker.Source.AddressCaller
