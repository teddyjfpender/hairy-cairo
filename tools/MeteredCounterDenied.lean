import MeteredCounterMethod

/-! All three stateful wrappers use the same Out of gas allocator at
PC 556. The return PC and the final epilogue depend on the selector. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Method
set_option maxRecDepth 8192

variable {meth : Method} {m : Store} {g last n : Nat} {args : Array Felt}
local notation "win7" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))
local macro "sameOp" k:ident : term => `(by cases ($k) <;> rfl)
local macro "inside" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

private theorem allocate (p : Program m (image contract))
    (run : Walk m last n (reg meth.denied 9 7)) :
    ∃ a k, Read m 15 (.relocatable a) ∧ Read m 16 (ptr a.segment (a.offset+1)) ∧
      m.read a = some (word (ascii "Out of gas")) ∧
      Walk m last k (reg (meth.denied+2) 17 7) ∧ n = k+9 := by
  obtain ⟨_,s1,t1,r556,t101⟩ := callRel p run (556-meth.denied) (win meth) (sameOp meth)
    (immediate p (meth.denied+1) (556-meth.denied) (inside meth) (sameOp meth))
    (sameOp meth) (sameOp meth) (sameOp meth)
  have jump : meth.denied + (556-meth.denied) = 556 := sameOp meth
  rw [jump] at r556
  obtain ⟨_,msg,r558,t556⟩ := copyCell p r556 11 10 ⟨0,557⟩ win7 rfl
    (immediate p 557 (ascii "Out of gas") (by decide) rfl) rfl 558 rfl
  obtain ⟨_,s2,t2,r1145,t558⟩ := callRel p r558 587 win7 rfl
    (immediate p 559 587 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,r1147,t1145⟩ := reserve p r1145 13 13 win7 rfl
    (immediate p 1146 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨a,_,alloc,value,r1148,t1147⟩ := indirect p r1147 11 14 win7 rfl msg rfl rfl
  obtain ⟨_,start,r1149,t1148⟩ := copyCell p r1148 15 13 ⟨1,14⟩ win7 rfl alloc rfl 1149 rfl
  obtain ⟨_,_,_,finish,ptrCell,step,r1151,t1149⟩ := addCell p r1149 16 14 ⟨0,1150⟩ win7 rfl
    (immediate p 1150 1 (by decide) rfl) rfl 1151 rfl
  rw [stack ptrCell alloc] at step
  rw [plusOne step] at finish
  obtain ⟨_,r560,t1151⟩ := ret p r1151 12 13 win7 rfl 11 ⟨0,560⟩ s2 t2 rfl
  obtain ⟨k,r103,t560⟩ := ret p r560 9 10 win7 rfl 7 ⟨0,meth.denied+2⟩ s1 t1 rfl
  exact ⟨a,k,start,finish,value,r103,by omega⟩

theorem outOfGas (ctx : Entered m args g) (small : g < meth.fee)
    (run : Walk m last n (reg meth.row.offset 7 7)) :
    n = 20 ∧ Returned m last 1 g 0 ⟨true,[ascii "Out of gas"]⟩ := by
  have p := ctx.program
  obtain ⟨_,r101,t0⟩ := refusedAt ctx small run
  obtain ⟨a,_,start,finish,value,r103,t101⟩ := allocate (meth := meth) p r101
  obtain ⟨_,_,_,rc,base,inc,r105,t103⟩ := addCell p r103 17 0 ⟨0,meth.denied+3⟩
    (win meth) (sameOp meth) (immediate p (meth.denied+3) 1 (inside meth) (sameOp meth))
    (sameOp meth) (meth.denied+4) (sameOp meth)
  rw [stack base ctx.rc] at inc
  rw [offsetFromZero (by decide) inc] at rc
  obtain ⟨_,gas,r106,t105⟩ := copyCell p r105 18 6 ⟨1,1⟩ (win meth)
    (sameOp meth) ctx.fuel (sameOp meth) (meth.denied+5) (sameOp meth)
  obtain ⟨_,sys,r107,t106⟩ := copyCell p r106 19 6 ⟨1,2⟩ (win meth)
    (sameOp meth) ctx.system (sameOp meth) (meth.denied+6) (sameOp meth)
  obtain ⟨_,panic,r109,t107⟩ := copyCell p r107 20 6 ⟨0,meth.denied+7⟩ (win meth) (sameOp meth)
    (immediate p (meth.denied+7) 1 (inside meth) (sameOp meth))
    (sameOp meth) (meth.denied+8) (sameOp meth)
  obtain ⟨_,lo,r110,t109⟩ := copyCell p r109 21 6 ⟨1,15⟩ (win meth)
    (sameOp meth) start (sameOp meth) (meth.denied+9) (sameOp meth)
  obtain ⟨_,hi,r111,t110⟩ := copyCell p r110 22 6 ⟨1,16⟩ (win meth)
    (sameOp meth) finish (sameOp meth) (meth.denied+10) (sameOp meth)
  obtain ⟨_,done,t111⟩ := ret p r111 5 6 (win meth)
    (sameOp meth) 0 ⟨5,0⟩ ctx.frame ctx.returnPc (sameOp meth)
  obtain ⟨stop,len⟩ := finishWalk done
  subst last
  exact ⟨by omega,rc,gas,sys,panic,a,⟨a.segment,a.offset+1⟩,lo,hi,Buffer.singleton value (by decide)⟩

#print axioms outOfGas
end MeteredCounter.Method
