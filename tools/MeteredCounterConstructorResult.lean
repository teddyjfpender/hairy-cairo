import MeteredCounterConstructorInput

/-! Close either storage failure or a successful constructor. In the
latter case the span pointer is private but both ends must agree. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Constructor
set_option maxRecDepth 8192

inductive Write where
  | counter
  | owner

def Write.pc : Write → Nat | .counter => 444 | .owner => 459
def Write.ap : Write → Nat | .counter => 27 | .owner => 32
def Write.delta : Write → Nat | .counter => 40 | .owner => 15
def Write.panic : Write → Nat | .counter => 485 | .owner => 475
def Write.offset : Write → Nat | .counter => 0 | .owner => 7

variable {m : Store} {last n g left : Nat} {args : Array Felt} {stage : Write}
local macro "sameOp" k:ident : term => `(by cases ($k) <;> rfl)
local macro "inside" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

theorem failed (ctx : Entered m args g) (run : Walk m last n (reg stage.pc stage.ap 7))
    (gas : m.read ⟨3,stage.offset+5⟩ = some (word left))
    (tag : m.read ⟨3,stage.offset+6⟩ = some (word 1))
    {a b : Address} (lo : m.read ⟨3,stage.offset+7⟩ = some (.relocatable a))
    (hi : m.read ⟨3,stage.offset+8⟩ = some (.relocatable b))
    (payload : Buffer m a b [ascii "Syscall out of gas"]) :
    n = 9 ∧ Returned m last 5 left (stage.offset+9) ⟨true,[ascii "Syscall out of gas"]⟩ := by
  have p := ctx.program
  obtain ⟨_,_,rd,t,r1,t0⟩ := indexed p run stage.ap 2 3 (stage.offset+6) true ctx.system
    (win stage) (sameOp stage) (sameOp stage) (sameOp stage) (sameOp stage)
  obtain ⟨_,_,flag,tail,t1⟩ := jumpIf p r1 stage.ap 6 stage.delta false (win stage) (sameOp stage)
    (immediate p (stage.pc+2) stage.delta (inside stage) (sameOp stage))
    (sameOp stage) (sameOp stage) (sameOp stage)
  have target : stage.pc+1+stage.delta = stage.panic := sameOp stage
  rw [stack flag rd,fixed t tag,if_neg (by decide),target] at tail
  obtain ⟨_,_,_,rc,base,inc,r2,t2⟩ := addCell p tail (stage.ap+1) 0 ⟨0,stage.panic+1⟩
    (win stage) (sameOp stage) (immediate p (stage.panic+1) 5 (inside stage) (sameOp stage))
    (sameOp stage) (stage.panic+2) (sameOp stage)
  rw [stack base ctx.rc] at inc
  rw [offsetFromZero (by decide) inc] at rc
  obtain ⟨_,_,amount,cell,r3,t3⟩ := indexed p r2 (stage.ap+2) 2 3 (stage.offset+5) true
    ctx.system (win stage) (sameOp stage) (sameOp stage) (sameOp stage) (sameOp stage)
  rw [fixed cell gas] at amount
  obtain ⟨_,_,_,sys,u,s,r5,t4⟩ := addCell p r3 (stage.ap+3) 2 ⟨0,stage.panic+4⟩
    (win stage) (sameOp stage) (immediate p (stage.panic+4) (stage.offset+9)
      (inside stage) (sameOp stage)) (sameOp stage) (stage.panic+5) (sameOp stage)
  rw [stack u ctx.system] at s
  rw [offsetFromZero (inside stage) s] at sys
  obtain ⟨_,panic,r7,t5⟩ := copyCell p r5 (stage.ap+4) 6 ⟨0,stage.panic+6⟩ (win stage)
    (sameOp stage) (immediate p (stage.panic+6) 1 (inside stage) (sameOp stage))
    (sameOp stage) (stage.panic+7) (sameOp stage)
  obtain ⟨_,_,start,aa,r8,t7⟩ := indexed p r7 (stage.ap+5) 2 3 (stage.offset+7) true
    ctx.system (win stage) (sameOp stage) (sameOp stage) (sameOp stage) (sameOp stage)
  obtain ⟨_,_,finish,bb,r9,t8⟩ := indexed p r8 (stage.ap+6) 2 3 (stage.offset+8) true
    ctx.system (win stage) (sameOp stage) (sameOp stage) (sameOp stage) (sameOp stage)
  rw [fixed aa lo] at start
  rw [fixed bb hi] at finish
  obtain ⟨_,done,t9⟩ := ret p r9 5 6 (win stage) (sameOp stage)
    0 ⟨5,0⟩ ctx.frame ctx.returnPc (sameOp stage)
  obtain ⟨stop,len⟩ := finishWalk done
  subst last
  exact ⟨by omega,rc,amount,sys,panic,a,b,start,finish,payload⟩

local notation "win7" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

theorem committed (ctx : Entered m args g) (run : Walk m last n (reg 459 32 7))
    (gas : m.read ⟨3,12⟩ = some (word left)) (tag : m.read ⟨3,13⟩ = some (word 0))
    {a : Address} (output : Read m (last-2) (.relocatable a)) :
    n = 11 ∧ Returned m last 5 left 14 ⟨false,[]⟩ := by
  have p := ctx.program
  obtain ⟨_,_,rd,t,r460,t459⟩ := indexed p run 32 2 3 13 true ctx.system win7 rfl rfl rfl rfl
  obtain ⟨_,_,flag,r462,t460⟩ := jumpIf p r460 32 6 15 false win7 rfl
    (immediate p 461 15 (by decide) rfl) rfl rfl rfl
  rw [stack flag rd,fixed t tag,if_pos rfl] at r462
  obtain ⟨_,_,amount,cell,r463,t462⟩ := indexed p r462 33 2 3 12 true ctx.system win7 rfl rfl rfl rfl
  rw [fixed cell gas] at amount
  obtain ⟨_,r465,t463⟩ := reserve p r463 6 6 win7 rfl
    (immediate p 464 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,_,_,rc,base,inc,r467,t465⟩ := addCell p r465 35 0 ⟨0,466⟩ win7 rfl
    (immediate p 466 5 (by decide) rfl) rfl 467 rfl
  rw [stack base ctx.rc] at inc
  rw [offsetFromZero (by decide) inc] at rc
  obtain ⟨_,leftCell,r468,t467⟩ := copyCell p r467 36 6 ⟨1,33⟩ win7 rfl amount rfl 468 rfl
  obtain ⟨_,_,_,sys,u,s,r470,t468⟩ := addCell p r468 37 2 ⟨0,469⟩ win7 rfl
    (immediate p 469 14 (by decide) rfl) rfl 470 rfl
  rw [stack u ctx.system] at s
  rw [offsetFromZero (by decide) s] at sys
  obtain ⟨_,ok,r472,t470⟩ := copyCell p r470 38 6 ⟨0,471⟩ win7 rfl
    (immediate p 471 0 (by decide) rfl) rfl 472 rfl
  obtain ⟨_,_,v,_,lo,_,raw,eq,r473,t472⟩ := assign p r472 39 6 (.cell ⟨1,34⟩)
    false win7 rfl rfl 473 rfl
  change Read m 34 v at raw
  obtain ⟨_,hi,r474,t473⟩ := copyCell p r473 40 6 ⟨1,34⟩ win7 rfl raw rfl 474 rfl
  obtain ⟨_,done,t474⟩ := ret p r474 5 6 win7 rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨stop,len⟩ := finishWalk done
  subst last
  have same : v = .relocatable a := Eq.trans eq (stack lo output)
  rw [same] at hi
  exact ⟨by omega,rc,leftCell,sys,ok,a,a,output,hi,Buffer.empty m a⟩

#print axioms failed
#print axioms committed
end MeteredCounter.Constructor
