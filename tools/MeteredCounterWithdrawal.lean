import MeteredCounterConstructorSound
import MeteredCounterSlice

/-! Construct the shared first-withdrawal failure path for all stateful
entries in the stock class. The wrapper never inspects calldata contents. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Method
set_option maxRecDepth 8192

def early (meth : Method) (len g : Nat) : Route :=
  let pc := meth.row.offset
  let ep := meth.denied
  let v := (2^128-meth.fee)+g
  { stack := #[ptr 2 0,word g,ptr 3 0,ptr 4 0,ptr 4 len,ptr 1 0,ptr 5 0,word 0,word v,
      ptr 1 7,ptr 0 (ep+2),word (ascii "Out of gas"),ptr 1 11,ptr 0 560,ptr 32 0,ptr 32 0,
      ptr 32 1,ptr 2 1,word g,ptr 3 0,word 1,ptr 32 0,ptr 32 1]
    checks := #[v]
    sys := #[]
    path := [reg (pc+2) 8 7,reg (pc+4) 9 7,reg (pc+5) 9 7,reg ep 9 7,reg 556 11 11,
      reg 558 12 11,reg 1145 14 14,reg 1147 15 14,reg 1148 15 14,reg 1149 16 14,
      reg 1151 17 14,reg 560 17 11,reg (ep+2) 17 7,reg (ep+4) 18 7,reg (ep+5) 19 7,
      reg (ep+6) 20 7,reg (ep+8) 21 7,reg (ep+9) 22 7,reg (ep+10) 23 7,exitReg 23] }

variable {meth : Method} {q : Request} {g len : Nat}
local notation "atPC" => opcode (image contract)
local notation "pc0" => meth.row.offset
local notation "ep" => meth.denied
local notation "msg" => word (ascii "Out of gas")
local macro "eachMethod" k:ident : term => `(by cases ($k) <;> rfl)

-- Check all 60 possible concrete edges of this shared path. The funded
-- getter of 28 edges already exhausted 1,200,000 heartbeats.
set_option maxHeartbeats 3400000 in
theorem earlyWalk (poor : g < meth.fee) :
    (meth.early len g).Walked q meth.row (noWithdrawal q.before g) := by
  intro m c base prog last read
  rw [Route.fast_eq] at read
  have cap : meth.fee < 2^128 := by cases meth <;> decide
  have room : g+(2^128-meth.fee) < feltModulus := by
    have : 2^128 < feltModulus := by decide
    omega
  have eq : initial meth.row = reg pc0 7 7 := by cases meth <;> rfl
  rw [eq]
  simp only [early,checkSteps,Bool.and_eq_true,last,beq_iff_eq]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC pc0) ⟨word 0,ptr 5 0,word 7⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC (pc0+2)) ⟨word ((2^128-meth.fee)+g),word g,word (2^128-meth.fee)⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth)
      (Route.addLeft _ _ _ _ _ room (eachMethod meth) (eachMethod meth) (eachMethod meth))
  · exact Route.run base prog read (atPC (pc0+4))
      ⟨word ((2^128-meth.fee)+g),ptr 2 0,word ((2^128-meth.fee)+g)⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth)
      (Route.asserted _ _ _ _ (eachMethod meth) (eachMethod meth) (eachMethod meth))
  · exact Route.run base prog read (atPC (pc0+5)) ⟨ptr 5 0,ptr 5 0,word (ep-(pc0+5))⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC ep) ⟨ptr 1 7,ptr 0 (ep+2),word (556-ep)⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC 556) ⟨msg,ptr 0 (ep+2),msg⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 558) ⟨ptr 1 11,ptr 0 560,word 587⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1145) ⟨ptr 0 560,ptr 0 560,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1147) ⟨msg,ptr 32 0,msg⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1148) ⟨ptr 32 0,ptr 0 560,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1149) ⟨ptr 32 1,ptr 32 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1151) ⟨ptr 1 11,ptr 0 560,ptr 0 560⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 560) ⟨ptr 1 7,ptr 0 (ep+2),ptr 0 (ep+2)⟩ rfl rfl rfl (eachMethod meth)
  · exact Route.run base prog read (atPC (ep+2)) ⟨ptr 2 1,ptr 2 0,word 1⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC (ep+4)) ⟨word g,ptr 5 0,word g⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth)
      (Route.asserted _ _ _ _ (eachMethod meth) (eachMethod meth) (eachMethod meth))
  · exact Route.run base prog read (atPC (ep+5)) ⟨ptr 3 0,ptr 5 0,ptr 3 0⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC (ep+6)) ⟨word 1,ptr 5 0,word 1⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC (ep+8)) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC (ep+9)) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · exact Route.run base prog read (atPC (ep+10)) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩
      (eachMethod meth) (eachMethod meth) (eachMethod meth) (eachMethod meth)
  · rfl

#print axioms earlyWalk
end MeteredCounter.Method
