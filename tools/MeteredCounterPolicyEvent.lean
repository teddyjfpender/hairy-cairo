import MeteredCounterPolicyEmit

/-! The variant branches must identify CounterDecreased. The CPU
must supply the exact key and the original debit as the only datum. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192
variable {m : Store} {args : Array Felt} {last n g amount fuel left : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

private theorem caseAt {pc v : Nat} {code : Array Felt}
    (p : Program m code) (run : Walk m last n (reg pc 64 21))
    (valid : Window code pc 64 21 60 20)
    (src : source (reg pc 64 21) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (imm : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode code pc) .op1 .assertEq .regular .regular .regular)
    (size : (opcode code pc).size = 2) :
    Read m 60 (word v) ∧ ∃ k, Walk m last k (reg (pc+2) 64 21) ∧ n = k+1 := by
  obtain ⟨dst,x,y,a,res,⟨q,b,f⟩,k,rd,_,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep p run 60 20 valid
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  have hp : q = ⟨0,pc+2⟩ := by rw [← size]; exact hpc.2.2.symm
  rw [← Option.some.inj (hr.symm.trans ha),fixed (reads src atRight ry) imm] at rd
  rw [hp,hb,hf] at tail
  exact ⟨rd,k,tail,len⟩


private theorem variant (p : Program m (image contract))
    (run : Walk m last n (reg 939 62 21)) (tag : Read m 60 (word 3)) :
    ∃ k, Walk m last k (reg 975 64 21) ∧ n = k+4 := by
  obtain ⟨_,_,_,first,t939⟩ := jumpIf p run 62 20 12 true win rfl
    (immediate p 940 12 (by decide) rfl) rfl rfl rfl
  split at first
  · obtain ⟨_,_,_,second,t941⟩ := jumpIf p first 63 20 6 true win rfl
      (immediate p 942 6 (by decide) rfl) rfl rfl rfl
    split at second
    · have bad := (caseAt p second win rfl (immediate p 944 1 (by decide) rfl) rfl rfl).1
      exact False.elim ((by decide : word 3 ≠ word 1) (stack tag bad))
    · obtain ⟨_,_,r949,t947⟩ := caseAt p second win rfl (immediate p 948 3 (by decide) rfl) rfl rfl
      obtain ⟨k,r975,t949⟩ := jumpRel p r949 20 20 26 win rfl (immediate p 950 26 (by decide) rfl) rfl rfl
      exact ⟨k,r975,by omega⟩
  obtain ⟨_,_,_,second,_⟩ := jumpIf p first 63 20 6 true win rfl
    (immediate p 952 6 (by decide) rfl) rfl rfl rfl
  split at second
  · have bad := (caseAt p second win rfl (immediate p 954 5 (by decide) rfl) rfl rfl).1
    exact False.elim ((by decide : word 3 ≠ word 5) (stack tag bad))
  · have bad := (caseAt p second win rfl (immediate p 958 7 (by decide) rfl) rfl rfl).1
    exact False.elim ((by decide : word 3 ≠ word 7) (stack tag bad))

private theorem select (p : Program m (image contract))
    (env : Update.Locals .decrease m g amount) (run : Walk m last n (reg 929 57 21))
    (tag : m.read ⟨3,30⟩ = some (word 0)) :
    Read m 61 (word amount) ∧ ∃ k, Walk m last k (reg 975 64 21) ∧ n = k+10 := by
  obtain ⟨_,_,flag,c30,r930,t929⟩ := indexed p run 57 17 3 30 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,tail,t930⟩ := jumpIf p r930 57 20 107 false win rfl
    (immediate p 931 107 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c30 tag,if_pos rfl] at tail
  obtain ⟨_,r934,t932⟩ := reserve p tail 20 20 win rfl (immediate p 933 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,r936,t934⟩ := reserve p r934 20 20 win rfl (immediate p 935 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,code,r938,t936⟩ := copyCell p r936 60 20 ⟨0,937⟩ win rfl
    (immediate p 937 3 (by decide) rfl) rfl 938 rfl
  obtain ⟨_,value,r939,t938⟩ := copyCell p r938 61 20 ⟨1,18⟩ win rfl env.arg rfl 939 rfl
  obtain ⟨k,r975,len⟩ := variant p r939 code
  exact ⟨value,k,r975,by omega⟩

theorem emit (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 929 57 21)) (fits : amount < 2^128)
    (gas : m.read ⟨3,29⟩ = some (word left)) (tag : m.read ⟨3,30⟩ = some (word 0))
    (bound : left < 2^64) :
    EmitAt m left amount ∧ ∃ k, Walk m last k (reg 1008 72 21) ∧ n = k+27 := by
  have p := ctx.program
  obtain ⟨arg,_,r975,len⟩ := select p env run tag
  obtain ⟨_,_,budget,c29,r976,t975⟩ := indexed p r975 64 17 3 29 true env.sys win rfl rfl rfl rfl
  rw [fixed c29 gas] at budget
  obtain ⟨_,key,r978,t976⟩ := copyCell p r976 65 20 ⟨0,977⟩ win rfl
    (immediate p 977 decreasedKey (by decide) rfl) rfl 978 rfl
  obtain ⟨a,_,ka,kv,r979,t978⟩ := indirect p r978 65 58 win rfl key rfl rfl
  obtain ⟨b,_,da,dv,r980,t979⟩ := indirect p r979 61 59 win rfl arg rfl rfl
  obtain ⟨_,paid,r981,t980⟩ := copyCell p r980 66 20 ⟨1,64⟩ win rfl budget rfl 981 rfl
  obtain ⟨_,ka',r982,t981⟩ := copyCell p r981 67 20 ⟨1,58⟩ win rfl ka rfl 982 rfl
  obtain ⟨_,_,_,kb,k0,inc,r984,t982⟩ := addCell p r982 68 58 ⟨0,983⟩ win rfl
    (immediate p 983 1 (by decide) rfl) rfl 984 rfl
  rw [stack k0 ka] at inc
  rw [plusOne inc] at kb
  obtain ⟨_,da',r985,t984⟩ := copyCell p r984 69 20 ⟨1,59⟩ win rfl da rfl 985 rfl
  obtain ⟨_,_,_,db,d0,inc',r987,t985⟩ := addCell p r985 70 59 ⟨0,986⟩ win rfl
    (immediate p 986 1 (by decide) rfl) rfl 987 rfl
  rw [stack d0 da] at inc'
  rw [plusOne inc'] at db
  obtain ⟨_,r1000,t987⟩ := jumpRel p r987 20 20 13 win rfl (immediate p 988 13 (by decide) rfl) rfl rfl
  obtain ⟨_,kind,r1002,t1000⟩ := copyCell p r1000 71 20 ⟨0,1001⟩ win rfl
    (immediate p 1001 (ascii "EmitEvent") (by decide) rfl) rfl 1002 rfl
  obtain ⟨_,_,e,c31,r1003,t1002⟩ := indexed p r1002 71 17 3 31 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,l,c32,r1004,t1003⟩ := indexed p r1003 66 17 3 32 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,a0,c33,r1005,t1004⟩ := indexed p r1004 67 17 3 33 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,a1,c34,r1006,t1005⟩ := indexed p r1005 68 17 3 34 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,b0,c35,r1007,t1006⟩ := indexed p r1006 69 17 3 35 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,k,b1,c36,r1008,t1007⟩ := indexed p r1007 70 17 3 36 false env.sys win rfl rfl rfl rfl
  rw [stack e kind] at c31
  rw [stack l paid] at c32
  rw [stack a0 ka'] at c33
  rw [stack a1 kb] at c34
  rw [stack b0 da'] at c35
  rw [stack b1 db] at c36
  have keys := Buffer.via (i := 33) c33 c34 (Buffer.singleton kv (by decide)) (by decide)
  have data := Buffer.via (i := 35) c35 c36 (Buffer.singleton dv (fits.trans (by decide))) (show 1 ≤ 4096 by decide)
  exact ⟨⟨c31,c32,keys,data,bound⟩,k,r1008,by omega⟩


#print axioms emit
end MeteredCounter.Callback
