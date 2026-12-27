import MeteredCounterUpdateReturn
import MeteredCounterEmit

/-! An accepted event request carries exactly the Increase variant. The
two private branch choices in the emitted enum dispatch are forced by the
asserted tag. Its private key and data allocations may alias other memory. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192

variable {m : Store} {args : Array Felt} {last n g amount fuel left : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

private theorem caseAt {pc v : Nat} {code : Array Felt}
    (p : Program m code) (run : Walk m last n (reg pc 40 21))
    (valid : Window code pc 40 21 36 20)
    (src : source (reg pc 40 21) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (imm : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode code pc) .op1 .assertEq .regular .regular .regular)
    (size : (opcode code pc).size = 2) :
    Read m 36 (word v) ∧ ∃ k, Walk m last k (reg (pc+2) 40 21) ∧ n = k+1 := by
  obtain ⟨dst,x,y,a,res,⟨q,b,f⟩,k,rd,_,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep p run 36 20 valid
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  have hp : q = ⟨0,pc+2⟩ := by rw [← size]; exact hpc.2.2.symm
  rw [← Option.some.inj (hr.symm.trans ha),fixed (reads src atRight ry) imm] at rd
  rw [hp,hb,hf] at tail
  exact ⟨rd,k,tail,len⟩

private theorem variant (p : Program m (image contract))
    (run : Walk m last n (reg 629 38 21)) (tag : Read m 36 (word 5)) :
    ∃ k, Walk m last k (reg 651 40 21) ∧ n = k+4 := by
  obtain ⟨_,_,_,first,t629⟩ := jumpIf p run 38 20 12 true win rfl
    (immediate p 630 12 (by decide) rfl) rfl rfl rfl
  split at first
  · obtain ⟨_,_,_,second,_⟩ := jumpIf p first 39 20 6 true win rfl
      (immediate p 632 6 (by decide) rfl) rfl rfl rfl
    split at second
    · have bad := (caseAt p second win rfl (immediate p 634 1 (by decide) rfl) rfl rfl).1
      exact False.elim ((by decide : word 5 ≠ word 1) (stack tag bad))
    · have bad := (caseAt p second win rfl (immediate p 638 3 (by decide) rfl) rfl rfl).1
      exact False.elim ((by decide : word 5 ≠ word 3) (stack tag bad))
  obtain ⟨_,_,_,second,t641⟩ := jumpIf p first 39 20 6 true win rfl
    (immediate p 642 6 (by decide) rfl) rfl rfl rfl
  split at second
  · obtain ⟨_,_,r645,t643⟩ := caseAt p second win rfl (immediate p 644 5 (by decide) rfl) rfl rfl
    obtain ⟨k,r651,t645⟩ := jumpRel p r645 20 20 6 win rfl (immediate p 646 6 (by decide) rfl) rfl rfl
    exact ⟨k,r651,by omega⟩
  · have bad := (caseAt p second win rfl (immediate p 648 7 (by decide) rfl) rfl rfl).1
    exact False.elim ((by decide : word 5 ≠ word 7) (stack tag bad))

private theorem select (p : Program m (image contract))
    (env : Update.Locals .increase m g amount) (run : Walk m last n (reg 619 33 21))
    (tag : m.read ⟨3,13⟩ = some (word 0)) :
    Read m 37 (word amount) ∧ ∃ k, Walk m last k (reg 651 40 21) ∧ n = k+10 := by
  obtain ⟨_,_,flag,c13,r620,t619⟩ := indexed p run 33 17 3 13 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,tail,t620⟩ := jumpIf p r620 33 20 107 false win rfl
    (immediate p 621 107 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c13 tag,if_pos rfl] at tail
  obtain ⟨_,r624,t622⟩ := reserve p tail 20 20 win rfl (immediate p 623 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,r626,t624⟩ := reserve p r624 20 20 win rfl (immediate p 625 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,code,r628,t626⟩ := copyCell p r626 36 20 ⟨0,627⟩ win rfl
    (immediate p 627 5 (by decide) rfl) rfl 628 rfl
  obtain ⟨_,value,r629,t628⟩ := copyCell p r628 37 20 ⟨1,18⟩ win rfl env.arg rfl 629 rfl
  obtain ⟨k,r651,len⟩ := variant p r629 code
  exact ⟨value,k,r651,by omega⟩

theorem emit (ctx : Entered m args fuel) (env : Update.Locals .increase m g amount)
    (run : Walk m last n (reg 619 33 21)) (fits : amount < 2^128)
    (gas : m.read ⟨3,12⟩ = some (word left)) (tag : m.read ⟨3,13⟩ = some (word 0))
    (bound : left < 2^64) :
    EmitAt m left amount ∧ ∃ k, Walk m last k (reg 698 48 21) ∧ n = k+27 := by
  have p := ctx.program
  obtain ⟨arg,_,r651,len⟩ := select p env run tag
  obtain ⟨_,_,budget,c12,r652,t651⟩ := indexed p r651 40 17 3 12 true env.sys win rfl rfl rfl rfl
  rw [fixed c12 gas] at budget
  obtain ⟨_,key,r654,t652⟩ := copyCell p r652 41 20 ⟨0,653⟩ win rfl
    (immediate p 653 increasedKey (by decide) rfl) rfl 654 rfl
  obtain ⟨a,_,ka,kv,r655,t654⟩ := indirect p r654 41 34 win rfl key rfl rfl
  obtain ⟨b,_,da,dv,r656,t655⟩ := indirect p r655 37 35 win rfl arg rfl rfl
  obtain ⟨_,paid,r657,t656⟩ := copyCell p r656 42 20 ⟨1,40⟩ win rfl budget rfl 657 rfl
  obtain ⟨_,ka',r658,t657⟩ := copyCell p r657 43 20 ⟨1,34⟩ win rfl ka rfl 658 rfl
  obtain ⟨_,_,_,kb,k0,inc,r660,t658⟩ := addCell p r658 44 34 ⟨0,659⟩ win rfl
    (immediate p 659 1 (by decide) rfl) rfl 660 rfl
  rw [stack k0 ka] at inc
  rw [plusOne inc] at kb
  obtain ⟨_,da',r661,t660⟩ := copyCell p r660 45 20 ⟨1,35⟩ win rfl da rfl 661 rfl
  obtain ⟨_,_,_,db,d0,inc',r663,t661⟩ := addCell p r661 46 35 ⟨0,662⟩ win rfl
    (immediate p 662 1 (by decide) rfl) rfl 663 rfl
  rw [stack d0 da] at inc'
  rw [plusOne inc'] at db
  obtain ⟨_,r690,t663⟩ := jumpRel p r663 20 20 27 win rfl (immediate p 664 27 (by decide) rfl) rfl rfl
  obtain ⟨_,kind,r692,t690⟩ := copyCell p r690 47 20 ⟨0,691⟩ win rfl
    (immediate p 691 (ascii "EmitEvent") (by decide) rfl) rfl 692 rfl
  obtain ⟨_,_,e,c14,r693,t692⟩ := indexed p r692 47 17 3 14 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,l,c15,r694,t693⟩ := indexed p r693 42 17 3 15 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,a0,c16,r695,t694⟩ := indexed p r694 43 17 3 16 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,a1,c17,r696,t695⟩ := indexed p r695 44 17 3 17 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,b0,c18,r697,t696⟩ := indexed p r696 45 17 3 18 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,k,b1,c19,r698,t697⟩ := indexed p r697 46 17 3 19 false env.sys win rfl rfl rfl rfl
  rw [stack e kind] at c14
  rw [stack l paid] at c15
  rw [stack a0 ka'] at c16
  rw [stack a1 kb] at c17
  rw [stack b0 da'] at c18
  rw [stack b1 db] at c19
  have keys := Buffer.via (i := 16) c16 c17 (Buffer.singleton kv (by decide)) (by decide)
  have data := Buffer.via (i := 18) c18 c19 (Buffer.singleton dv (fits.trans (by decide))) (show 1 ≤ 4096 by decide)
  exact ⟨⟨c14,c15,keys,data,bound⟩,k,r698,by omega⟩

#print axioms emit
end MeteredCounter.Increase
