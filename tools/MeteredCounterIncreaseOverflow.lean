import MeteredCounterUpdateReturn

/-! Recover the exact original overflow panic. PC 1154 calls the ordinary
one-felt allocator via a negative relative target. The allocator pointer is
arbitrary, but its content and the returned length are forced. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {m : Store} {args : Array Felt} {last n g amount fuel : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

def overflowWord := ascii "u128_add Overflow"

-- The same CALL rule as MeteredTrace.callRel with the target specified
-- after field addition, which is necessary for the backward edge.
private theorem callTo {code : Array Felt} {pc ap fp : Nat} (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (v dest : Nat) (window : Window code pc ap fp ap (ap+1))
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (value : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode code pc) .op1 .call .apPlus2 .add2 .jumpRel)
    (size : (opcode code pc).size = 2)
    (jump : (Fin.ofNat feltModulus pc + Felt.ofNat v).val = dest) :
    ∃ k, Read m ap (ptr 1 fp) ∧ Read m (ap+1) (ptr 0 (pc+2)) ∧
      Walk m last k (reg dest (ap+2) (ap+2)) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run ap (ap+1) window
  have rightEq : right = word v := fixed (reads whereFrom atRight ry) value
  subst right
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  obtain ⟨ret,advance,rfl,rfl⟩ := ha
  obtain ⟨u,eq,off⟩ := hpc
  have same : Felt.ofNat v = u := Value.felt.inj (Option.some.inj (hr.symm.trans eq))
  subst u
  have hp : p = ⟨0,dest⟩ := by rw [← jump]; exact off.2.2.symm
  have ra : ret = ⟨0,pc+2⟩ := by rw [← size]; exact advance.2.2.symm
  rw [hp,hb.1,hf.1] at tail
  rw [ra] at rl
  exact ⟨k,rd,rl,tail,len⟩

private theorem allocate (p : Program m (image contract))
    (run : Walk m last n (reg 739 30 21)) :
    ∃ a k, Read m 48 (.relocatable a) ∧ Read m 49 (ptr a.segment (a.offset+1)) ∧
      m.read a = some (word overflowWord) ∧ Walk m last k (reg 743 50 21) ∧ n = k+10 := by
  obtain ⟨_,r741,t739⟩ := reserveSlots p run 20 20 12 win rfl
    (immediate p 740 12 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,s1,t1,r1152,t741⟩ := callRel p r741 411 win rfl
    (immediate p 742 411 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,msg,r1154,t1152⟩ := copyCell p r1152 44 43 ⟨0,1153⟩ win rfl
    (immediate p 1153 overflowWord (by decide) rfl) rfl 1154 rfl
  obtain ⟨_,s2,t2,r1145,t1154⟩ := callTo p r1154 (feltModulus-9) 1145 win rfl
    (immediate p 1155 (feltModulus-9) (by decide) rfl) rfl rfl rfl
  obtain ⟨_,r1147,t1145⟩ := reserve p r1145 46 46 win rfl
    (immediate p 1146 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨a,_,alloc,value,r1148,t1147⟩ := indirect p r1147 44 47 win rfl msg rfl rfl
  obtain ⟨_,start,r1149,t1148⟩ := copyCell p r1148 48 46 ⟨1,47⟩ win rfl alloc rfl 1149 rfl
  obtain ⟨_,_,_,finish,ptrCell,step,r1151,t1149⟩ := addCell p r1149 49 47 ⟨0,1150⟩ win rfl
    (immediate p 1150 1 (by decide) rfl) rfl 1151 rfl
  rw [stack ptrCell alloc] at step
  rw [plusOne step] at finish
  obtain ⟨_,r1156,t1151⟩ := ret p r1151 45 46 win rfl 44 ⟨0,1156⟩ s2 t2 rfl
  obtain ⟨k,r743,t1156⟩ := ret p r1156 42 43 win rfl 21 ⟨0,743⟩ s1 t1 rfl
  exact ⟨a,k,start,finish,value,r743,by omega⟩

theorem overflow (ctx : Entered m args fuel) (env : Update.Locals .increase m g amount)
    (run : Walk m last n (reg 739 30 21))
    (gas : m.read ⟨3,4⟩ = some (word (g-5000))) :
    n = 25 ∧ Returned m last 4 (g-5000) 7 ⟨true,[overflowWord]⟩ := by
  have p := ctx.program
  obtain ⟨a,_,lo,hi,data,r743,len⟩ := allocate p run
  obtain ⟨_,_,_,rc,x,add,r745,t743⟩ := addCell p r743 50 15 ⟨0,744⟩ win rfl
    (immediate p 744 2 (by decide) rfl) rfl 745 rfl
  rw [stack x env.rc] at add
  obtain ⟨_,off,rfl⟩ := add
  rw [← off.2.2] at rc
  obtain ⟨_,_,left,c4,r746,t745⟩ := indexed p r745 51 17 3 4 true env.sys win rfl rfl rfl rfl
  rw [fixed c4 gas] at left
  obtain ⟨_,_,_,sys,u,inc,r748,t746⟩ := addCell p r746 52 17 ⟨0,747⟩ win rfl
    (immediate p 747 7 (by decide) rfl) rfl 748 rfl
  rw [stack u env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨_,panic,r750,t748⟩ := copyCell p r748 53 20 ⟨0,749⟩ win rfl
    (immediate p 749 1 (by decide) rfl) rfl 750 rfl
  obtain ⟨_,start,r751,t750⟩ := copyCell p r750 54 20 ⟨1,48⟩ win rfl lo rfl 751 rfl
  obtain ⟨_,finish,r752,t751⟩ := copyCell p r751 55 20 ⟨1,49⟩ win rfl hi rfl 752 rfl
  obtain ⟨_,outer,t752⟩ := ret p r752 19 20 win rfl 7 ⟨0,177⟩ env.frame env.back rfl
  obtain ⟨k,cells⟩ := Update.panicked (u := .increase) (count := 4)
    (left := g-5000) (stop := 7) (vs := [overflowWord])
    ctx outer ⟨rc,left,sys,panic,a,_,start,finish,Buffer.singleton data (by decide)⟩
  exact ⟨by omega,cells⟩

#print axioms overflow
end MeteredCounter.Increase
