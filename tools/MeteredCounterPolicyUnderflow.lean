import MeteredCounterPolicyEdge

/-! The stock subtraction panic is a call to a constant-message
allocator with a backwards CALL. Both normal returns are forced. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192
variable {m : Store} {args : Array Felt} {last n g amount fuel fee : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

def underflowWord := ascii "u128_sub Overflow"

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
    (run : Walk m last n (reg 1049 54 21)) :
    ∃ a k, Read m 72 (.relocatable a) ∧ Read m 73 (ptr a.segment (a.offset+1)) ∧
      m.read a = some (word underflowWord) ∧ Walk m last k (reg 1053 74 21) ∧ n = k+10 := by
  obtain ⟨_,r1051,t1049⟩ := reserveSlots p run 20 20 12 win rfl
    (immediate p 1050 12 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,s1,t1,r1157,t1051⟩ := callRel p r1051 106 win rfl
    (immediate p 1052 106 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,msg,r1159,t1157⟩ := copyCell p r1157 68 67 ⟨0,1158⟩ win rfl
    (immediate p 1158 underflowWord (by decide) rfl) rfl 1159 rfl
  obtain ⟨_,s2,t2,r1145,t1159⟩ := callTo p r1159 (feltModulus-14) 1145 win rfl
    (immediate p 1160 (feltModulus-14) (by decide) rfl) rfl rfl rfl
  obtain ⟨_,r1147,t1145⟩ := reserve p r1145 70 70 win rfl
    (immediate p 1146 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨a,_,alloc,value,r1148,t1147⟩ := indirect p r1147 68 71 win rfl msg rfl rfl
  obtain ⟨_,start,r1149,t1148⟩ := copyCell p r1148 72 70 ⟨1,71⟩ win rfl alloc rfl 1149 rfl
  obtain ⟨_,_,_,finish,ptrCell,step,r1151,t1149⟩ := addCell p r1149 73 71 ⟨0,1150⟩ win rfl
    (immediate p 1150 1 (by decide) rfl) rfl 1151 rfl
  rw [stack ptrCell alloc] at step
  rw [plusOne step] at finish
  obtain ⟨_,r1161,t1151⟩ := ret p r1151 69 70 win rfl 68 ⟨0,1161⟩ s2 t2 rfl
  obtain ⟨k,r1053,t1161⟩ := ret p r1161 66 67 win rfl 21 ⟨0,1053⟩ s1 t1 rfl
  exact ⟨a,k,start,finish,value,r1053,by omega⟩

theorem underflow (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 1049 54 21))
    (gas : m.read ⟨3,21⟩ = some (word fee)) :
    n = 25 ∧ Returned m last 7 fee 24 ⟨true,[underflowWord]⟩ := by
  have p := ctx.program
  obtain ⟨a,_,lo,hi,data,r1053,len⟩ := allocate p run
  obtain ⟨_,_,_,rc,x,add,r1055,t1053⟩ := addCell p r1053 74 15 ⟨0,1054⟩ win rfl
    (immediate p 1054 5 (by decide) rfl) rfl 1055 rfl
  rw [stack x env.rc] at add
  obtain ⟨_,off,rfl⟩ := add
  rw [← off.2.2] at rc
  obtain ⟨_,_,left,c4,r1056,t1055⟩ := indexed p r1055 75 17 3 21 true env.sys win rfl rfl rfl rfl
  rw [fixed c4 gas] at left
  obtain ⟨_,_,_,sys,u,inc,r1058,t1056⟩ := addCell p r1056 76 17 ⟨0,1057⟩ win rfl
    (immediate p 1057 24 (by decide) rfl) rfl 1058 rfl
  rw [stack u env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨_,panic,r1060,t1058⟩ := copyCell p r1058 77 20 ⟨0,1059⟩ win rfl
    (immediate p 1059 1 (by decide) rfl) rfl 1060 rfl
  obtain ⟨_,start,r1061,t1060⟩ := copyCell p r1060 78 20 ⟨1,72⟩ win rfl lo rfl 1061 rfl
  obtain ⟨_,finish,r1062,t1061⟩ := copyCell p r1061 79 20 ⟨1,73⟩ win rfl hi rfl 1062 rfl
  obtain ⟨_,outer,t1062⟩ := ret p r1062 19 20 win rfl 7 ⟨0,293⟩ env.frame env.back rfl
  obtain ⟨k,cells⟩ := Update.panicked (u := .decrease) (count := 7)
    (left := fee) (stop := 24) (vs := [underflowWord])
    ctx outer ⟨rc,left,sys,panic,a,_,start,finish,Buffer.singleton data (by decide)⟩
  exact ⟨by omega,cells⟩


#print axioms underflow
end MeteredCounter.Callback
