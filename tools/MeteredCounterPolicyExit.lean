import MeteredCounterPolicyReply

/-! The deny and ordinary transfer paths both return an empty success
span. Their gas refunds, range stops and system stops differ. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192
variable {m : Store} {args : Array Felt} {last n g amount fuel left : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))


private theorem finish (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 1018 77 21)) {count stop : Nat}
    (rc : Read m 74 (ptr 2 count)) (paid : Read m 75 (word left)) (sys : Read m 76 (ptr 3 stop))
    {a : Address} (output : Read m (last-2) (.relocatable a)) :
    n = 13 ∧ Returned m last count left stop ⟨false,[]⟩ := by
  have p := ctx.program
  obtain ⟨_,ok,r1020,t1018⟩ := copyCell p run 77 20 ⟨0,1019⟩ win rfl
    (immediate p 1019 0 (by decide) rfl) rfl 1020 rfl
  obtain ⟨_,_,r1022,t1020⟩ := copyCell p r1020 78 20 ⟨0,1021⟩ win rfl
    (immediate p 1021 0 (by decide) rfl) rfl 1022 rfl
  obtain ⟨_,_,r1024,t1022⟩ := copyCell p r1022 79 20 ⟨0,1023⟩ win rfl
    (immediate p 1023 0 (by decide) rfl) rfl 1024 rfl
  obtain ⟨_,r293,t1024⟩ := ret p r1024 19 20 win rfl 7 ⟨0,293⟩ env.frame env.back rfl
  obtain ⟨_,_,returned,r295,t293⟩ := jumpIf p r293 77 6 12 false win rfl
    (immediate p 294 12 (by decide) rfl) rfl rfl rfl
  rw [stack returned ok,if_pos rfl] at r295
  obtain ⟨_,r297,t295⟩ := reserve p r295 6 6 win rfl (immediate p 296 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,rc',r298,t297⟩ := copyCell p r297 81 6 ⟨1,74⟩ win rfl rc rfl 298 rfl
  obtain ⟨_,left',r299,t298⟩ := copyCell p r298 82 6 ⟨1,75⟩ win rfl paid rfl 299 rfl
  obtain ⟨_,sys',r300,t299⟩ := copyCell p r299 83 6 ⟨1,76⟩ win rfl sys rfl 300 rfl
  obtain ⟨_,ok',r302,t300⟩ := copyCell p r300 84 6 ⟨0,301⟩ win rfl
    (immediate p 301 0 (by decide) rfl) rfl 302 rfl
  obtain ⟨_,_,v,_,lo,_,cell,eq,r303,t302⟩ := assign p r302 85 6 (.cell ⟨1,80⟩)
    false win rfl rfl 303 rfl
  change Read m 80 v at cell
  obtain ⟨_,hi,r304,t303⟩ := copyCell p r303 86 6 ⟨1,80⟩ win rfl cell rfl 304 rfl
  obtain ⟨_,done,t304⟩ := ret p r304 5 6 win rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨stop,len⟩ := finishWalk done
  subst last
  have same : v = .relocatable a := Eq.trans eq (stack lo output)
  rw [same] at hi
  exact ⟨by omega,rc',left',sys',ok',a,a,output,hi,Buffer.empty m a⟩


theorem denied (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 861 45 21)) (balance : Read m 41 (word left))
    (small : left+35060 < feltModulus)
    {a : Address} (output : Read m (last-2) (.relocatable a)) :
    n = 18 ∧ Returned m last 5 (left+35060) 17 ⟨false,[]⟩ := by
  have p := ctx.program
  obtain ⟨_,r863,t861⟩ := reserveSlots p run 20 20 29 win rfl
    (immediate p 862 29 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,_,_,rc,x,add,r865,t863⟩ := addCell p r863 74 15 ⟨0,864⟩ win rfl
    (immediate p 864 3 (by decide) rfl) rfl 865 rfl
  rw [stack x env.rc] at add
  obtain ⟨_,off,rfl⟩ := add
  rw [← off.2.2] at rc
  obtain ⟨_,_,_,paid,y,plus,r867,t865⟩ := addCell p r865 75 41 ⟨0,866⟩ win rfl
    (immediate p 866 35060 (by decide) rfl) rfl 867 rfl
  rw [stack y balance] at plus
  rw [appendWord small plus] at paid
  obtain ⟨_,_,_,sys,u,inc,r869,t867⟩ := addCell p r867 76 17 ⟨0,868⟩ win rfl
    (immediate p 868 17 (by decide) rfl) rfl 869 rfl
  rw [stack u env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨_,r1018,t869⟩ := jumpRel p r869 20 20 149 win rfl (immediate p 870 149 (by decide) rfl) rfl rfl
  obtain ⟨len,cells⟩ := finish (count := 5) ctx env r1018 rc paid sys output
  exact ⟨by omega,cells⟩

theorem committed (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 1008 72 21)) (gas : m.read ⟨3,37⟩ = some (word left))
    (tag : m.read ⟨3,38⟩ = some (word 0)) (bound : left+10 < feltModulus)
    {a : Address} (output : Read m (last-2) (.relocatable a)) :
    n = 19 ∧ Returned m last 7 (left+10) 39 ⟨false,[]⟩ := by
  have p := ctx.program
  obtain ⟨_,_,flag,c21,r1009,t1008⟩ := indexed p run 72 17 3 38 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,tail,t1009⟩ := jumpIf p r1009 72 20 16 false win rfl
    (immediate p 1010 16 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c21 tag,if_pos rfl] at tail
  obtain ⟨_,_,raw,c20,r1012,t1011⟩ := indexed p tail 73 17 3 37 true env.sys win rfl rfl rfl rfl
  rw [fixed c20 gas] at raw
  obtain ⟨_,_,_,rc,x,add,r1014,t1012⟩ := addCell p r1012 74 15 ⟨0,1013⟩ win rfl
    (immediate p 1013 5 (by decide) rfl) rfl 1014 rfl
  rw [stack x env.rc] at add
  obtain ⟨_,off,rfl⟩ := add
  rw [← off.2.2] at rc
  obtain ⟨_,_,_,refunded,y,plus,r1016,t1014⟩ := addCell p r1014 75 73 ⟨0,1015⟩ win rfl
    (immediate p 1015 10 (by decide) rfl) rfl 1016 rfl
  rw [stack y raw] at plus
  rw [appendWord bound plus] at refunded
  obtain ⟨_,_,_,sys,u,inc,r1018,t1016⟩ := addCell p r1016 76 17 ⟨0,1017⟩ win rfl
    (immediate p 1017 39 (by decide) rfl) rfl 1018 rfl
  rw [stack u env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨len,cells⟩ := finish (count := 7) ctx env r1018 rc refunded sys output
  exact ⟨by omega,cells⟩

#print axioms denied
#print axioms committed
end MeteredCounter.Callback
