import MeteredCounterUpdateReturn

/-! On a successful emission, the inner code refunds ten gas units
before the public entry wrapper returns its exact empty payload. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {m : Store} {args : Array Felt} {last n g amount fuel left : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

theorem committed (ctx : Entered m args fuel) (env : Update.Locals .increase m g amount)
    (run : Walk m last n (reg 698 48 21)) (gas : m.read ⟨3,20⟩ = some (word left))
    (tag : m.read ⟨3,21⟩ = some (word 0)) (bound : left+10 < feltModulus)
    {a : Address} (output : Read m (last-2) (.relocatable a)) :
    n = 19 ∧ Returned m last 4 (left+10) 22 ⟨false,[]⟩ := by
  have p := ctx.program
  obtain ⟨_,_,flag,c21,r699,t698⟩ := indexed p run 48 17 3 21 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,tail,t699⟩ := jumpIf p r699 48 20 16 false win rfl
    (immediate p 700 16 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c21 tag,if_pos rfl] at tail
  obtain ⟨_,_,raw,c20,r702,t701⟩ := indexed p tail 49 17 3 20 true env.sys win rfl rfl rfl rfl
  rw [fixed c20 gas] at raw
  obtain ⟨_,_,_,rc,x,add,r704,t702⟩ := addCell p r702 50 15 ⟨0,703⟩ win rfl
    (immediate p 703 2 (by decide) rfl) rfl 704 rfl
  rw [stack x env.rc] at add
  obtain ⟨_,off,rfl⟩ := add
  rw [← off.2.2] at rc
  obtain ⟨_,_,_,refunded,y,plus,r706,t704⟩ := addCell p r704 51 49 ⟨0,705⟩ win rfl
    (immediate p 705 10 (by decide) rfl) rfl 706 rfl
  rw [stack y raw] at plus
  rw [appendWord bound plus] at refunded
  obtain ⟨_,_,_,sys,u,inc,r708,t706⟩ := addCell p r706 52 17 ⟨0,707⟩ win rfl
    (immediate p 707 22 (by decide) rfl) rfl 708 rfl
  rw [stack u env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨_,ok,r710,t708⟩ := copyCell p r708 53 20 ⟨0,709⟩ win rfl
    (immediate p 709 0 (by decide) rfl) rfl 710 rfl
  obtain ⟨_,_,r712,t710⟩ := copyCell p r710 54 20 ⟨0,711⟩ win rfl
    (immediate p 711 0 (by decide) rfl) rfl 712 rfl
  obtain ⟨_,_,r714,t712⟩ := copyCell p r712 55 20 ⟨0,713⟩ win rfl
    (immediate p 713 0 (by decide) rfl) rfl 714 rfl
  obtain ⟨_,r177,t714⟩ := ret p r714 19 20 win rfl 7 ⟨0,177⟩ env.frame env.back rfl
  obtain ⟨_,_,returned,r179,t177⟩ := jumpIf p r177 53 6 12 false win rfl
    (immediate p 178 12 (by decide) rfl) rfl rfl rfl
  rw [stack returned ok,if_pos rfl] at r179
  obtain ⟨_,r181,t179⟩ := reserve p r179 6 6 win rfl (immediate p 180 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,rc',r182,t181⟩ := copyCell p r181 57 6 ⟨1,50⟩ win rfl rc rfl 182 rfl
  obtain ⟨_,left',r183,t182⟩ := copyCell p r182 58 6 ⟨1,51⟩ win rfl refunded rfl 183 rfl
  obtain ⟨_,sys',r184,t183⟩ := copyCell p r183 59 6 ⟨1,52⟩ win rfl sys rfl 184 rfl
  obtain ⟨_,ok',r186,t184⟩ := copyCell p r184 60 6 ⟨0,185⟩ win rfl
    (immediate p 185 0 (by decide) rfl) rfl 186 rfl
  obtain ⟨_,_,v,_,lo,_,cell,eq,r187,t186⟩ := assign p r186 61 6 (.cell ⟨1,56⟩)
    false win rfl rfl 187 rfl
  change Read m 56 v at cell
  obtain ⟨_,hi,r188,t187⟩ := copyCell p r187 62 6 ⟨1,56⟩ win rfl cell rfl 188 rfl
  obtain ⟨_,done,t188⟩ := ret p r188 5 6 win rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨stop,len⟩ := finishWalk done
  subst last
  have same : v = .relocatable a := Eq.trans eq (stack lo output)
  rw [same] at hi
  exact ⟨by omega,rc',left',sys',ok',a,a,output,hi,Buffer.empty m a⟩

#print axioms committed
end MeteredCounter.Increase
