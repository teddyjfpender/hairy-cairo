import MeteredCounterUpdateReturn
import MeteredCounterAddressPath
import MeteredCounterMiss

/-! On the original decrease path the callee is read from the owner
slot. Neither the address nor the empty calldata span can be changed by
a private witness. The checked missing-call response reaches the wrapper. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Decrease
set_option maxRecDepth 8192
variable {m : Store} {args : Array Felt}
variable {last n g amount fuel target : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

theorem call (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 797 26 21)) (stored : Read m 25 (word target))
    (valid : target < 2^251) (gas : m.read ⟨3,4⟩ = some (word (g-5000)))
    (bound : g < 2^64) :
    CallAt m (g-5000) target ∧ ∃ k, Walk m last k (reg 832 35 21) ∧ n = k+17 := by
  have p := ctx.program
  have test : AddressTest.Site.storage.Env m := ⟨p,env.rc,ctx.checked⟩
  obtain ⟨_,r819,t797⟩ := AddressTest.proceed test run valid stored
  obtain ⟨_,r821,t819⟩ := reserve p r819 20 20 win rfl (immediate p 820 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,_,left,c4,r822,t821⟩ := indexed p r821 32 17 3 4 true env.sys win rfl rfl rfl rfl
  rw [fixed c4 gas] at left
  obtain ⟨_,selector,r824,t822⟩ := copyCell p r822 33 20 ⟨0,823⟩ win rfl
    (immediate p 823 delegatedSelector (by decide) rfl) rfl 824 rfl
  obtain ⟨_,kind,r826,t824⟩ := copyCell p r824 34 20 ⟨0,825⟩ win rfl
    (immediate p 825 (ascii "CallContract") (by decide) rfl) rfl 826 rfl
  obtain ⟨_,_,k,v7,r827,t826⟩ := indexed p r826 34 17 3 7 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,l,v8,r828,t827⟩ := indexed p r827 32 17 3 8 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,a,v9,r829,t828⟩ := indexed p r828 25 17 3 9 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,s,v10,r830,t829⟩ := indexed p r829 33 17 3 10 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,x,v11,r831,t830⟩ := indexed p r830 31 17 3 11 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,j,y,v12,r832,t831⟩ := indexed p r831 31 17 3 12 false env.sys win rfl rfl rfl rfl
  rw [stack k kind] at v7
  rw [stack l left] at v8
  rw [stack a stored] at v9
  rw [stack s selector] at v10
  rw [stack x y] at v11
  exact ⟨⟨v7,v8,v9,v10,v11.trans v12.symm,(Nat.sub_le ..).trans_lt bound,valid⟩,j,r832,by omega⟩

theorem reply (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 832 35 21))
    (gas : m.read ⟨3,13⟩ = some (word (missingLeft (g-5000))))
    (tag : m.read ⟨3,14⟩ = some (word 1))
    {a b : Address} (lo : m.read ⟨3,15⟩ = some (.relocatable a))
    (hi : m.read ⟨3,16⟩ = some (.relocatable b))
    (data : Buffer m a b (missingWords (g-5000))) :
    n = 18 ∧ Returned m last 5 (missingLeft (g-5000)) 17 ⟨true,missingWords (g-5000)⟩ := by
  have p := ctx.program
  obtain ⟨_,_,flag,c14,r833,t832⟩ := indexed p run 35 17 3 14 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,tail,t833⟩ := jumpIf p r833 35 20 270 false win rfl
    (immediate p 834 270 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c14 tag,if_neg (by decide)] at tail
  obtain ⟨_,r1105,t1103⟩ := reserveSlots p tail 20 20 38 win rfl
    (immediate p 1104 38 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,_,_,rc,x,add,r1107,t1105⟩ := addCell p r1105 74 15 ⟨0,1106⟩ win rfl
    (immediate p 1106 3 (by decide) rfl) rfl 1107 rfl
  rw [stack x env.rc] at add
  obtain ⟨_,off,rfl⟩ := add
  rw [← off.2.2] at rc
  obtain ⟨_,_,left,c13,r1108,t1107⟩ := indexed p r1107 75 17 3 13 true env.sys win rfl rfl rfl rfl
  rw [fixed c13 gas] at left
  obtain ⟨_,_,_,sys,u,inc,r1110,t1108⟩ := addCell p r1108 76 17 ⟨0,1109⟩ win rfl
    (immediate p 1109 17 (by decide) rfl) rfl 1110 rfl
  rw [stack u env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨_,panic,r1112,t1110⟩ := copyCell p r1110 77 20 ⟨0,1111⟩ win rfl
    (immediate p 1111 1 (by decide) rfl) rfl 1112 rfl
  obtain ⟨_,_,start,c15,r1113,t1112⟩ := indexed p r1112 78 17 3 15 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,finish,c16,r1114,t1113⟩ := indexed p r1113 79 17 3 16 true env.sys win rfl rfl rfl rfl
  rw [fixed c15 lo] at start
  rw [fixed c16 hi] at finish
  obtain ⟨_,outer,t1114⟩ := ret p r1114 19 20 win rfl 7 ⟨0,293⟩ env.frame env.back rfl
  obtain ⟨len,cells⟩ := Update.panicked (u := .decrease) (count := 5)
    (left := missingLeft (g-5000)) (stop := 17) (vs := missingWords (g-5000))
    ctx outer ⟨rc,left,sys,panic,a,b,start,finish,data⟩
  exact ⟨by omega,cells⟩

#print axioms call
#print axioms reply
end MeteredCounter.Decrease
