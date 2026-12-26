import MeteredCounterPolicyStored
import MeteredCounterPolicyBalance
import MeteredCounterWrite

/-! The callback's second read supplies the starting balance.
The parent attempts a subtraction before any possible write. The
choice between straight and wrapped results is forced by range checks. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

variable {m : Store} {args : Array Felt} {last n g amount old fee fuel : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

theorem readRequest (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 871 45 21))
    (balance : Read m 41 (word fee)) (small : fee < 2^64) :
    BalanceRead m fee key ∧ ∃ k, Walk m last k (reg 881 48 21) ∧ n = k+7 := by
  have p := ctx.program
  obtain ⟨_,dom,r873,t871⟩ := copyCell p run 45 20 ⟨0,872⟩ win rfl
    (immediate p 872 0 (by decide) rfl) rfl 873 rfl
  obtain ⟨_,addr,r875,t873⟩ := copyCell p r873 46 20 ⟨0,874⟩ win rfl
    (immediate p 874 key (by decide) rfl) rfl 875 rfl
  obtain ⟨_,kind,r877,t875⟩ := copyCell p r875 47 20 ⟨0,876⟩ win rfl
    (immediate p 876 (ascii "StorageRead") (by decide) rfl) rfl 877 rfl
  obtain ⟨_,_,k,v17,r878,t877⟩ := indexed p r877 47 17 3 17 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,b,v18,r879,t878⟩ := indexed p r878 41 17 3 18 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,d,v19,r880,t879⟩ := indexed p r879 45 17 3 19 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,z,a,v20,r881,t880⟩ := indexed p r880 46 17 3 20 false env.sys win rfl rfl rfl rfl
  rw [stack k kind] at v17
  rw [stack b balance] at v18
  rw [stack d dom] at v19
  rw [stack a addr] at v20
  exact ⟨⟨v17,v18,v19,v20,small,by decide⟩,z,r881,by omega⟩

private theorem shifted {f : Felt}
    (relation : Felt.ofNat old = f + Felt.ofNat amount)
    (ok : old < 2^128) (fits : amount < 2^128)
    (bound : (f + Felt.ofNat (2^128)).val < 2^128) : old < amount := by
  have cap : 2^128 + 2^128 < feltModulus := by decide
  let lo := f + Felt.ofNat (2^128)
  have add : lo + Felt.ofNat amount = Felt.ofNat old + Felt.ofNat (2^128) := by
    unfold lo
    rw [relation,add_right_comm]
  have lhs : lo.val + amount < feltModulus := by change lo.val < _ at bound; omega
  have rhs : old + 2^128 < feltModulus := by omega
  have h := congrArg Fin.val add
  simp only [Fin.val_add,Felt.ofNat,Nat.mod_eq_of_lt (show old < feltModulus by omega),
    Nat.mod_eq_of_lt (show amount < feltModulus by omega),
    Nat.mod_eq_of_lt (show 2^128 < feltModulus by omega),
    Nat.mod_eq_of_lt lhs,Nat.mod_eq_of_lt rhs] at h
  change lo.val < 2^128 at bound
  omega

private theorem straight {f : Felt}
    (relation : Felt.ofNat old = f + Felt.ofNat amount)
    (ok : old < 2^128) (fits : amount < 2^128) (bound : f.val < 2^128) :
    amount ≤ old ∧ f = Felt.ofNat (old-amount) := by
  have cap : 2^128 + 2^128 < feltModulus := by decide
  have h := congrArg Fin.val relation
  simp only [Fin.val_add,Felt.ofNat,Nat.mod_eq_of_lt (show old < feltModulus by omega),
    Nat.mod_eq_of_lt (show amount < feltModulus by omega),
    Nat.mod_eq_of_lt (show f.val + amount < feltModulus by omega)] at h
  refine ⟨by omega,Fin.ext ?_⟩
  change f.val = (old-amount)%feltModulus
  rw [Nat.mod_eq_of_lt (show old-amount < feltModulus by omega)]
  omega

theorem subtract (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 881 48 21))
    (tag : m.read ⟨3,22⟩ = some (word 0)) (stored : m.read ⟨3,23⟩ = some (word old))
    (ok : old < 2^128) (fits : amount < 2^128) :
    ∃ k, (amount ≤ old ∧ Read m 52 (word (old-amount)) ∧ Walk m last k (reg 917 53 21) ∧ n = k+8) ∨
      (old < amount ∧ Walk m last k (reg 1049 54 21) ∧ n = k+10) := by
  have p := ctx.program
  obtain ⟨_,_,flag,c22,r882,t881⟩ := indexed p run 48 17 3 22 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,r884,t882⟩ := jumpIf p r882 48 20 195 false win rfl
    (immediate p 883 195 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c22 tag,if_pos rfl] at r884
  obtain ⟨_,_,raw,c23,r885,t884⟩ := indexed p r884 49 17 3 23 true env.sys win rfl rfl rfl rfl
  rw [fixed c23 stored] at raw
  obtain ⟨_,_,_,path,t885⟩ := jumpIf p r885 50 20 22 true win rfl
    (immediate p 886 22 (by decide) rfl) rfl rfl rfl
  split at path
  · exact False.elim (Stored.validBranch ⟨p,env.rc,env.back,ctx.checked⟩ path ok raw)
  obtain ⟨_,_,_,_,r908,t907⟩ := relative p path 49 15 2 2 3 false env.rc win rfl rfl rfl rfl
  obtain ⟨_,v,_,destination,diff,eq,r909,t908⟩ := addCell p r908 49 52 ⟨1,18⟩ win rfl env.arg rfl 909 rfl
  rw [stack destination raw] at eq
  obtain ⟨f,rfl⟩ : ∃ f, v = .felt f := by
    cases v with
    | felt f => exact ⟨f,rfl⟩
    | relocatable => obtain ⟨_,_,bad⟩ := eq; contradiction
  have arithmetic : Felt.ofNat old = f + Felt.ofNat amount := Value.felt.inj eq
  obtain ⟨_,_,_,path,t909⟩ := jumpIf p r909 51 20 7 true win rfl
    (immediate p 910 7 (by decide) rfl) rfl rfl rfl
  split at path
  · obtain ⟨_,_,_,value,src,add,r913,t911⟩ := addCell p path 53 52 ⟨0,912⟩ win rfl
      (immediate p 912 (2^128) (by decide) rfl) rfl 913 rfl
    rw [stack src diff] at add
    change _ = Value.felt (f + Felt.ofNat (2^128)) at add
    rw [add] at value
    obtain ⟨_,_,dst,cell,r914,t913⟩ := relative p r913 53 15 2 2 4 false env.rc win rfl rfl rfl rfl
    have smaller := shifted arithmetic ok fits (bounded ctx.checked cell (stack dst value))
    obtain ⟨k,r1049,t914⟩ := jumpRel p r914 20 20 135 win rfl (immediate p 915 135 (by decide) rfl) rfl rfl
    exact ⟨k,.inr ⟨smaller,r1049,by omega⟩⟩
  · obtain ⟨_,k,dst,cell,r917,t916⟩ := relative p path 52 15 2 2 4 false env.rc win rfl rfl rfl rfl
    obtain ⟨le,same⟩ := straight arithmetic ok fits (bounded ctx.checked cell (stack dst diff))
    rw [same] at diff
    exact ⟨k,.inl ⟨le,diff,r917,by omega⟩⟩

theorem write (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 917 53 21)) (total : Read m 52 (word (old-amount)))
    (fits : (old-amount) < 2^128) (gas : m.read ⟨3,21⟩ = some (word (fee-5000))) (bound : fee < 2^64) :
    WriteAt m 24 (fee-5000) key (old-amount) ∧ ∃ k, Walk m last k (reg 929 57 21) ∧ n = k+9 := by
  have p := ctx.program
  obtain ⟨_,_,left,c4,r918,t917⟩ := indexed p run 53 17 3 21 true env.sys win rfl rfl rfl rfl
  rw [fixed c4 gas] at left
  obtain ⟨_,dom,r920,t918⟩ := copyCell p r918 54 20 ⟨0,919⟩ win rfl
    (immediate p 919 0 (by decide) rfl) rfl 920 rfl
  obtain ⟨_,addr,r922,t920⟩ := copyCell p r920 55 20 ⟨0,921⟩ win rfl
    (immediate p 921 key (by decide) rfl) rfl 922 rfl
  obtain ⟨_,kind,r924,t922⟩ := copyCell p r922 56 20 ⟨0,923⟩ win rfl
    (immediate p 923 (ascii "StorageWrite") (by decide) rfl) rfl 924 rfl
  obtain ⟨_,_,kind',v7,r925,t924⟩ := indexed p r924 56 17 3 24 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,gas',v8,r926,t925⟩ := indexed p r925 53 17 3 25 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,dom',v9,r927,t926⟩ := indexed p r926 54 17 3 26 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,addr',v10,r928,t927⟩ := indexed p r927 55 17 3 27 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,k,total',v11,r929,t928⟩ := indexed p r928 52 17 3 28 false env.sys win rfl rfl rfl rfl
  rw [stack kind' kind] at v7
  rw [stack gas' left] at v8
  rw [stack dom' dom] at v9
  rw [stack addr' addr] at v10
  rw [stack total' total] at v11
  exact ⟨⟨v7,v8,v9,v10,v11,(Nat.sub_le ..).trans_lt bound,by decide,fits.trans (by decide)⟩,
    k,r929,by omega⟩


#print axioms readRequest
#print axioms subtract
#print axioms write
end MeteredCounter.Callback
