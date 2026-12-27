import MeteredCounterUpdateReturn
import MeteredCounterWrite

/-! Original u128 addition in increase_counter. The stored value is
decoded again by CASM. The sum cannot wrap the field, and either private
choice of the overflow hint must satisfy its own range checks. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192

variable {m : Store} {args : Array Felt} {last n g amount stored fuel : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))
local notation "sum" => stored+amount

private theorem wrapped (ctx : Entered m args fuel) (env : Update.Locals .increase m g amount)
    (run : Walk m last n (reg 601 29 21))
    (total : Read m 28 (word (sum))) (small : (sum) < feltModulus) :
    2^128 ≤ (sum) ∧ ∃ k, Walk m last k (reg 739 30 21) ∧ n = k+3 := by
  have p := ctx.program
  obtain ⟨_,_,_,dst,low,add,r603,t601⟩ := addCell p run 28 29 ⟨0,602⟩ win rfl
    (immediate p 602 (2^128) (by decide) rfl) rfl 603 rfl
  obtain ⟨v,_,checked,cell,r604,t603⟩ := relative p r603 29 15 2 2 1 false env.rc win rfl rfl rfl rfl
  obtain ⟨f,kind,bound⟩ := ctx.checked 3 v cell
  have same : v = word f.val := kind.trans (congrArg Value.felt (Fin.ext (Nat.mod_eq_of_lt f.isLt).symm))
  rw [stack dst total,stack low checked,same] at add
  have room : f.val + 2^128 < feltModulus := by
    have : 2^128 + 2^128 < feltModulus := by decide
    omega
  have eq := val small room (appendWord room add)
  obtain ⟨k,r739,t604⟩ := jumpRel p r604 20 20 135 win rfl
    (immediate p 605 135 (by decide) rfl) rfl rfl
  exact ⟨by omega,k,r739,by omega⟩

theorem add (ctx : Entered m args fuel) (env : Update.Locals .increase m g amount)
    (run : Walk m last n (reg 575 26 21)) (old : Read m 25 (word stored))
    (fits : amount < 2^128) (valid : stored < 2^128) :
    Read m 28 (word (sum)) ∧ ∃ k,
      ((sum) < 2^128 ∧ Walk m last k (reg 607 29 21) ∧ n = k+5) ∨
      (2^128 ≤ (sum) ∧ Walk m last k (reg 739 30 21) ∧ n = k+7) := by
  have p := ctx.program
  have storedEnv : U128.Site.stored.Env m := ⟨p,env.rc,env.back,ctx.checked⟩
  obtain ⟨_,_,_,tail,t575⟩ := jumpIf p run 26 20 22 true win rfl
    (immediate p 576 22 (by decide) rfl) rfl rfl rfl
  split at tail
  · exact False.elim (U128.validBranch storedEnv tail valid old)
  obtain ⟨_,_,_,_,r598,t597⟩ := relative p tail 25 15 2 2 0 false env.rc win rfl rfl rfl rfl
  obtain ⟨_,_,_,total,x,eq,r599,t598⟩ := addCell p r598 28 25 ⟨1,18⟩ win rfl env.arg rfl 599 rfl
  rw [stack x old] at eq
  have small : (sum) < feltModulus := by
    have : 2^128 + 2^128 < feltModulus := by decide
    omega
  rw [appendWord small eq] at total
  obtain ⟨_,_,_,path,t599⟩ := jumpIf p r599 27 20 7 true win rfl
    (immediate p 600 7 (by decide) rfl) rfl rfl rfl
  refine ⟨total,?_⟩
  split at path
  · obtain ⟨overflow,k,r739,len⟩ := wrapped ctx env path total small
    exact ⟨k,.inr ⟨overflow,r739,by omega⟩⟩
  · obtain ⟨_,k,checked,cell,r607,t606⟩ := relative p path 28 15 2 2 1 false env.rc win rfl rfl rfl rfl
    have bound := bounded ctx.checked cell (stack checked total)
    change (sum) % feltModulus < 2^128 at bound
    rw [Nat.mod_eq_of_lt small] at bound
    exact ⟨k,.inl ⟨bound,r607,by omega⟩⟩

theorem write (ctx : Entered m args fuel) (env : Update.Locals .increase m g amount)
    (run : Walk m last n (reg 607 29 21)) (total : Read m 28 (word (sum)))
    (fits : (sum) < 2^128) (gas : m.read ⟨3,4⟩ = some (word (g-5000))) (bound : g < 2^64) :
    WriteAt m 7 (g-5000) key (sum) ∧ ∃ k, Walk m last k (reg 619 33 21) ∧ n = k+9 := by
  have p := ctx.program
  obtain ⟨_,_,left,c4,r608,t607⟩ := indexed p run 29 17 3 4 true env.sys win rfl rfl rfl rfl
  rw [fixed c4 gas] at left
  obtain ⟨_,dom,r610,t608⟩ := copyCell p r608 30 20 ⟨0,609⟩ win rfl
    (immediate p 609 0 (by decide) rfl) rfl 610 rfl
  obtain ⟨_,addr,r612,t610⟩ := copyCell p r610 31 20 ⟨0,611⟩ win rfl
    (immediate p 611 key (by decide) rfl) rfl 612 rfl
  obtain ⟨_,kind,r614,t612⟩ := copyCell p r612 32 20 ⟨0,613⟩ win rfl
    (immediate p 613 (ascii "StorageWrite") (by decide) rfl) rfl 614 rfl
  obtain ⟨_,_,kind',v7,r615,t614⟩ := indexed p r614 32 17 3 7 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,gas',v8,r616,t615⟩ := indexed p r615 29 17 3 8 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,dom',v9,r617,t616⟩ := indexed p r616 30 17 3 9 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,addr',v10,r618,t617⟩ := indexed p r617 31 17 3 10 false env.sys win rfl rfl rfl rfl
  obtain ⟨_,k,total',v11,r619,t618⟩ := indexed p r618 28 17 3 11 false env.sys win rfl rfl rfl rfl
  rw [stack kind' kind] at v7
  rw [stack gas' left] at v8
  rw [stack dom' dom] at v9
  rw [stack addr' addr] at v10
  rw [stack total' total] at v11
  exact ⟨⟨v7,v8,v9,v10,v11,(Nat.sub_le ..).trans_lt bound,by decide,fits.trans (by decide)⟩,
    k,r619,by omega⟩

#print axioms add
#print axioms write
end MeteredCounter.Increase
