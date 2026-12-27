import MeteredCounterState

/-! Follow every accepted private trace from entry to the first read.
An adversarial witness can neither skip the withdrawal nor change the
storage key, domain, syscall or gas placed in the journal. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

variable {m : Store} {g last n : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

private theorem charged (ctx : Start m (g+4480)) (run : Walk m last n (reg 0 7 7)) :
    ∃ k, Walk m last k (reg 7 8 7) ∧ n = k+1 := by
  have p := ctx.program
  obtain ⟨_,k,_,tail,len⟩ := jumpIf p run 7 6 7 true win rfl
    (immediate p 1 7 (by decide) rfl) rfl rfl rfl
  split at tail
  · obtain ⟨dst,_,_,rd,left,sum,r4,_⟩ := addCell p tail 8 1 ⟨0,3⟩ win rfl
      (immediate p 3 (2^128-4480) (by decide) rfl) rfl 4 rfl
    rw [stack left ctx.fuel] at sum
    have small : g+4480+(2^128-4480) < feltModulus := by
      have := ctx.bound
      have : 2^64+2^128 < feltModulus := by decide
      omega
    rw [appendWord small sum] at rd
    obtain ⟨a,_,dst',cell,_,_⟩ := indexed p r4 8 0 2 0 false ctx.rc win rfl rfl rfl rfl
    obtain ⟨f,eq,range⟩ := ctx.checked 0 a cell
    have same := Value.felt.inj (eq.symm.trans (stack dst' rd))
    subst f
    change (g+4480+(2^128-4480)) % feltModulus < 2^128 at range
    rw [Nat.mod_eq_of_lt small] at range
    omega
  · exact ⟨k,tail,len⟩

private theorem withdraw {v : Value} (bound : g+4480 < 2^64)
    (sum : ValueSum v (word 4480) (word (g+4480))) : v = word g := by
  cases v with
  | relocatable => obtain ⟨_,_,bad⟩ := sum; contradiction
  | felt f =>
    have small : g+4480 < feltModulus := bound.trans (by decide)
    have add : ValueSum (word g) (word 4480) (.felt (Felt.ofNat g + Felt.ofNat 4480)) := rfl
    have same := Value.felt.inj ((appendWord small add).trans sum)
    exact congrArg Value.felt (add_right_cancel same.symm)

private theorem empty {v : Value} (sum : ValueSum v (ptr 4 0) (ptr 4 0)) : v = word 0 := by
  cases v with
  | relocatable => exact False.elim sum
  | felt f =>
    obtain ⟨a,offset,eq⟩ := sum
    have same : (⟨4,0⟩ : Address) = a := Value.relocatable.inj eq
    subst a
    have length : (0 + f).val = 0 := congrArg Address.offset offset.2.2
    rw [zero_add] at length
    exact congrArg Value.felt (Fin.ext length)

private theorem dispatch (ctx : Start m (g+4480)) (run : Walk m last n (reg 0 7 7)) :
    ∃ k, Read m 8 (word g) ∧ Walk m last k (reg 26 10 7) ∧ n = k+6 := by
  have p := ctx.program
  obtain ⟨_,r7,t0⟩ := charged ctx run
  obtain ⟨_,_,_,a,b,sum,r9,t7⟩ := addCell p r7 1 8 ⟨0,8⟩ win rfl
    (immediate p 8 4480 (by decide) rfl) rfl 9 rfl
  rw [stack a ctx.fuel] at sum
  rw [withdraw ctx.bound sum] at b
  obtain ⟨_,_,_,_,r10,t9⟩ := indexed p r9 8 0 2 0 false ctx.rc win rfl rfl rfl rfl
  obtain ⟨_,_,_,hi,x,dist,r11,t10⟩ := addCell p r10 4 9 ⟨1,3⟩ win rfl ctx.lo rfl 11 rfl
  rw [stack hi ctx.hi] at dist
  rw [empty dist] at x
  obtain ⟨_,_,test,tail,t11⟩ := jumpIf p r11 9 6 4 false win rfl
    (immediate p 12 4 (by decide) rfl) rfl rfl rfl
  rw [stack test x,if_pos rfl] at tail
  obtain ⟨k,next,t13⟩ := jumpRel p tail 6 6 13 win rfl (immediate p 14 13 (by decide) rfl) rfl rfl
  exact ⟨k,b,next,by omega⟩

/-- Exactly thirteen instructions place the four request words in segment
three. The following instruction is the authenticated system-call site. -/
theorem enterRead (ctx : Start m (g+4480)) (run : Walk m last n (reg 0 7 7)) :
    GetterRead m g ∧ ∃ k, Walk m last k (reg 36 13 7) ∧ n = k+13 := by
  have p := ctx.program
  obtain ⟨_,gas,r26,t0⟩ := dispatch ctx run
  obtain ⟨_,domain,r28,t26⟩ := copyCell p r26 10 6 ⟨0,27⟩ win rfl
    (immediate p 27 0 (by decide) rfl) rfl 28 rfl
  obtain ⟨_,address,r30,t28⟩ := copyCell p r28 11 6 ⟨0,29⟩ win rfl
    (immediate p 29 key (by decide) rfl) rfl 30 rfl
  obtain ⟨_,kind,r32,t30⟩ := copyCell p r30 12 6 ⟨0,31⟩ win rfl
    (immediate p 31 (ascii "StorageRead") (by decide) rfl) rfl 32 rfl
  obtain ⟨_,_,ka,v0,r33,t32⟩ := indexed p r32 12 2 3 0 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,ga,v1,r34,t33⟩ := indexed p r33 8 2 3 1 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,da,v2,r35,t34⟩ := indexed p r34 10 2 3 2 false ctx.system win rfl rfl rfl rfl
  obtain ⟨_,k,aa,v3,next,t35⟩ := indexed p r35 11 2 3 3 false ctx.system win rfl rfl rfl rfl
  rw [stack ka kind] at v0
  rw [stack ga gas] at v1
  rw [stack da domain] at v2
  rw [stack aa address] at v3
  exact ⟨⟨v0,v1,v2,v3⟩,k,next,by omega⟩

/-- A successful system read supplies the actual value to the
comparison. A contrary hint cannot describe a checked execution. -/
theorem branch (ctx : Start m (g+4480)) (run : Walk m last n (reg 36 13 7))
    {v : Nat} (tag : m.read ⟨3,5⟩ = some (word 0)) (payload : m.read ⟨3,6⟩ = some (word v))
    (bound : v < 2^128) :
    ∃ k, Read m 14 (word v) ∧ Walk m last k (reg 62 16 7) ∧ n = k+4 := by
  have p := ctx.program
  obtain ⟨_,_,a,t,r37,t36⟩ := indexed p run 13 2 3 5 true ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,flag,tail,t37⟩ := jumpIf p r37 13 6 54 false win rfl
    (immediate p 38 54 (by decide) rfl) rfl rfl rfl
  rw [stack flag a,fixed t tag,if_pos rfl] at tail
  obtain ⟨_,_,value,cell,r40,t39⟩ := indexed p tail 14 2 3 6 true ctx.system win rfl rfl rfl rfl
  rw [fixed cell payload] at value
  obtain ⟨_,k,_,next,t40⟩ := jumpIf p r40 15 6 22 true win rfl
    (immediate p 41 22 (by decide) rfl) rfl rfl rfl
  split at next
  · exact False.elim (falseNegative p ctx.rc ctx.returnPc ctx.checked next bound value)
  · exact ⟨k,value,next,by omega⟩

#print axioms enterRead
#print axioms branch
end MeteredCounter
