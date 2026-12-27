import MeteredCounterPolicyEdge

/-! A checked one-word result is decoded by address arithmetic in the
parent. The returned pointer pair can refer to any segment permitted
by the checked host. A nonzero felt is not a proof of a boolean. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

variable {m : Store} {args : Array Felt} {last n g amount fuel left : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

private theorem distance {x : Value} {a b : Address} {v : Nat}
    (data : Buffer m a b [v]) (sum : ValueSum x (.relocatable a) (.relocatable b)) :
    x = word 1 := by
  cases x with
  | relocatable => exact False.elim sum
  | felt f =>
    obtain ⟨t,offset,eq⟩ := sum
    have same : b = t := Value.relocatable.inj eq
    subst t
    have observed : (Felt.ofNat a.offset + f).val = b.offset := congrArg Address.offset offset.2.2
    have bound : a.offset < 2^64 := offset.1.2.2
    have small : a.offset+1 < feltModulus := by
      have : 2^64 < feltModulus := by decide
      omega
    have wanted : (Felt.ofNat a.offset + Felt.ofNat 1).val = a.offset+1 := by
      simp only [Felt.ofNat,Fin.val_add,
        Nat.mod_eq_of_lt (show a.offset < feltModulus by omega),
        Nat.mod_eq_of_lt (show 1 < feltModulus by decide),Nat.mod_eq_of_lt small]
    have one : a.offset+1 = b.offset := data.size
    exact congrArg Value.felt (add_left_cancel (Fin.ext (observed.trans (wanted.trans one).symm)))

theorem deserialize (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 832 35 21)) (tag : m.read ⟨3,14⟩ = some (word 0))
    {a b : Address} {v : Nat}
    (lo : m.read ⟨3,15⟩ = some (.relocatable a))
    (hi : m.read ⟨3,16⟩ = some (.relocatable b)) (payload : Buffer m a b [v]) :
    Read m 39 (word v) ∧ ∃ k, Walk m last k (reg 843 40 21) ∧ n = k+7 := by
  have p := ctx.program
  obtain ⟨_,_,flag,c14,r833,t832⟩ := indexed p run 35 17 3 14 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,tail,t833⟩ := jumpIf p r833 35 20 270 false win rfl
    (immediate p 834 270 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c14 tag,if_pos rfl] at tail
  obtain ⟨_,_,first,c15,r836,t835⟩ := indexed p tail 36 17 3 15 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,stop,c16,r837,t836⟩ := indexed p r836 37 17 3 16 true env.sys win rfl rfl rfl rfl
  rw [fixed c15 lo] at first
  rw [fixed c16 hi] at stop
  obtain ⟨_,_,_,dst,x,sum,r838,t837⟩ := addCell p r837 37 38 ⟨1,36⟩ win rfl first rfl 838 rfl
  rw [stack dst stop] at sum
  rw [distance payload sum] at x
  obtain ⟨_,_,len,r842,t838⟩ := jumpIf p r838 38 20 4 false win rfl
    (immediate p 839 4 (by decide) rfl) rfl rfl rfl
  rw [stack len x,if_neg (by decide)] at r842
  obtain ⟨_,k,stored,cell,r843,t842⟩ :=
    relative p r842 39 36 a.segment a.offset 0 true first win rfl rfl rfl rfl
  have atZero : scalar m ⟨a.segment,a.offset+0⟩ = some v :=
    (words_iff.mp payload.contents).2 ⟨0,by simp⟩
  rw [fixed cell (wordScalar atZero)] at stored
  exact ⟨stored,k,r843,by omega⟩

/-- At PC 858 the parent computes one minus the internal denial flag.
This reverse equality is over felts and is independent of hint generation. -/
private theorem test (p : Program m (image contract))
    (run : Walk m last n (reg 856 43 21)) (permission : Bool)
    (tag : Read m 42 (word (!permission).toNat)) :
    ∃ k, Walk m last k (reg (if permission then 871 else 861) 45 21) ∧ n = k+3 := by
  obtain ⟨_,one,r858,t856⟩ := copyCell p run 43 20 ⟨0,857⟩ win rfl
    (immediate p 857 1 (by decide) rfl) rfl 858 rfl
  obtain ⟨_,_,_,dst,x,sum,r859,t858⟩ := addCell p r858 43 44 ⟨1,42⟩ win rfl tag rfl 859 rfl
  rw [stack dst one] at sum
  have sub := debit (a := permission.toNat) (b := (!permission).toNat)
    (by cases permission <;> decide) (by cases permission <;> exact sum)
  rw [sub] at x
  obtain ⟨_,k,dst,next,t859⟩ := jumpIf p r859 44 20 12 false win rfl
    (immediate p 860 12 (by decide) rfl) rfl rfl rfl
  rw [stack dst x] at next
  refine ⟨k,?_,by omega⟩
  cases permission
  · rw [if_pos (show word false.toNat = word 0 from rfl)] at next; exact next
  · rw [if_neg (by decide)] at next; exact next

theorem allowed (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 843 40 21)) (response : Read m 39 (word 1))
    (gas : m.read ⟨3,13⟩ = some (word left)) (small : left+100 < feltModulus) :
    Read m 41 (word (left+100)) ∧ ∃ k, Walk m last k (reg 871 45 21) ∧ n = k+7 := by
  have p := ctx.program
  obtain ⟨_,_,d,r851,t843⟩ := jumpIf p run 39 20 8 false win rfl
    (immediate p 844 8 (by decide) rfl) rfl rfl rfl
  rw [stack d response,if_neg (by decide)] at r851
  obtain ⟨_,_,paid,c13,r852,t851⟩ := indexed p r851 40 17 3 13 true env.sys win rfl rfl rfl rfl
  rw [fixed c13 gas] at paid
  obtain ⟨_,_,_,value,x,add,r854,t852⟩ := addCell p r852 41 40 ⟨0,853⟩ win rfl
    (immediate p 853 100 (by decide) rfl) rfl 854 rfl
  rw [stack x paid] at add
  rw [appendWord small add] at value
  obtain ⟨_,tag,r856,t854⟩ := copyCell p r854 42 20 ⟨0,855⟩ win rfl
    (immediate p 855 0 (by decide) rfl) rfl 856 rfl
  obtain ⟨k,r871,len⟩ := test p r856 true tag
  exact ⟨value,k,r871,by omega⟩

theorem refused (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 843 40 21)) (response : Read m 39 (word 0))
    (gas : m.read ⟨3,13⟩ = some (word left)) :
    Read m 41 (word left) ∧ ∃ k, Walk m last k (reg 861 45 21) ∧ n = k+8 := by
  have p := ctx.program
  obtain ⟨_,_,d,r845,t843⟩ := jumpIf p run 39 20 8 false win rfl
    (immediate p 844 8 (by decide) rfl) rfl rfl rfl
  rw [stack d response,if_pos rfl] at r845
  obtain ⟨_,_,paid,c13,r846,t845⟩ := indexed p r845 40 17 3 13 true env.sys win rfl rfl rfl rfl
  rw [fixed c13 gas] at paid
  obtain ⟨_,value,r847,t846⟩ := copyCell p r846 41 20 ⟨1,40⟩ win rfl paid rfl 847 rfl
  obtain ⟨_,tag,r849,t847⟩ := copyCell p r847 42 20 ⟨0,848⟩ win rfl
    (immediate p 848 1 (by decide) rfl) rfl 849 rfl
  obtain ⟨_,r856,t849⟩ := jumpRel p r849 20 20 7 win rfl (immediate p 850 7 (by decide) rfl) rfl rfl
  obtain ⟨k,r861,len⟩ := test p r856 false tag
  exact ⟨value,k,r861,by omega⟩

#print axioms deserialize
#print axioms allowed
#print axioms refused
end MeteredCounter.Callback
