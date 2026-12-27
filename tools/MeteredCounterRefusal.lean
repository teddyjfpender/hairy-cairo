import MeteredCounterFailure

/-! Exact failures of the original counter getter. The checked CPU forces
the debit and panic branch even if a witness chooses all hint results. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

variable {m : Store} {g last n : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

/-- An unsuccessful read returns the exact system error without passing
through any of the numeric deserialization or output-allocation hints. -/
private theorem storageReturn (ctx : Start m (g+4480)) (run : Walk m last n (reg 36 13 7))
    (left : m.read ⟨3,4⟩ = some (word g)) (tag : m.read ⟨3,5⟩ = some (word 1))
    {a : Address} (lo : m.read ⟨3,6⟩ = some (.relocatable a))
    (hi : m.read ⟨3,7⟩ = some (ptr a.segment (a.offset+1)))
    (msg : m.read a = some (word Refusal.storage.word)) :
    n = 9 ∧ FailureCells m last g .storage := by
  have p := ctx.program
  obtain ⟨_,_,rd,t,r37,t36⟩ := indexed p run 13 2 3 5 true ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,flag,tail,t37⟩ := jumpIf p r37 13 6 54 false win rfl
    (immediate p 38 54 (by decide) rfl) rfl rfl rfl
  rw [stack flag rd,fixed t tag,if_neg (by decide)] at tail
  obtain ⟨_,_,_,rc,base,inc,r93,t91⟩ := addCell p tail 14 0 ⟨0,92⟩ win rfl
    (immediate p 92 1 (by decide) rfl) rfl 93 rfl
  rw [stack base ctx.rc] at inc
  rw [offsetFromZero (by decide) inc] at rc
  obtain ⟨_,_,gas,cell,r94,t93⟩ := indexed p r93 15 2 3 4 true ctx.system win rfl rfl rfl rfl
  rw [fixed cell left] at gas
  obtain ⟨_,_,_,sys,b,s,r96,t94⟩ := addCell p r94 16 2 ⟨0,95⟩ win rfl
    (immediate p 95 8 (by decide) rfl) rfl 96 rfl
  rw [stack b ctx.system] at s
  rw [offsetFromZero (by decide) s] at sys
  obtain ⟨_,panic,r98,t96⟩ := copyCell p r96 17 6 ⟨0,97⟩ win rfl
    (immediate p 97 1 (by decide) rfl) rfl 98 rfl
  obtain ⟨_,_,start,aa,r99,t98⟩ := indexed p r98 18 2 3 6 true ctx.system win rfl rfl rfl rfl
  obtain ⟨_,_,finish,bb,r100,t99⟩ := indexed p r99 19 2 3 7 true ctx.system win rfl rfl rfl rfl
  rw [fixed aa lo] at start
  rw [fixed bb hi] at finish
  obtain ⟨_,done,t100⟩ := ret p r100 5 6 win rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨stop,len⟩ := finishWalk done
  subst last
  exact ⟨by omega,rc,gas,sys,panic,a,start,finish,msg⟩

/-- A range-checked post-withdrawal balance cannot be negative modulo
the field when the pre-withdrawal fuel was smaller than the charge. -/
theorem cannotDebit {cost : Nat} {f : Felt} (range : f.val < 2^128)
    (bound : cost < 2^64) (poor : g < cost)
    (sum : ValueSum (.felt f) (word cost) (word g)) : False := by
  have paid : f.val + cost < feltModulus := by
    have : 2^128 + 2^64 < feltModulus := by decide
    omega
  have h : f = Felt.ofNat f.val := Fin.ext (Nat.mod_eq_of_lt f.isLt).symm
  rw [h] at sum
  have eq := val ((poor.trans bound).trans (by decide)) paid (appendWord paid sum)
  omega

private theorem noDebit (ctx : Start m g) (small : g < 4480) (run : Walk m last n (reg 0 7 7)) :
    ∃ k, Walk m last k (reg 101 9 7) ∧ n = k+4 := by
  have p := ctx.program
  obtain ⟨_,_,_,tail,t0⟩ := jumpIf p run 7 6 7 true win rfl
    (immediate p 1 7 (by decide) rfl) rfl rfl rfl
  split at tail
  · obtain ⟨_,_,_,_,_,_,r4,t2⟩ := addCell p tail 8 1 ⟨0,3⟩ win rfl
      (immediate p 3 (2^128-4480) (by decide) rfl) rfl 4 rfl
    obtain ⟨_,_,_,_,r5,t4⟩ := indexed p r4 8 0 2 0 false ctx.rc win rfl rfl rfl rfl
    obtain ⟨k,r101,t5⟩ := jumpRel p r5 6 6 96 win rfl (immediate p 6 96 (by decide) rfl) rfl rfl
    exact ⟨k,r101,by omega⟩
  · obtain ⟨_,_,_,a,b,sum,r9,_⟩ := addCell p tail 1 8 ⟨0,8⟩ win rfl
      (immediate p 8 4480 (by decide) rfl) rfl 9 rfl
    obtain ⟨v,_,dst,cell,_,_⟩ := indexed p r9 8 0 2 0 false ctx.rc win rfl rfl rfl rfl
    obtain ⟨f,eq,range⟩ := ctx.checked 0 v cell
    rw [stack a ctx.fuel,stack b dst,eq] at sum
    exact False.elim (cannotDebit range (by decide) small sum)

private theorem gasReturn (ctx : Start m g) (run : Walk m last n (reg 101 9 7)) :
    n = 16 ∧ FailureCells m last g .withdrawal := by
  have p := ctx.program
  obtain ⟨_,s1,t1,r556,t101⟩ := callRel p run 455 win rfl
    (immediate p 102 455 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,msg,r558,t556⟩ := copyCell p r556 11 10 ⟨0,557⟩ win rfl
    (immediate p 557 Refusal.withdrawal.word (by decide) rfl) rfl 558 rfl
  obtain ⟨_,s2,t2,r1145,t558⟩ := callRel p r558 587 win rfl
    (immediate p 559 587 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,r1147,t1145⟩ := reserve p r1145 13 13 win rfl
    (immediate p 1146 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨a,_,alloc,value,r1148,t1147⟩ := indirect p r1147 11 14 win rfl msg rfl rfl
  obtain ⟨_,start,r1149,t1148⟩ := copyCell p r1148 15 13 ⟨1,14⟩ win rfl alloc rfl 1149 rfl
  obtain ⟨_,_,_,finish,ptrCell,step,r1151,t1149⟩ := addCell p r1149 16 14 ⟨0,1150⟩ win rfl
    (immediate p 1150 1 (by decide) rfl) rfl 1151 rfl
  rw [stack ptrCell alloc] at step
  rw [plusOne step] at finish
  obtain ⟨_,r560,t1151⟩ := ret p r1151 12 13 win rfl 11 ⟨0,560⟩ s2 t2 rfl
  obtain ⟨_,r103,t560⟩ := ret p r560 9 10 win rfl 7 ⟨0,103⟩ s1 t1 rfl
  obtain ⟨_,_,_,rc,base,inc,r105,t103⟩ := addCell p r103 17 0 ⟨0,104⟩ win rfl
    (immediate p 104 1 (by decide) rfl) rfl 105 rfl
  rw [stack base ctx.rc] at inc
  rw [offsetFromZero (by decide) inc] at rc
  obtain ⟨_,gas,r106,t105⟩ := copyCell p r105 18 6 ⟨1,1⟩ win rfl ctx.fuel rfl 106 rfl
  obtain ⟨_,sys,r107,t106⟩ := copyCell p r106 19 6 ⟨1,2⟩ win rfl ctx.system rfl 107 rfl
  obtain ⟨_,panic,r109,t107⟩ := copyCell p r107 20 6 ⟨0,108⟩ win rfl
    (immediate p 108 1 (by decide) rfl) rfl 109 rfl
  obtain ⟨_,lo,r110,t109⟩ := copyCell p r109 21 6 ⟨1,15⟩ win rfl start rfl 110 rfl
  obtain ⟨_,hi,r111,t110⟩ := copyCell p r110 22 6 ⟨1,16⟩ win rfl finish rfl 111 rfl
  obtain ⟨_,done,t111⟩ := ret p r111 5 6 win rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨stop,len⟩ := finishWalk done
  subst last
  exact ⟨by omega,rc,gas,sys,panic,a,lo,hi,value⟩

/-- The entire public receipt on either failure interval. In particular,
the counter value is irrelevant because the read cannot yet succeed. -/
theorem unique_failure {caller owner budget limit : Nat} {s : World}
    {r : Receipt} {w : Witness} {mode : Refusal} (applies : mode.Applies budget)
    (ok : frame {(request caller owner s budget) with stepLimit := limit} entry r w) :
    r = refused mode s budget := by
  obtain ⟨m,c⟩ := frame_sound ok
  have bound : budget < 2^64 := ((valid_iff (caller := caller) (owner := owner)
    (s := s) (budget := budget)).mp c.valid).2.2.1
  have high : r.remaining < feltModulus := c.gasBound.trans_lt (bound.trans (by decide))
  obtain ⟨ctx,run,slot⟩ := initialState c bound
  cases mode with
  | withdrawal =>
    change 10000 ≤ budget ∧ budget < 10000+4480 at applies
    obtain ⟨_,r101,t0⟩ := noDebit ctx (by omega) run
    obtain ⟨count,cells⟩ := gasReturn ctx r101
    exact finalizeFailure c rfl high bound (show r.steps = 20 by omega)
      (by intro h; contradiction) slot cells
  | storage =>
    change 14480 ≤ budget ∧ budget < 14480+5000 at applies
    rw [show budget-10000 = budget-14480+4480 by omega] at ctx
    obtain ⟨cpu,_,r36,t0⟩ := enterRead ctx run
    obtain ⟨head,left,tag,_,lo,hi,wordAt⟩ := failedReply ok c cpu (by omega)
    obtain ⟨count,cells⟩ := storageReturn ctx r36 left tag lo hi wordAt
    exact finalizeFailure c rfl high bound (show r.steps = 22 by omega)
      (fun _ => head) slot cells

#print axioms cannotDebit
#print axioms unique_failure
end MeteredCounter
