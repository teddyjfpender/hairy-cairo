import MeteredOZSpendEntries

/-! The delegated wrapper reads the payer's grant to the caller. A finite
grant must pay the debit and emit Approval before the balance operations.
The all-ones sentinel skips both writes and that event. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPayment

namespace MeteredOZ.Spend
open private zero_on_equal from MeteredOZSpendSlots

inductive Charge (n : Amount) (spender : Nat) where
  | paid (old new : Amount) (finite : old ≠ maximum)
      (debit : old.value = new.value + n.value) (allowed : spender ≠ 0)
  | free

variable {m : Store} {q : Request} {e : Entry} {r : Receipt} {w : Witness}
  {a b spender : Nat} {n x : Amount} {table : Table} {ctx : Context}

def Charge.ops (c : Charge n spender) (gas : Nat → Nat) (a : Nat) : List Op :=
  match c with
  | .paid old new .. => readsAt gas 5 (grant a spender) old ++ permitOps gas 19 a spender new
  | .free => readsAt gas 5 (grant a spender) maximum

def Charge.stop (c : Charge n spender) : Nat :=
  match c with
  | .paid .. => 41
  | .free => 19

private theorem quad (c : Certified q e r w m) (inp : Inputs m) (args : q.args = dataFrom a b n)
    (facts : All m [.load 18 4 0,.plus 24 4 1,.load 27 24 0,.plus 33 24 1,.load 36 33 0,
      .plus 38 33 1,.load 41 38 0]) :
    slot m 18 = word a ∧ slot m 27 = word b ∧ n.At m 36 41 := by
  simp only [head,Fact.Holds] at facts
  obtain ⟨first,step1,second,step2,lo,step3,hi,_⟩ := facts
  have t := shift inp.calldata step1 (by decide)
  have u := shift t step2 (by decide)
  have v := shift u step3 (by decide)
  rw [inp.calldata] at first
  rw [t] at second
  rw [u] at lo
  rw [v] at hi
  exact ⟨fixed first (contributed (i := 0) c _ (by rw [args]; rfl)),
    fixed second (contributed (i := 1) c _ (by rw [args]; rfl)),
    fixed lo (contributed (i := 2) c _ (by rw [args]; rfl)),
    fixed hi (contributed (i := 3) c _ (by rw [args]; rfl))⟩

private theorem highest {t : Small}
    (sum : ValueSum (word 0) (word (limb-1)) (word t.val)) : t.val = limb-1 :=
  val (small t) (by decide) (appendWord (by decide) sum)

private theorem charge (inp : Inputs m) (rc : Range m 104) (hp : Hash m 51)
    (sys : slot m 106 = ptr 3 19) (source : slot m 53 = word a) (caller : slot m 54 = word spender)
    (fits : a < feltModulus) (limit : spender < feltModulus) (amount : n.At m 55 56)
    (old : x.At m 108 109)
    (rd : Traffic m ctx 5 (readsAt (gasAt m) 5 (grant a spender) x) 19)
    (low : ValueSum (slot m 110) (word (limb-1)) (slot m 108))
    (choice : finite.Holds m ∨ unlimited.Holds m) :
    ∃ c : Charge n spender, Range m 190 ∧ Hash m 192 ∧ slot m 193 = ptr 3 c.stop ∧
      Traffic m ctx 5 (c.ops (gasAt m) a) c.stop := by
  rw [old.1] at low
  rcases choice with chosen | chosen
  · simp only [finite,Need.Holds,head,Fact.Holds] at chosen
    obtain ⟨which,sub,⟨r,h,s,left,right,l,u,_⟩,writes⟩ := chosen
    have ne : x ≠ maximum := by
      intro eq
      rcases which with nz | ⟨⟨high,_⟩,nz⟩
      · exact nz (zero_on_equal low (by rw [eq]; rfl))
      · rw [old.2] at high
        exact nz (zero_on_equal high (by rw [eq]; rfl))
    obtain ⟨next,y,new,debit⟩ := debit_checked rc inp.narrow old amount sub
    have linked : Range m 134 := by
      obtain ⟨j,p⟩ := next
      exact ⟨j,r.trans p⟩
    have args : Arguments m (94+40) 19 a spender y :=
      ⟨linked,hp.add h,s.trans sys,left.trans source,right.trans caller,l.trans new.1,u.trans new.2⟩
    obtain ⟨_,nz,final,ptrs,last,issued⟩ := permit (ctx := ctx) inp args fits limit writes
    exact ⟨.paid x y ne debit nz,final,ptrs,last,rd.append issued⟩
  · simp only [unlimited,Need.Holds,head,Fact.Holds] at chosen
    obtain ⟨lz,high,hz,r,h,s,_⟩ := chosen
    rw [lz] at low
    rw [hz,old.2] at high
    have eq : x = maximum := congrArg₂ Amount.mk (Fin.ext (highest low)) (Fin.ext (highest high))
    rw [eq] at rd
    obtain ⟨j,p⟩ := rc
    exact ⟨.free,⟨j,r.trans p⟩,hp.add h,s.trans sys,rd⟩

theorem transfer_from_journal (target : spends q.cls) (args : q.args = dataFrom a b n)
    (payer : a < 2^251) (recipient : b < 2^251)
    (receipt : MeteredABI.accepts table q spendEntry r w)
    (success : r.outcome.panic = false) :
    a ≠ 0 ∧ b ≠ 0 ∧ r.outcome.words = [1] ∧
      ∃ (gas : Nat → Nat) (fee : Charge n q.ctx.caller) (update : Change n),
      r.ops = info gas q.ctx :: (fee.ops gas a ++ update.ops gas fee.stop a b) := by
  obtain ⟨headOK,bodyOK⟩ := Bool.and_eq_true_iff.mp target
  obtain ⟨mem,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp receipt).2
  obtain ⟨inp,initial⟩ := start cert rfl
  have zero := tag_zero cert success
  obtain ⟨there,facts⟩ := covers_sound headOK (MeteredPrice.program ⟨q,rfl,cert⟩)
    zero (by simp [Nonzero]) initial
  simp only [delegatedHead,Need.Holds,head,Fact.Holds] at facts
  obtain ⟨front,source,⟨range,hash,sys,left,l,h,_⟩,raw,norm,⟨rc,ptrs,key,low,_⟩,read,choice,
    nzA,nzB,toRange,toHash,toSys,toA,toB,toLo,toHi,_⟩ := facts
  obtain ⟨who,dest,amount⟩ := quad cert inp args (by simp only [head,Fact.Holds]; exact front)
  obtain ⟨spender,small,first⟩ := caller receipt cert inp source
  have rc0 : Range mem 1 := ⟨0,inp.rc⟩
  have at49 := rc0.add range (by decide)
  have at51 : Hash mem 51 := ⟨0,hash.trans inp.pedersen⟩
  rw [inp.system] at sys
  have storage := grant_key inp at51 at49 (left.trans who) spender raw norm
  obtain ⟨next,afterRead,x,old,rd⟩ := read_pair (ctx := q.ctx) read
    (ptrs.trans (advance sys (by decide))) (key.trans storage)
    (grant_lt a q.ctx.caller) (at49.add rc (by decide)) inp.narrow
  have debit : n.At mem 55 56 := ⟨l.trans amount.1,h.trans amount.2⟩
  obtain ⟨charged,⟨i,ri⟩,⟨j,hj⟩,endAt,allowance⟩ :=
    charge inp next at51 afterRead (left.trans who) spender (payer.trans (by decide))
      (small.trans (by decide)) debit old rd low choice
  have begin : Arguments mem (156+41) charged.stop a b n :=
    ⟨⟨i,toRange.trans ri⟩,⟨j,toHash.trans hj⟩,toSys.trans endAt,toA.trans who,toB.trans dest,
      toLo.trans debit.1,toHi.trans debit.2⟩
  obtain ⟨stop,out,⟨update⟩⟩ := paid bodyOK cert zero there inp begin
    (fun e => nzA (toA.symm.trans e)) (fun e => nzB (toB.symm.trans e))
    (payer.trans (by decide)) (recipient.trans (by decide))
  have issued := cert.journal
  rw [stop] at issued
  exact ⟨noZero nzA who,noZero nzB dest,out,gasAt mem,charged,update.change,
    (first.append (allowance.append update.effects)).actual issued⟩

#print axioms transfer_from_journal
end MeteredOZ.Spend
