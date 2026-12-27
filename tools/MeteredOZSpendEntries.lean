import MeteredOZSpendBody

/-! Public calldata, caller and exact successful journals for the two
three-word wrappers. The same balance body is used by transfer_from. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPayment

namespace MeteredOZ.Spend

def data (other : Nat) (n : Amount) : Array Felt :=
  #[Felt.ofNat other,Felt.ofNat n.lo.val,Felt.ofNat n.hi.val]

def dataFrom (a b : Nat) (n : Amount) : Array Felt :=
  #[Felt.ofNat a,Felt.ofNat b,Felt.ofNat n.lo.val,Felt.ofNat n.hi.val]

def info (gas : Nat → Nat) (ctx : Context) : Op :=
  .info (gas 0) ctx.caller ctx.address ctx.selector

/-- A pair of exact u256 updates, with no wrap in either direction. -/
structure Change (n : Amount) where
  oldA : Amount
  newA : Amount
  oldB : Amount
  newB : Amount
  debit : oldA.value = newA.value + n.value
  credit : newB.value = oldB.value + n.value

variable {n : Amount} {m : Store} {q : Request} {e : Entry} {r : Receipt} {w : Witness}
  {a b i p : Nat} {table : Table} {ctx : Context} {v : Value}

def Change.ops (t : Change n) (gas : Nat → Nat) (p a b : Nat) :=
  takeOps gas p a t.oldA t.newA ++ giveOps gas (p+28) a b n t.oldB t.newB

def Settlement.change (z : Settlement m ctx p a b n) : Change n :=
  ⟨z.oldA,z.newA,z.oldB,z.newB,z.debit,z.credit⟩

theorem Settlement.effects (z : Settlement m ctx p a b n) :
    Traffic m ctx p (z.change.ops (gasAt m) p a b) (p+64) := z.traffic

theorem contributed (c : Certified q e r w m) (x : Felt) (h : q.args[i]? = some x) :
    m.read ⟨4,i⟩ = some (.felt x) := by
  apply c.execution.inputs ⟨⟨4,i⟩,.felt x⟩
  refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
    (.inl (Array.mem_append.mpr (.inr ?_)))))))
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact Array.mem_mapIdx.mpr ⟨i,by simpa,by simp⟩

theorem shift {d j k : Nat} (x : slot m i = ptr 4 d)
    (h : ValueSum (slot m i) (word k) (slot m j)) (small : k ≤ 64) :
    slot m j = ptr 4 (d+k) := by
  rw [x] at h
  exact advance h small

private theorem triple (c : Certified q e r w m) (inp : Inputs m)
    (args : q.args = data b n) (facts : All m singleRows) :
    slot m 18 = word b ∧ n.At m 27 32 := by
  simp only [singleRows,head,Fact.Holds] at facts
  obtain ⟨oth,step1,lo,step2,hi,_⟩ := facts
  have t := shift inp.calldata step1 (by decide)
  have u := shift t step2 (by decide)
  rw [inp.calldata] at oth
  rw [t] at lo
  rw [u] at hi
  exact ⟨fixed oth (contributed (i := 0) c _ (by rw [args]; rfl)),
    fixed lo (contributed (i := 1) c _ (by rw [args]; rfl)),
    fixed hi (contributed (i := 2) c _ (by rw [args]; rfl))⟩

theorem noZero (ne : v ≠ word 0) (h : v = word a) : a ≠ 0 :=
  fun z => ne (h.trans (congrArg word z))

theorem tag_zero (c : Certified q e r w m) (ok : r.outcome.panic = false) :
    slot m (w.fixture.final.ap-3) = word 0 := by
  have h := c.tag
  rw [ok] at h
  exact slot_eq h

theorem transfer_journal (target : sends q.cls) (args : q.args = data b n)
    (recipient : b < 2^251) (receipt : MeteredABI.accepts table q sendEntry r w)
    (success : r.outcome.panic = false) :
    q.ctx.caller ≠ 0 ∧ b ≠ 0 ∧ r.outcome.words = [1] ∧
      ∃ (gas : Nat → Nat) (update : Change n),
      r.ops = info gas q.ctx :: update.ops gas 5 q.ctx.caller b := by
  obtain ⟨headOK,bodyOK⟩ := Bool.and_eq_true_iff.mp target
  obtain ⟨mem,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp receipt).2
  obtain ⟨inp,initial⟩ := start cert rfl
  have zero := tag_zero cert success
  obtain ⟨there,facts⟩ := covers_sound headOK (MeteredPrice.program ⟨q,rfl,cert⟩)
    zero (by simp [Nonzero]) initial
  simp only [sendHead,Need.Holds,head,Fact.Holds] at facts
  obtain ⟨front,source,nzA,nzB,range,hash,sys,left,right,l,h,_⟩ := facts
  obtain ⟨dest,amount⟩ := triple cert inp args front
  obtain ⟨sender,small,first⟩ := caller receipt cert inp source
  have rc : Range mem 1 := ⟨0,inp.rc⟩
  rw [inp.system] at sys
  have begin : Arguments mem (0+41) 5 q.ctx.caller b n :=
    ⟨rc.add range (by decide),⟨0,hash.trans inp.pedersen⟩,advance sys (by decide),
     left.trans sender,right.trans dest,l.trans amount.1,h.trans amount.2⟩
  obtain ⟨stop,out,⟨update⟩⟩ := paid bodyOK cert zero there inp begin
    (fun h => nzA (left.symm.trans h)) (fun h => nzB (right.symm.trans h))
    (small.trans (by decide)) (recipient.trans (by decide))
  have issued := cert.journal
  rw [stop] at issued
  exact ⟨noZero nzA sender,noZero nzB dest,out,gasAt mem,update.change,
    (first.append update.effects).actual issued⟩

theorem approve_journal (target : permits q.cls) (args : q.args = data b n)
    (spender : b < 2^251) (receipt : MeteredABI.accepts table q approveEntry r w)
    (success : r.outcome.panic = false) :
    q.ctx.caller ≠ 0 ∧ b ≠ 0 ∧ r.outcome.words = [1] ∧
      ∃ gas, r.ops = info gas q.ctx :: permitOps gas 5 q.ctx.caller b n := by
  obtain ⟨mem,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp receipt).2
  obtain ⟨inp,initial⟩ := start cert rfl
  have zero := tag_zero cert success
  obtain ⟨top,facts⟩ := covers_sound target (MeteredPrice.program ⟨q,rfl,cert⟩)
    zero (by simp [Nonzero]) initial
  simp only [approveGoal,Need.Holds,head,Fact.Holds] at facts
  obtain ⟨front,source,⟨range,hash,sys,right,l,h,_⟩,body,finish⟩ := facts
  obtain ⟨dest,amount⟩ := triple cert inp args front
  obtain ⟨sender,small,first⟩ := caller receipt cert inp source
  have rc : Range mem 1 := ⟨0,inp.rc⟩
  rw [inp.system] at sys
  have begin : Arguments mem (0+40) 5 q.ctx.caller b n :=
    ⟨rc.add range (by decide),⟨0,hash.trans inp.pedersen⟩,advance sys (by decide),
     sender,right.trans dest,l.trans amount.1,h.trans amount.2⟩
  obtain ⟨nzA,nzB,_,_,stopSlot,writes⟩ := permit (ctx := q.ctx) inp begin
    (small.trans (by decide)) (spender.trans (by decide)) body
  obtain ⟨stop,out⟩ := output cert top finish stopSlot
  have issued := cert.journal
  rw [stop] at issued
  exact ⟨nzA,nzB,out,gasAt mem,(first.append writes).actual issued⟩

#print axioms transfer_journal
#print axioms approve_journal
end MeteredOZ.Spend
