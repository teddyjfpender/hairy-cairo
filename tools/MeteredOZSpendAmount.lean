import MeteredOZSpendSlots

/-! Reconstruct Cairo's two-limb arithmetic. A borrow checks that the high
difference was nonzero, and a carry checks that the high sum was not maximal.
The two high tests and the extra range cells are observations of VM memory. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPayment

namespace MeteredOZ.Spend

structure Amount where
  lo : Small
  hi : Small
  deriving DecidableEq

def Amount.value (a : Amount) := a.lo.val + limb*a.hi.val

def Amount.At (x : Amount) (m : Store) (a b : Nat) :=
  slot m a = word x.lo.val ∧ slot m b = word x.hi.val

def maximum : Amount := ⟨⟨limb-1,by decide⟩,⟨limb-1,by decide⟩⟩

theorem Amount.lt (a : Amount) : a.value < 2^256 := by
  have h := a.lo.isLt
  have g := a.hi.isLt
  simp only [Amount.value,limb,B] at *
  omega

theorem Amount.unique {x y : Amount} (same : x.value = y.value) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  have := a.isLt
  have := c.isLt
  simp only [Amount.value,limb,B] at *
  exact congrArg₂ Amount.mk (Fin.ext (by omega)) (Fin.ext (by omega))

variable {m : Store} {rc a b c d i j : Nat} {x n : Amount} {v : Value}

private theorem room : limb+limb < feltModulus := by decide

private theorem natural {t : Small} {u v : Nat} (bound : u+v < feltModulus)
    (h : ValueSum (word u) (word v) (word t.val)) : t.val = u+v :=
  val (small t) bound (appendWord bound h)

private theorem residue {x a b : Small} (h : ValueSum v (word a.val) (word x.val))
    (wrapped : ValueSum v (word limb) (word b.val)) : x.val + limb = b.val + a.val := by
  cases v with
  | relocatable => obtain ⟨_,_,bad⟩ := h; contradiction
  | felt z =>
    have hx : Felt.ofNat x.val = z + Felt.ofNat a.val := Value.felt.inj h
    have hb : Felt.ofNat b.val = z + Felt.ofNat limb := Value.felt.inj wrapped
    have one : x.val + limb < feltModulus := lt_of_lt_of_le (Nat.add_lt_add_right x.isLt _) room.le
    have two : b.val+a.val < feltModulus := (Nat.add_lt_add b.isLt a.isLt).trans room
    apply val one two
    rw [← appendWord one (show ValueSum _ _ (.felt (Felt.ofNat x.val + Felt.ofNat limb)) from rfl),
      ← appendWord two (show ValueSum _ _ (.felt (Felt.ofNat b.val + Felt.ofNat a.val)) from rfl)]
    rw [hx,hb,add_right_comm]

private theorem pred {a : Small} (nz : word a.val ≠ word 0)
    (h : ValueSum v (word 1) (word a.val)) :
    ∃ t : Small, v = word t.val ∧ a.val = t.val+1 := by
  have h0 : a.val ≠ 0 := fun e => nz (congrArg word e)
  let t : Small := ⟨a.val-1,lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
  have eq : a.val = t.val+1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm
  refine ⟨t,?_,eq⟩
  cases v with
  | relocatable => obtain ⟨_,_,bad⟩ := h; contradiction
  | felt k =>
    have b : t.val+1 < feltModulus := eq ▸ small a
    have l : ValueSum (word t.val) (word 1) (word a.val) := by
      rw [eq]; exact (appendWord b (show ValueSum _ _ (.felt
        (Felt.ofNat t.val + Felt.ofNat 1)) from rfl)).symm
    exact congrArg Value.felt (add_right_cancel (Value.felt.inj (Eq.trans (Eq.symm h) l)))

/-- The finite grant and the balance use the same subtraction block with
different indices. The first comparison can advance RC by one or two. -/
def debit (rc a b c d j : Nat) : Need :=
  (.equations [.plus j rc 1] ⋎ₛ .equations [.plus j rc 2]) ⋏ₛ
  .equations [.sum b (j+3) d,.load (j+3) j 0,.plus (j+5) j 1,.copy (j+7) (j+3),
    .sum a (j+10) c,.plus (j+12) (j+5) 1] ⋏ₛ
  (.equations [.load (j+10) (j+5) 0,.copy (j+14) (j+10),.copy (j+15) (j+7)] ⋎ₛ
    (.nonzero (j+7) ⋏ₛ .equations [.plus (j+11) (j+10) limb,.load (j+11) (j+5) 0,
      .copy (j+14) (j+11),.plus (j+7) (j+15) 1]))

theorem debit_checked (r : Range m rc) (narrow : Narrow m)
    (old : x.At m a b) (amount : n.At m c d) (ok : (debit rc a b c d j).Holds m) :
    Range m (j+12) ∧ ∃ y : Amount, y.At m (j+14) (j+15) ∧ x.value = y.value + n.value := by
  simp only [debit,Need.Holds,head,Fact.Holds] at ok
  obtain ⟨pre,⟨high,hcell,r1,copy,low,r2,_⟩,option⟩ := ok
  have jr : Range m j := pre.elim (fun h => r.add h.1 (by decide)) (fun h => r.add h.1 (by decide))
  have r' := jr.add r1 (by decide)
  refine ⟨r'.add r2 (by decide),?_⟩
  obtain ⟨h,hh⟩ := jr.residue hcell narrow
  rw [hh,amount.2,old.2] at high
  rw [amount.1,old.1] at low
  have highVal := natural ((Nat.add_lt_add h.isLt n.hi.isLt).trans room) high
  have hcopy := copy.trans hh
  rcases option with ⟨cell,lo,hi,_⟩ | ⟨nz,wrapped,cell,lo,hi,_⟩
  · obtain ⟨l,hl⟩ := r'.residue cell narrow
    rw [hl] at low
    have sum := natural ((Nat.add_lt_add l.isLt n.lo.isLt).trans room) low
    refine ⟨⟨l,h⟩,⟨lo.trans hl,hi.trans hcopy⟩,?_⟩
    simp only [Amount.value,highVal,sum,Nat.mul_add]
    omega
  · obtain ⟨l,hl⟩ := r'.residue cell narrow
    rw [hl] at wrapped
    rw [hcopy] at nz hi
    obtain ⟨t,ht,e⟩ := pred nz hi
    have sum := residue low wrapped
    refine ⟨⟨l,t⟩,⟨lo.trans hl,ht⟩,?_⟩
    simp only [Amount.value,highVal,e,Nat.mul_add,Nat.mul_one]
    omega

def credit (rc a b c d j : Nat) : Need :=
  .equations [.sum (j+1) b d,.plus (j+3) rc 1,.sum (j+8) a c,.plus (j+11) (j+3) 1] ⋏ₛ
  .equations [.load (j+1) rc 0,.copy (j+5) (j+1)] ⋏ₛ
  (.equations [.load (j+8) (j+3) 0,.copy (j+13) (j+8),.copy (j+14) (j+5)] ⋎ₛ
    (.nonzero (j+10) ⋏ₛ .equations [.plus (j+8) (j+9) limb,.load (j+9) (j+3) 0,
      .plus (j+5) (j+10) (limb-1),.copy (j+13) (j+9),.plus (j+14) (j+5) 1]))

private theorem succ {a : Small} {out : Value} (nz : v ≠ word 0)
    (test : ValueSum v (word (limb-1)) (word a.val))
    (add : ValueSum (word a.val) (word 1) out) :
    ∃ t : Small, out = word t.val ∧ t.val = a.val+1 := by
  have notMax : a.val ≠ limb-1 := by
    intro h
    rw [h] at test
    cases v with
    | relocatable => obtain ⟨_,_,bad⟩ := test; contradiction
    | felt x =>
      have eq : x + Felt.ofNat (limb-1) = 0 + Felt.ofNat (limb-1) := by
        rw [zero_add]; exact (Value.felt.inj test).symm
      exact nz (congrArg Value.felt (add_right_cancel eq))
  have lt : a.val+1 < limb := by
    have small : a.val < limb := a.isLt
    omega
  exact ⟨⟨_,lt⟩,appendWord (lt.trans (by decide)) add,rfl⟩

theorem credit_checked (r : Range m rc) (narrow : Narrow m)
    (old : x.At m a b) (amount : n.At m c d) (ok : (credit rc a b c d j).Holds m) :
    Range m (j+11) ∧ ∃ y : Amount, y.At m (j+13) (j+14) ∧ y.value = x.value + n.value := by
  simp only [credit,Need.Holds,head,Fact.Holds] at ok
  obtain ⟨⟨high,r1,low,r2,_⟩,⟨hcell,copy,_⟩,option⟩ := ok
  have r' := r.add r1 (by decide)
  refine ⟨r'.add r2 (by decide),?_⟩
  obtain ⟨h,hh⟩ := r.residue hcell narrow
  rw [hh,old.2,amount.2] at high
  rw [old.1,amount.1] at low
  have highVal := natural ((Nat.add_lt_add x.hi.isLt n.hi.isLt).trans room) high
  have hcopy := copy.trans hh
  rcases option with ⟨cell,lo,hi,_⟩ | ⟨nz,wrapped,cell,test,lo,hi,_⟩
  · obtain ⟨l,hl⟩ := r'.residue cell narrow
    rw [hl] at low
    have sum := natural ((Nat.add_lt_add x.lo.isLt n.lo.isLt).trans room) low
    refine ⟨⟨l,h⟩,⟨lo.trans hl,hi.trans hcopy⟩,?_⟩
    simp only [Amount.value,highVal,sum,Nat.mul_add]
    omega
  · obtain ⟨l,hl⟩ := r'.residue cell narrow
    rw [hl] at wrapped
    rw [hcopy] at test hi
    obtain ⟨t,ht,e⟩ := succ nz test hi
    have sum := appendWord ((Nat.add_lt_add x.lo.isLt n.lo.isLt).trans room) low
    have eq := val ((Nat.add_lt_add x.lo.isLt n.lo.isLt).trans room)
      (show l.val + limb < feltModulus from (Nat.add_lt_add_right l.isLt _).trans_le room.le)
      (sum.symm.trans (appendWord (by have := l.isLt; have := room; unfold limb B at *; omega) wrapped))
    refine ⟨⟨l,t⟩,⟨lo.trans hl,ht⟩,?_⟩
    simp only [Amount.value,e,highVal,Nat.mul_add,Nat.mul_one]
    omega

#print axioms debit_checked
#print axioms credit_checked
end MeteredOZ.Spend
