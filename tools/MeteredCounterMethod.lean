import MeteredCounterFrame
import MeteredCounterRefusal

/-! The three stateful methods in the counter share a 2.22.0 Cairo
wrapper. Their first six instructions force the withdrawal and load the
first calldata word at the same stack index. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

inductive Method where
  | initialize
  | increase
  | decrease
  deriving DecidableEq

def Method.row : Method → Entry
  | .initialize => constructorEntry
  | .increase => external112
  | .decrease => external228

def Method.fee : Method → Nat
  | .initialize => 15750
  | .increase => 28990
  | .decrease => 53400

def Method.denied : Method → Nat
  | .initialize => 535
  | .increase => 217
  | .decrease => 333

section
variable {x : Value} {a b : Nat}

/-- Reverse addition for the calldata pointers of this testing ABI. -/
theorem distance (small : a+b < 2^64)
    (sum : ValueSum x (ptr 4 a) (ptr 4 (a+b))) : x = word b := by
  cases x with
  | relocatable => exact False.elim sum
  | felt f =>
    obtain ⟨y,offset,eq⟩ := sum
    have same : (⟨4,a+b⟩ : Address) = y := Value.relocatable.inj eq
    subst y
    have observed : (Felt.ofNat a + f).val = a+b := congrArg Address.offset offset.2.2
    have valid : a+b < feltModulus := small.trans (by decide)
    have lhs : a < feltModulus := by omega
    have rhs : b < feltModulus := by omega
    have wanted : (Felt.ofNat a + Felt.ofNat b).val = a+b := by
      simp only [Felt.ofNat, Fin.val_add,Nat.mod_eq_of_lt lhs,
        Nat.mod_eq_of_lt rhs,Nat.mod_eq_of_lt valid]
    exact congrArg Value.felt (add_left_cancel (Fin.ext (observed.trans wanted.symm)))

theorem debit (bound : a+b < 2^64) (sum : ValueSum x (word b) (word (a+b))) :
    x = word a := by
  cases x with
  | relocatable => obtain ⟨_,_,bad⟩ := sum; contradiction
  | felt f =>
    have add : ValueSum (word a) (word b) (.felt (Felt.ofNat a + Felt.ofNat b)) := rfl
    have same := Value.felt.inj ((appendWord (bound.trans (by decide)) add).trans sum)
    exact congrArg Value.felt (add_right_cancel same.symm)

end

namespace Method
variable {meth : Method} {m : Store} {g last n : Nat} {args : Array Felt}
local notation "startPC" => meth.row.offset
local macro "sameOp" k:ident : term => `(by cases ($k) <;> rfl)
local macro "inside" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

private theorem gasBranch (ctx : Entered m args (g+meth.fee))
    (run : Walk m last n (reg startPC 7 7)) :
    ∃ k, Walk m last k (reg (startPC+7) 8 7) ∧ n = k+1 := by
  have p := ctx.program
  obtain ⟨_,k,_,tail,len⟩ := jumpIf p run 7 6 7 true (win meth) (sameOp meth)
    (immediate p (startPC+1) 7 (inside meth) (sameOp meth)) (sameOp meth) (sameOp meth) (sameOp meth)
  split at tail
  · obtain ⟨_,_,_,rd,left,sum,r4,_⟩ := addCell p tail 8 1 ⟨0,startPC+3⟩ (win meth) (sameOp meth)
      (immediate p (startPC+3) (2^128-meth.fee) (inside meth) (sameOp meth)) (sameOp meth) (startPC+4) (sameOp meth)
    rw [stack left ctx.fuel] at sum
    have cap : meth.fee < 2^128 := (inside meth)
    have small : g+meth.fee+(2^128-meth.fee) < feltModulus := by
      have := ctx.bound
      have : 2^64+2^128 < feltModulus := by decide
      omega
    rw [appendWord small sum] at rd
    obtain ⟨a,_,dst,cell,_,_⟩ := indexed p r4 8 0 2 0 false ctx.rc (win meth) (sameOp meth) (sameOp meth) (sameOp meth) (sameOp meth)
    obtain ⟨f,eq,range⟩ := ctx.checked 0 a cell
    have same := Value.felt.inj (eq.symm.trans (stack dst rd))
    subst f
    change (g+meth.fee+(2^128-meth.fee)) % feltModulus < 2^128 at range
    rw [Nat.mod_eq_of_lt small] at range
    omega
  · exact ⟨k,tail,len⟩

/-- The first range-check forces the paid path. Empty calldata is outside
this lemma's domain. -/
theorem load (ctx : Entered m args (g+meth.fee)) (run : Walk m last n (reg startPC 7 7))
    {v : Nat} (len : args.size = 1 ∨ args.size = 2) (arg : args[0]? = some (Felt.ofNat v)) :
    Read m 8 (word g) ∧ Read m 10 (word v) ∧
      ∃ k, Walk m last k (reg (startPC+16) 11 7) ∧ n = k+6 := by
  have p := ctx.program
  obtain ⟨_,r7,t0⟩ := gasBranch ctx run
  obtain ⟨_,_,_,a,b,sum,r9,t7⟩ := addCell p r7 1 8 ⟨0,startPC+8⟩ (win meth) (sameOp meth)
    (immediate p (startPC+8) meth.fee (inside meth) (sameOp meth)) (sameOp meth) (startPC+9) (sameOp meth)
  rw [stack a ctx.fuel] at sum
  rw [debit ctx.bound sum] at b
  obtain ⟨_,_,_,_,r10,t9⟩ := indexed p r9 8 0 2 0 false ctx.rc (win meth) (sameOp meth) (sameOp meth) (sameOp meth) (sameOp meth)
  obtain ⟨_,_,_,hi,x,dist,r11,t10⟩ := addCell p r10 4 9 ⟨1,3⟩ (win meth) (sameOp meth) ctx.lo
    (sameOp meth) (startPC+11) (sameOp meth)
  rw [stack hi ctx.hi,← Nat.zero_add args.size] at dist
  rw [distance (by omega) dist] at x
  have nonzero : word (args.size) ≠ word 0 := by rcases len with h|h <;> rw [h] <;> decide
  obtain ⟨_,_,test,tail,t11⟩ := jumpIf p r11 9 6 4 false (win meth) (sameOp meth)
    (immediate p (startPC+12) 4 (inside meth) (sameOp meth)) (sameOp meth) (sameOp meth) (sameOp meth)
  rw [stack test x,if_neg nonzero] at tail
  obtain ⟨_,k,loaded,cell,next,t15⟩ := indexed p tail 10 3 4 0 true ctx.lo (win meth)
    (sameOp meth) (sameOp meth) (sameOp meth) (sameOp meth)
  obtain ⟨pos,eq⟩ := Array.getElem?_eq_some_iff.mp arg
  have zero : m.read ⟨4,0⟩ = some (.felt args[0]) := ctx.data ⟨0,pos⟩
  rw [eq] at zero
  rw [fixed cell zero] at loaded
  exact ⟨b,loaded,k,next,by omega⟩

/-- No witness can use a successful withdrawal with too little gas. -/
theorem refusedAt (ctx : Entered m args g) (small : g < meth.fee)
    (run : Walk m last n (reg startPC 7 7)) :
    ∃ k, Walk m last k (reg meth.denied 9 7) ∧ n = k+4 := by
  have p := ctx.program
  obtain ⟨_,_,_,tail,t0⟩ := jumpIf p run 7 6 7 true (win meth) (sameOp meth)
    (immediate p (startPC+1) 7 (inside meth) (sameOp meth)) (sameOp meth) (sameOp meth) (sameOp meth)
  split at tail
  · obtain ⟨_,_,_,_,_,_,r4,t2⟩ := addCell p tail 8 1 ⟨0,startPC+3⟩ (win meth) (sameOp meth)
      (immediate p (startPC+3) (2^128-meth.fee) (inside meth) (sameOp meth)) (sameOp meth) (startPC+4) (sameOp meth)
    obtain ⟨_,_,_,_,r5,t4⟩ := indexed p r4 8 0 2 0 false ctx.rc (win meth) (sameOp meth) (sameOp meth) (sameOp meth) (sameOp meth)
    obtain ⟨k,next,t5⟩ := jumpRel p r5 6 6 (meth.denied-(startPC+5)) (win meth) (sameOp meth)
      (immediate p (startPC+6) (meth.denied-(startPC+5)) (inside meth) (sameOp meth)) (sameOp meth) (sameOp meth)
    have target : startPC + 5 + (meth.denied-(startPC+5)) = meth.denied := (sameOp meth)
    rw [target] at next
    exact ⟨k,next,by omega⟩
  · obtain ⟨_,_,_,a,b,sum,r9,_⟩ := addCell p tail 1 8 ⟨0,startPC+8⟩ (win meth) (sameOp meth)
      (immediate p (startPC+8) meth.fee (inside meth) (sameOp meth)) (sameOp meth) (startPC+9) (sameOp meth)
    obtain ⟨v,_,dst,cell,_,_⟩ := indexed p r9 8 0 2 0 false ctx.rc (win meth) (sameOp meth) (sameOp meth) (sameOp meth) (sameOp meth)
    obtain ⟨f,eq,range⟩ := ctx.checked 0 v cell
    rw [stack a ctx.fuel,stack b dst,eq] at sum
    exact False.elim (cannotDebit range (inside meth) small sum)

#print axioms load
#print axioms refusedAt
end Method
#print axioms distance
#print axioms debit
end MeteredCounter
