import MeteredOZPay

/-! Affine forms over any fixed number of input words. Testing an addition
compares the constant and *every* coefficient, independently of pilot values.
The denotation is the VM field. Integer bounds and flags are checked separately. -/
open CairoVM

namespace MeteredOZ.Wide

structure Form (n : Nat) where
  offset : Felt
  coeff : Fin n → Felt
  deriving DecidableEq

namespace Form
variable {n : Nat}

def const (a : Felt) : Form n := ⟨a,fun _ => 0⟩
def atom (j : Fin n) : Form n := ⟨0,fun i => if i = j then 1 else 0⟩
def plus (a b : Form n) : Form n :=
  ⟨Felt.add a.offset b.offset,fun i => Felt.add (a.coeff i) (b.coeff i)⟩
def minus (a b : Form n) : Form n :=
  ⟨Felt.sub a.offset b.offset,fun i => Felt.sub (a.coeff i) (b.coeff i)⟩

def eval (x : Fin n → Felt) (a : Form n) : Felt :=
  Felt.fromZMod (Felt.toZMod a.offset +
    ∑ i : Fin n, Felt.toZMod (a.coeff i) * Felt.toZMod (x i))

variable (x : Fin n → Felt)

@[simp] theorem run_const (a : Felt) : (const a).eval x = a := by
  apply MeteredPayment.Progress.inject
  simp [eval,const,show Felt.toZMod 0 = 0 from rfl]

@[simp] theorem run_atom (i : Fin n) : (atom i).eval x = x i := by
  apply MeteredPayment.Progress.inject
  simp [eval,atom,apply_ite Felt.toZMod,show Felt.toZMod 0 = 0 from rfl,
    show Felt.toZMod 1 = 1 from rfl,ite_mul]

@[simp] theorem run_plus (a b : Form n) :
    (a.plus b).eval x = Felt.add (a.eval x) (b.eval x) := by
  apply MeteredPayment.Progress.inject
  simp only [eval,plus,Felt.toZMod_fromZMod,Felt.toZMod_add,add_mul,Finset.sum_add_distrib]
  rw [add_add_add_comm]

@[simp] theorem run_minus (a b : Form n) :
    (a.minus b).eval x = Felt.sub (a.eval x) (b.eval x) := by
  apply MeteredPayment.Progress.inject
  simp only [eval,minus,Felt.toZMod_fromZMod,Felt.toZMod_sub,sub_mul,Finset.sum_sub_distrib]
  rw [sub_add_sub_comm]

#print axioms run_const
#print axioms run_atom
#print axioms run_plus
#print axioms run_minus
end Form
end MeteredOZ.Wide
