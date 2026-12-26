import MeteredPayment

/-! Finite symbolic words for a constructive existence theorem. Only values
vary. Addresses, control and the immutable program are checked separately.
Failed arithmetic uses genuine field differences before the range check. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


inductive Path where
  | init | balances | success | wrong | funds | overflow | allowance
  deriving DecidableEq, Repr

/-- The construction uses the full ABI ranges and permits zero amounts. -/
structure Data where
  caller : Nat
  address : Nat
  spender : Nat
  payer : Nat
  recipient : Nat
  grant : Nat
  amount : Nat
  budget : Nat

def Path.prepay : Path → Nat
  | .init => 52620
  | .balances => 53920
  | _ => 145500

def Path.select (x : Data) : Path :=
  if x.caller ≠ x.spender then .wrong
  else if x.payer < x.amount then .funds
  else if B ≤ x.recipient + x.amount then .overflow
  else if x.grant < x.amount then .allowance
  else .success

structure Ready (p : Path) (x : Data) : Prop where
  caller : x.caller < 2^251
  owner : x.address < 2^251
  spender : x.spender < 2^251
  payer : x.payer < B
  recipient : x.recipient < B
  grant : x.grant < B
  amount : x.amount < B
  budget : x.budget < 2^64
  paid : p.prepay ≤ x.budget
  branch : p = .init ∨ p = .balances ∨ p = Path.select x

abbrev limb := 2^123
abbrev bias := 2^128 - 2^123

inductive Term where
  | caller | owner | spender | payer | recipient | grant | amount
  | spent (n : Nat) | high | low | scaled | biased | gap
  | debit | credit | remainder | lowDebit | lowCredit | lowGrant
  deriving DecidableEq, Repr

def diff (a b : Nat) : Felt := Felt.sub (Felt.ofNat a) (Felt.ofNat b)

def Term.eval (x : Data) : Term → Felt
  | .caller => Felt.ofNat x.caller
  | .owner => Felt.ofNat x.address
  | .spender => Felt.ofNat x.spender
  | .payer => Felt.ofNat x.payer
  | .recipient => Felt.ofNat x.recipient
  | .grant => Felt.ofNat x.grant
  | .amount => Felt.ofNat x.amount
  | .spent n => Felt.ofNat (x.budget-n)
  | .high => Felt.ofNat (x.spender / limb)
  | .low => Felt.ofNat (x.spender % limb)
  | .scaled => Felt.ofNat (x.spender / limb * limb)
  | .biased => Felt.ofNat (x.spender % limb + bias)
  | .gap => diff x.caller x.spender
  | .debit => diff x.payer x.amount
  | .credit => Felt.ofNat (x.recipient+x.amount)
  | .remainder => diff x.grant x.amount
  | .lowDebit => Felt.ofNat (B+x.payer-x.amount)
  | .lowGrant => Felt.ofNat (B+x.grant-x.amount)
  | .lowCredit => Felt.ofNat (x.recipient+x.amount-B)

inductive Cell where
  | fixed (v : Value)
  | sym (t : Term)
  deriving DecidableEq

def Cell.eval (x : Data) : Cell → Value
  | .fixed v => v
  | .sym t => .felt (t.eval x)

theorem inject {a b : Felt} (e : Felt.toZMod a = Felt.toZMod b) : a = b := e

theorem diff_nat {a b : Nat} (h : b ≤ a) : diff a b = Felt.ofNat (a-b) := by
  apply inject
  simp only [diff,Felt.toZMod_sub,Felt.toZMod_ofNat,Nat.cast_sub h]

theorem gap_zero {p : Path} (x : Data) (ready : Ready p x) (entered : p ≠ .init ∧ p ≠ .balances) : diff x.caller x.spender = 0 ↔ p ≠ .wrong := by
  have ca : x.caller < feltModulus := ready.caller.trans (by decide)
  have sp : x.spender < feltModulus := ready.spender.trans (by decide)
  have eq : diff x.caller x.spender = 0 ↔ x.caller = x.spender := by
    change Felt.toZMod (diff _ _) = 0 ↔ _
    rw [diff,Felt.toZMod_sub,sub_eq_zero]
    change Felt.ofNat _ = Felt.ofNat _ ↔ _
    simp [Fin.ext_iff,Felt.ofNat,Nat.mod_eq_of_lt ca,Nat.mod_eq_of_lt sp]
  rw [eq]
  obtain ⟨notInit,notView⟩ := entered
  rcases ready.branch with hp | hp | hp
  · contradiction
  · contradiction
  · rw [hp]
    unfold Path.select
    split_ifs <;> simp_all

theorem add_nat {a b c : Nat} (h : a+b=c) :
    Felt.add (Felt.ofNat a) (Felt.ofNat b) = Felt.ofNat c := by
  apply inject
  simp only [Felt.toZMod_add,Felt.toZMod_ofNat,← h,Nat.cast_add]

theorem diff_add (a b : Nat) : Felt.add (diff a b) (Felt.ofNat b) = Felt.ofNat a := by
  apply inject
  simp only [Felt.toZMod_add,diff,Felt.toZMod_sub,sub_add_cancel]

theorem bump {a b : Nat} (h : b < B) :
    Felt.add (diff a b) (Felt.ofNat B) = Felt.ofNat (B+a-b) := by
  apply inject
  simp only [Felt.toZMod_add,diff,Felt.toZMod_sub,Felt.toZMod_ofNat,
    Nat.cast_sub (show b ≤ B+a by omega),Nat.cast_add]
  rw [add_comm,← add_sub_assoc]

theorem product (x : Data) :
    Felt.mul (Felt.ofNat (x.spender / limb)) (Felt.ofNat limb) =
      Felt.ofNat (x.spender / limb * limb) := by
  apply inject
  simp only [Felt.toZMod_mul,Felt.toZMod_ofNat,Nat.cast_mul]

theorem splitExact (x : Data) :
    Felt.add (Felt.ofNat (x.spender / limb * limb)) (Felt.ofNat (x.spender % limb)) =
      Felt.ofNat x.spender := by
  apply add_nat
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem overflowed {x : Data} (ready : Ready .overflow x) : B ≤ x.recipient + x.amount := by
  obtain (_ | _ | e) := ready.branch
  · contradiction
  · contradiction
  unfold Path.select at e
  split_ifs at e
  assumption

#print axioms diff_nat
#print axioms gap_zero
#print axioms add_nat
#print axioms diff_add
#print axioms bump
#print axioms product
#print axioms splitExact
#print axioms overflowed
end MeteredPayment.Progress
