import MeteredPaymentValues

/-! Check operand triples once for all concrete inputs on a path. No generated
trace may supply a new equation. The closed table below proves exactly the
arithmetic used by the validator, in the VM field. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


theorem fromOption {α ε : Type} {act : Except ε α} {a : α}
    (h : act.toOption = some a) : act = .ok a := by
  cases act <;> simp_all [Except.toOption]

def Adds (p : Path) (d a b : Cell) :=
  ∀ x, Ready p x → (a.eval x).add (b.eval x) = .ok (d.eval x)

private theorem wordSum {a b c : Felt} (sum : Felt.add a b = c) :
    Value.add (.felt a) (.felt b) = .ok (.felt c) :=
  congrArg (fun f => Except.ok (Value.felt f)) sum

def sum (p : Path) (d a b : Cell) : Test (Adds p d a b) := do
  match d,a,b with
  | .fixed u,.fixed v,.fixed w =>
    let ⟨ok⟩ ← ensure ((v.add w).toOption = some u)
    return ⟨fun _ _ => fromOption ok⟩
  | .sym (.spent n),.sym (.spent m),.fixed w =>
    let ⟨ok⟩ ← ensure (n ≤ m ∧ m ≤ p.prepay ∧ w = word (m-n))
    return ⟨by
      intro x h
      rw [ok.2.2]
      have := h.paid
      exact wordSum (add_nat (a := x.budget-m) (b := m-n)
        (c := x.budget-n) (by omega))⟩
  | .sym .spender,.sym .scaled,.sym .low =>
    return ⟨fun x _ => wordSum (splitExact x)⟩
  | .sym .biased,.sym .low,.fixed w =>
    let ⟨ok⟩ ← ensure (w = word bias)
    return ⟨by
      subst w
      exact fun x _ => wordSum (add_nat (a := x.spender % limb) (b := bias) rfl)⟩
  | .sym .caller,.sym .gap,.sym .spender =>
    return ⟨fun x _ => wordSum (diff_add x.caller x.spender)⟩
  | .sym .payer,.sym .debit,.sym .amount =>
    return ⟨fun x _ => wordSum (diff_add x.payer x.amount)⟩
  | .sym .grant,.sym .remainder,.sym .amount =>
    return ⟨fun x _ => wordSum (diff_add x.grant x.amount)⟩
  | .sym .credit,.sym .recipient,.sym .amount =>
    return ⟨fun x _ => wordSum (add_nat (a := x.recipient) (b := x.amount) rfl)⟩
  | .sym .lowDebit,.sym .debit,.fixed w =>
    let ⟨ok⟩ ← ensure (w = word B)
    return ⟨by
      subst w
      exact fun x h => wordSum (bump (a := x.payer) h.amount)⟩
  | .sym .lowGrant,.sym .remainder,.fixed w =>
    let ⟨ok⟩ ← ensure (w = word B)
    return ⟨by
      subst w
      exact fun x h => wordSum (bump (a := x.grant) h.amount)⟩
  | .sym .credit,.sym .lowCredit,.fixed w =>
    let ⟨ok⟩ ← ensure (p = .overflow ∧ w = word B)
    return ⟨by
      obtain ⟨rfl,rfl⟩ := ok
      exact fun x h => wordSum (add_nat (Nat.sub_add_cancel (overflowed h)))⟩
  | _,_,_ => none

def calculates (p : Path) (i : DecodedInstruction) (d a b : Cell) :
    Test (∀ x, Ready p x →
      Execution.Base.result i (a.eval x) (b.eval x) = .ok (some (d.eval x))) := do
  if copy : i.res = .op1 then
    let ⟨ok⟩ ← ensure (b = d)
    return ⟨by
      subst b
      simp [Execution.Base.result,copy]⟩
  if plus : i.res = .add then
    let ⟨eqn⟩ ← sum p d a b
    return ⟨by
      intro x h
      simp only [Execution.Base.result,plus,eqn x h]
      rfl⟩
  let ⟨times⟩ ← ensure (i.res = .mul ∧ d = .sym .scaled ∧ a = .sym .high ∧ b = .fixed (word limb))
  return ⟨by
    obtain ⟨op,rfl,rfl,rfl⟩ := times
    intro x _
    simp only [Execution.Base.result,op,Cell.eval,Term.eval,word,Value.mul,product]
    rfl⟩

#print axioms fromOption
end MeteredPayment.Progress
