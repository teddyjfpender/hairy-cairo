import MeteredOZPayDomain

/-! A symbol is admitted in a range cell only with its branch condition.
In particular a negative field difference cannot pass as a u128. -/
open CairoVM CairoVM.Contracts.Metered MeteredPayment MeteredPayment.Progress
open MeteredPrice

namespace MeteredOZ.Pay
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def Narrow (b : Branch) (c : Cell) : Prop :=
  ∀ x, Fits b x → ∃ f : Felt, c.eval x = .felt f ∧ f.val < B

private theorem num (n : Nat) (h : n < B) :
    ∃ f : Felt, Value.felt (Felt.ofNat n) = .felt f ∧ f.val < B :=
  ⟨_,rfl,(Nat.mod_le _ feltModulus).trans_lt h⟩

def checkWord (b : Branch) : (c : Cell) → Test (Narrow b c)
  | .fixed (.felt f) => do
    let ⟨ok⟩ ← ensure (f.val < B)
    return ⟨fun _ _ => ⟨f,rfl,ok⟩⟩
  | .sym .payer => some ⟨fun _ h => num _ h.ready.payer⟩
  | .sym .recipient => some ⟨fun _ h => num _ h.ready.recipient⟩
  | .sym .grant => some ⟨fun _ h => num _ h.ready.grant⟩
  | .sym .amount => some ⟨fun _ h => num _ h.ready.amount⟩
  | .sym .debit => do
    let ⟨ok⟩ ← ensure (¬b.route.panic)
    return ⟨by
      intro x h
      have ne : b.route ≠ .quota := by intro e; rw [e] at ok; contradiction
      have le : x.amount ≤ x.payer := Nat.le_of_not_lt (fun a => ok ((h.debit ne).mp a))
      rw [Cell.eval,Term.eval,diff_nat le]
      exact num _ ((Nat.sub_le _ _).trans_lt h.ready.payer)⟩
  | .sym .remainder => do
    let ⟨ok⟩ ← ensure (b.route.finite ∧ b.route ≠ .quota)
    return ⟨by
      intro x h
      have le : x.amount ≤ x.grant := Nat.le_of_not_lt (fun a => ok.2 ((h.allowance ok.1).mp a))
      rw [Cell.eval,Term.eval,diff_nat le]
      exact num _ ((Nat.sub_le _ _).trans_lt h.ready.grant)⟩
  | .sym .credit => do
    let ⟨ok⟩ ← ensure (¬b.route.panic ∧ ¬b.carry)
    return ⟨fun _ h => num _ (Nat.lt_of_not_le (fun e => ok.2 ((h.credit ok.1).mp e)))⟩
  | .sym .lowDebit => do
    let ⟨ok⟩ ← ensure (b.route.panic ∧ b.route ≠ .quota)
    return ⟨by
      intro x h
      have a := (h.debit ok.2).mpr ok.1
      exact num (B+x.payer-x.amount) (by unfold B; omega)⟩
  | .sym .lowGrant => do
    let ⟨ok⟩ ← ensure (b.route = .quota)
    return ⟨by
      intro x h
      have a := (h.allowance (by rw [ok]; rfl)).mpr ok
      exact num (B+x.grant-x.amount) (by unfold B; omega)⟩
  | .sym .lowCredit => some ⟨by
      intro x h
      have a := h.ready.amount
      have r := h.ready.recipient
      exact num (x.recipient+x.amount-B) (by omega)⟩
  | _ => none

def narrow (b : Branch) (c : Cell) := (checkWord b c).isSome

theorem narrow_ok {b : Branch} {x : Data} (fit : Fits b x) {c : Cell} (ok : narrow b c) :
    ∃ f : Felt, c.eval x = .felt f ∧ f.val < B :=
  ((checkWord b c).get ok).down x fit

#print axioms narrow_ok
end MeteredOZ.Pay
