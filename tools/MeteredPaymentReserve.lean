import MeteredPaymentKernel

/-! Accounting policy for a team allowed to spend a capped grant. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host.Payment
open MeteredPayment MeteredPayment.API MeteredPayment.History MeteredPayment.Original

namespace TeamBudget

/-- A sufficiently funded grant leaves the original private reserve
untouched. This holds on every accepted tag sequence, even with failures. -/
theorem reserve {owner : Nat} {d : Deployment} {openReply : Reply} {rows : List Row}
    {t : World} (ok : d.check contract abi owner openReply rows = some t)
    (bounded : d.grant ≤ d.payer) :
    t.get layout.grant + t.get layout.recipient = d.grant ∧
    t.get layout.payer = d.payer - d.grant + t.get layout.grant := by
  obtain ⟨paid,received,used,_,_⟩ := (closed.audit ok).accounting
  omega

/-- A fresh, constructive policy refusal when there is no remaining grant,
and an independent guarantee about every alternative accepted receipt. -/
theorem no_more {owner who budget limit n : Nat} {s : World}
    (addr : owner < 2^251) (good : Healthy s) (empty : s.get layout.grant = 0)
    (positive : 0 < n) (funded : (⟨who,budget,limit,.transferFrom n⟩ : Message).funded) :
    let m : Message := ⟨who,budget,limit,.transferFrom n⟩
    (∃ a, m.accept contract abi owner s a ∧ Expected m s a ∧
      a.result.outcome.panic = true ∧ a.result.after = s) ∧
    ∀ a, m.accept contract abi owner s a → a.result.outcome.panic = true ∧ a.result.after = s := by
  refine closed.denial addr good funded ?_
  intro permitted
  have within : n ≤ s.get layout.grant := permitted.2.2.2.2.1
  omega

def opening : Deployment := ⟨9,31,17,11,52620,73⟩
def pay (n : Nat) : Message := ⟨31,145500,176,.transferFrom n⟩
def readout : Message := ⟨44,53920,70,.balances⟩
def cycle := [pay 4, readout, pay 8, pay 7, pay 1, readout]

/-- A real constructor, two committed payments, two rejected attempts and
interleaved reads. The leftover 6 cannot be spent by reusing the old grant. -/
theorem completed :
    ∃ a rows t, opening.check contract abi 77 a rows = some t ∧
      rows.map Prod.fst = cycle ∧ credited (payments rows) = [(31,4),(31,7)] ∧
      t.get layout.payer = 6 ∧ t.get layout.recipient = 11 ∧ t.get layout.grant = 0 ∧
      (∃ b, (pay 1).accept contract abi 77 t b ∧ b.result.outcome.panic = true ∧
        b.result.after = t) ∧
      ∀ b, (pay 1).accept contract abi 77 t b →
        b.result.outcome.panic = true ∧ b.result.after = t := by
  obtain ⟨ok,installed,requested,_,charged⟩ := closed.program (owner := 77)
    (d := opening) (ms := cycle) (by decide) (by decide) (by decide)
  have ledger : charges opening.initial (bills cycle) = [(31,4),(31,7)] := by decide +kernel
  rw [ledger] at charged
  have budget := reserve ok (by decide)
  have accounted := installed.accounting
  dsimp only at accounted
  rw [charged] at accounted
  let t := closing opening.initial (bills cycle)
  have payout : t.get layout.recipient = 11 := accounted.2.1
  have kept : t.get layout.grant + t.get layout.recipient = 11 ∧
      t.get layout.payer = 17 - 11 + t.get layout.grant := budget
  have empty : t.get layout.grant = 0 := by omega
  have left : t.get layout.payer = 6 := by omega
  obtain ⟨⟨b,ran,_,failed,back⟩,all⟩ := no_more (owner := 77) (s := t)
    (who := 31) (budget := 145500) (limit := 176) (n := 1) (by decide)
    installed.calls.healthy empty (by decide) (by decide)
  exact ⟨_,_,t,ok,requested,charged,left,payout,empty,⟨b,ran,failed,back⟩,all⟩

#print axioms reserve
#print axioms no_more
#print axioms completed
end TeamBudget
