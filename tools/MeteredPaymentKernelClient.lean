import MeteredPaymentKernel

/-! A downstream client of the closed result. No hypothesis here supplies
the static checker result, an execution generator or favorable hints. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host.Payment
open MeteredPayment MeteredPayment.API MeteredPayment.History MeteredPayment.Original
open MeteredPaymentKernel

namespace PaymentKernelClient

/-- Read off both funding limits and conservation from an arbitrary accepted
deployed history, including failed requests and interleaved observations. -/
theorem settled {owner : Nat} {d : Deployment} {a : Reply} {rows : List Row} {t : World}
    (ok : d.check contract abi owner a rows = some t) :
    let paid := total (credited (payments rows))
    paid ≤ d.grant ∧ paid ≤ d.payer ∧ t.get layout.payer + t.get layout.recipient = d.payer := by
  obtain ⟨debit,credit,grant,_,_⟩ := (closed.audit ok).accounting
  dsimp only
  omega

/-- Wrong-spender denial has a checked witness and no accepted alternative
can charge the account. The caller may submit a zero payment. -/
theorem denied {owner who gas limit amount : Nat} {s : World}
    (ownerOK : owner < 2^251) (state : Healthy s)
    (funded : (⟨who,gas,limit,.transferFrom amount⟩ : Message).funded)
    (wrong : who ≠ s.get layout.spender) :
    let m : Message := ⟨who,gas,limit,.transferFrom amount⟩
    (∃ a, m.accept contract abi owner s a ∧ Expected m s a ∧
      a.result.outcome.panic = true ∧ a.result.after = s) ∧
    ∀ a, m.accept contract abi owner s a → a.result.outcome.panic = true ∧ a.result.after = s :=
  closed.denial ownerOK state funded (fun allowed => wrong allowed.2.1)

/-- The final word cannot be replaced by zero in the certified index. -/
theorem final_word : indexed.atPC 1281 ≠ some (Felt.ofNat 0) := by decide +kernel

/-- Both JNZ successors must be checked, including the zero-cell fact on fallthrough. -/
theorem branches : traverse goal 1 ⟨0,7,7,[],[]⟩ =
    some [⟨7,8,7,[],[]⟩,⟨2,8,7,[],[.lit 7 0]⟩] := by decide +kernel

theorem omitted : traverse goal 1 ⟨0,7,7,[],[]⟩ ≠ some [⟨7,8,7,[],[]⟩] := by
  rw [branches]
  simp

/-- A proposed move to PC 8 fails the actual first CPU step. -/
theorem bad_step :
    (Progress.step .wrong (Progress.tape .wrong contract) (image contract).size (initial transfer)
      ⟨⟨0,8⟩,8,7⟩).isSome = false := by
  rw [sameTape,image,Array.size_push,size]
  decide +kernel

#print axioms settled
#print axioms denied
#print axioms final_word
#print axioms branches
#print axioms omitted
#print axioms bad_step
end PaymentKernelClient
