import MeteredPaymentClassImage
import MeteredPaymentClassDeploy

/-! The complete Payment interface for these exact executable words, system
sites, nominal signatures and ordered dispatch. Three explicit static checks
remain. The standalone client evaluates all three on the original artifact. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment.History MeteredPayment.Progress MeteredPayment.API

namespace MeteredPayment.Original

/-- No compiler or runner result is a premise of the signature check. -/
theorem signatures : MeteredABI.validate abi ∧ contract.entries = abi.map Prod.fst := by
  exact ⟨by decide +kernel,rfl⟩

def selects (e : Entry) : Bool :=
  decide (contract.entries.filter (fun a => a.kind == e.kind &&
    a.selector == e.selector) = [e]) && e.offset < contract.code.size &&
  contract.sites.all (fun site => site.pc < contract.code.size)

/-- Exhaustive, unambiguous selection in the original class. -/
theorem dispatch (op : Method) : selects op.entry := by
  cases op with
  | deploy => exact (by decide +kernel : selects constructorEntry)
  | balances => exact (by decide +kernel : selects getterEntry)
  | transferFrom => exact (by decide +kernel : selects transfer)

/-- Structural checks for all seven templates, arbitrary transfer traces
and arbitrary constructor and balance traces, respectively. -/
def checked := supported contract && recognized contract && Entries.covered contract

/-- The reusable interface is conditional only on the static class
requirements. A client can also use the derived program and prefix rules
through the 'rules' field without restating static obligations. -/
structure Verified : Prop where
  rules : Rules contract abi
  entries : contract.entries = [getterEntry,transfer,constructorEntry]
  selected : ∀ op : Method, selects op.entry
  typed : MeteredABI.validate abi ∧ contract.entries = abi.map Prod.fst
  safety : ∀ {owner s m a}, Message.accept m contract abi owner s a → Safe m s a
  progress : ∀ {owner s m}, owner < 2^251 → Healthy s → Message.funded m →
    let a := m.propose contract owner s
    m.accept contract abi owner s a ∧ Expected m s a
  authorization : ∀ {owner s m}, owner < 2^251 → Healthy s → Message.funded m →
    ((∃ a, m.accept contract abi owner s a ∧ a.result.outcome.panic = false) ↔ m.Allowed s)
  denial : ∀ {owner s m}, owner < 2^251 → Healthy s → Message.funded m → ¬m.Allowed s →
    (∃ a, m.accept contract abi owner s a ∧ Expected m s a ∧
      a.result.outcome.panic = true ∧ a.result.after = s) ∧
    ∀ a, m.accept contract abi owner s a → a.result.outcome.panic = true ∧ a.result.after = s
  audit : ∀ {owner d a rows t}, Deployment.check d contract abi owner a rows = some t →
    Installed contract abi owner d a rows t
  final_unique : ∀ {owner d a b rows other t u},
    Deployment.check d contract abi owner a rows = some t →
    d.check contract abi owner b other = some u →
    rows.map observed = other.map observed → t = u
  program : ∀ {owner d ms}, owner < 2^251 → Message.funded (Deployment.message d) → ready ms →
    let a := d.message.propose contract owner blank
    let rows := schedule contract owner d.initial ms
    let t := closing d.initial (bills ms)
    d.check contract abi owner a rows = some t ∧ Installed contract abi owner d a rows t ∧
    rows.map Prod.fst = ms ∧ Each Expected blank ((d.message,a)::rows) ∧
    credited (payments rows) = charges d.initial (bills ms)

/-- One result for the original deployed interface. In particular it supplies
an accepted constructor and arbitrarily interleaved live calls, while safety
and settlement apply to other accepted producers too. -/
theorem verified (static : checked) : Verified := by
  obtain ⟨⟨templates,payment⟩,other⟩ :=
    (show (supported contract = true ∧ recognized contract = true) ∧ Entries.covered contract = true by
      simpa only [checked,Bool.and_eq_true] using static)
  have rules : Rules contract abi := ⟨by
    unfold target
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨signatures.1,decide_eq_true signatures.2⟩,templates⟩,payment,other⟩
  exact ⟨rules,ordered,dispatch,signatures,rules.safe,rules.progress,rules.successful_iff,
    rules.denial,rules.installed,rules.final_unique,rules.deploy⟩

#print axioms signatures
#print axioms dispatch
#print axioms verified
end MeteredPayment.Original
