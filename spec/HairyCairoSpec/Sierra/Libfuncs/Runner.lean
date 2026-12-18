import HairyCairoSpec.Sierra.Libfuncs.Prices

/-! # The builtin price pointer in a loaded program

The pointer sits after the runtime RET, at limit + 1. This address is
relative to the actual load base. It never comes from the certificate.
-/

namespace HairyCairoSpec.Sierra

/-- Pointer in the first word after the runner's RET. -/
def RunContext.priceTable (R : RunContext) : Felt :=
  (R.heap (R.limit + 1)).getD 0

/-- Runtime withdrawal or redeposit amount. -/
def RunContext.charge (R : RunContext) (k : Nat) (counts : List Nat) : Nat :=
  Price.total R.heap R.priceTable k (Price.terms counts)

/-- Read the price pointer. -/
def getBuiltinCosts : ExecSem := fun R =>
  { branches := 1
    pre := fun ins => ins = []
    rel := fun b ins outs => b = 0 ∧ ins = [] ∧ outs = [[R.priceTable]] }

/-- Charge the price computed from the runtime table. -/
def pricedWithdrawal (k : Nat) (counts : List Nat) : ExecSem := fun R =>
  let amount := R.charge k counts
  { withdrawGas amount with pre := fun xs => (withdrawGas amount).pre xs ∧ amount < 2 ^ 128 }

theorem pricedWithdrawal_det (k : Nat) (counts : List Nat) (R : RunContext) :
    (pricedWithdrawal k counts R).Deterministic := by
  intro xs b b' ys ys' h r r'
  exact withdrawGas_det (R.charge k counts) xs b b' ys ys' h.1 r r'

/-- A query preserves the original counter and returns its balance
including the priced refund. A redeposit returns only the balance. -/
def pricedRefund (query : Bool) (k : Nat) (counts : List Nat) : ExecSem := fun R =>
  { branches := 1
    pre := fun xs => ∃ gas, xs = [gas]
    rel := fun b xs ys => b = 0 ∧ ∃ g, xs = [[g]] ∧
      let balance := g + Felt.ofNat' (R.charge k counts)
      ys = if query then [[g], [balance]] else [[balance]] }

theorem pricedRefund_det (query : Bool) (k : Nat) (counts : List Nat) (R : RunContext) :
    (pricedRefund query k counts R).Deterministic := by
  rintro _ _ _ _ _ - ⟨rfl, g, rfl, rfl⟩ ⟨rfl, g', eq, rfl⟩
  simp only [List.cons.injEq, and_true] at eq
  subst eq
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
