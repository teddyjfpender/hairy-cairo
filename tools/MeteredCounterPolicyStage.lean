import MeteredCounterPolicyPlan

/-! The five mutually exclusive CPU continuations. The reply comes from
a distinct deployment. A later failure still includes every earlier
operation in the journal and a successful write in its private run. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter.Callback

inductive Stage where
  | denied | underflow | write | event | success
  deriving DecidableEq

def Stage.bit (st : Stage) : Bool := st != .denied

def Stage.covers (st : Stage) (amount old left : Nat) : Prop :=
  match st with
  | .denied => True
  | .underflow => old < amount
  | .write => amount ≤ old ∧ left < 9900
  | .event => amount ≤ old ∧ 9900 ≤ left ∧ left < 10900
  | .success => amount ≤ old ∧ 10900 ≤ left

def Stage.receipt (st : Stage) (s : World) (amount g left : Nat) : Receipt :=
  match st with
  | .denied => deny s g left
  | .underflow => shortfall s g left
  | .write => noWrite s amount g left
  | .event => noEvent s amount g left
  | .success => debit s amount g left

def Plan.emitting (amount fee : Nat) (t : Route) : Route :=
  (Plan.emit amount (fee-5000)).before {t with data := #[amount]}

def Stage.tail (st : Stage) (amount old left : Nat) : Route :=
  let g := left+100-5000
  let read := Plan.allowed left old
  let write := Plan.write (old-amount) g
  match st with
  | .denied => Plan.denied left
  | .underflow => read.before (Plan.underflow amount old g)
  | .write => read.before (write.before (Plan.failedWrite g))
  | .event => read.before (write.before (Plan.emitting amount g (Plan.failedEvent (g-5000))))
  | .success => read.before (write.before (Plan.emitting amount g (Plan.finish (g-5000))))

def Stage.plan (st : Stage) (s : World) (amount g left : Nat) : Route :=
  Plan.prefixPlan amount (s.get ownerKey) g left st.bit.toNat (st.tail amount (s.get key) left)

def Stage.select (amount old left : Nat) (allow : Bool) : Stage :=
  if !allow then .denied
  else if old < amount then .underflow
  else if left < 9900 then .write
  else if left < 10900 then .event
  else .success

/-- The scheduled route is the exact candidate evaluated by the client. -/
theorem schedule (j : Job) (allow : Bool) (left : Nat) :
    let st := Stage.select j.amount (j.before.get key) left allow
    st.bit = allow ∧ st.covers j.amount (j.before.get key) left ∧
    st.plan j.before j.amount (j.budget-63400) left = Plan.main j left allow.toNat ∧
    st.receipt j.before j.amount (j.budget-63400) left =
      result j.before j.amount j.budget left allow := by
  cases allow
  · exact ⟨rfl,trivial,rfl,rfl⟩
  · simp only [Stage.select,Plan.main,Plan.debit,result,Bool.not_true,
      Bool.false_eq_true,Bool.toNat_true,Nat.one_ne_zero,↓reduceIte]
    split_ifs <;> refine ⟨rfl,?_,rfl,rfl⟩ <;> simp only [Stage.covers] <;> omega

#print axioms schedule
end MeteredCounter.Callback
