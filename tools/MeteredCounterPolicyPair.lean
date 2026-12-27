import MeteredCounterPolicyCore

/-! A receipt-level checker for a distinct deployed policy. The caller
chooses both pre-states and step caps, and (for the concrete instance)
which of two compiled policies is deployed. No private cell can change
that choice. A refused check is not a panic or a false policy response. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

/-- The caller has already selected the original class and established
the initial worlds externally. This is the Cairo 2.22.0 testing ABI. -/
structure Job where
  caller : Nat
  owner : Nat
  before : World
  policyBefore : World
  amount : Nat
  budget : Nat
  parentLimit : Nat := 4096
  childLimit : Nat := 4096

/-- A candidate has no power to specify addresses, selector or calldata. -/
structure Execution where
  receipt : Receipt
  callback : Receipt
  policyAfter : World
  main : Witness
  child : Witness

def Job.supported (j : Job) : Bool :=
  decide (129400 ≤ j.budget ∧ j.before.get key < 2^128 ∧
    j.amount < 2^128 ∧ j.before.get ownerKey < 2^251)

def Job.parent (j : Job) (run : Execution) : Evidence :=
  let q := invoke j.caller j.owner j.before j.amount j.budget
  ⟨{q with stepLimit := j.parentLimit},external228,run.receipt,run.main⟩

def Job.callee (j : Job) (cls : Class) (e : Entry) (run : Execution) : Evidence :=
  let q : Request := ⟨.cairoTesting222,cls,.external,
    ⟨j.owner,j.before.get ownerKey,delegatedSelector,false⟩,#[],
    childBudget j.budget,j.policyBefore,j.childLimit⟩
  ⟨q,e,run.callback,run.child⟩

/-- A reusable guarded interface. A consumer selecting another class must
bind it and its entry to their expected deployment. Only a single bit with
the necessary remaining gas is accepted. This checks both frames. -/
def verifyWith (j : Job) (cls : Class) (e : Entry) (allow : Bool) (run : Execution) : Bool :=
  j.supported &&
  decide (run.callback.outcome = ⟨false,[allow.toNat]⟩ ∧ (allow → 4900 ≤ run.callback.remaining)) &&
  pair (j.parent run) (j.callee cls e run) run.policyAfter

/-- The concrete check takes the expected policy from the user. Here the
reply and gas are proved from the child's code without a response gate. -/
def verify (j : Job) (allow : Bool) (run : Execution) : Bool :=
  j.supported && pair (j.parent run) (j.callee (Policy.policy allow) Policy.method run) run.policyAfter

variable {j : Job} {allow : Bool} {run : Execution} {cls : Class} {e : Entry}

/-- An arbitrary checked policy can also make writes. They are settled
with the parent's panic flag, independently of the authorization bit. -/
theorem authorized (ok : verifyWith j cls e allow run) :
    run.receipt = result j.before j.amount j.budget run.callback.remaining allow ∧
    run.policyAfter = settle j.policyBefore run.callback.after run.receipt.outcome ∧
    j.before.get ownerKey ≠ j.owner ∧
    run.receipt.steps ≤ j.parentLimit ∧ run.callback.steps ≤ j.childLimit := by
  obtain ⟨h,both⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨domain,conditions⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨funded,valid,fits,address⟩ := of_decide_eq_true domain
  obtain ⟨answer,gas⟩ := of_decide_eq_true conditions
  obtain ⟨⟨_,pc⟩,⟨_,cc⟩,_,_,_,_,distinct,edge,settled,_⟩ := pair_sound both
  have aligned : run.receipt.ops.filter Op.edge =
      [route j.before (j.budget-63400) run.callback.remaining allow] := by
    have charge : childBudget j.budget+51000 = j.budget-63400-5000 := by
      unfold childBudget
      omega
    simpa [invocation,Job.parent,Job.callee,answer,route,outgoing,charge] using edge
  have parent := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both).1).1
  exact ⟨fromEdge (q := (j.parent run).request) (amount := j.amount) rfl rfl rfl
    funded gas valid fits address parent aligned,settled,distinct,pc.count.2,cc.count.2⟩

/-- Attaching the actual two compiled policies forces the exact response
and discharges the remaining-gas obligation at every admitted callback. -/
theorem policy (ok : verify j allow run) :
    run.callback = Policy.response allow j.policyBefore (childBudget j.budget) ∧
    verifyWith j (Policy.policy allow) Policy.method allow run := by
  obtain ⟨domain,both⟩ := Bool.and_eq_true_iff.mp ok
  have child := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both).1).2
  have exactChild := Policy.unique (caller := j.owner) (addr := j.before.get ownerKey)
    (s := j.policyBefore) (budget := childBudget j.budget) (limit := j.childLimit)
    (r := run.callback) (allow := allow) (w := run.child) (Bool.and_eq_true_iff.mp child).2
  refine ⟨exactChild,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨domain,decide_eq_true ?_⟩,both⟩⟩
  rw [exactChild]
  have funded : 129400 ≤ j.budget := (of_decide_eq_true domain).1
  exact ⟨rfl,fun _ => by change j.budget-119400-1570 ≥ 4900; omega⟩

/-- All accepted pairs, even with adversarial hints, have these precise
receipts and final states. A false reply is successful but has no effect.
An underflow or post-write event failure cancels the whole update. -/
theorem exact_pair (ok : verify j allow run) :
    run.receipt = expected j.before j.amount j.budget allow ∧
    run.callback = Policy.response allow j.policyBefore (childBudget j.budget) ∧
    run.policyAfter = j.policyBefore ∧
    run.receipt.after =
      (if allow ∧ j.amount ≤ j.before.get key ∧ 131870 ≤ j.budget
       then committedWorld j.before j.amount else j.before) ∧
    j.before.get ownerKey ≠ j.owner ∧
    run.receipt.steps ≤ j.parentLimit ∧ run.callback.steps ≤ j.childLimit := by
  obtain ⟨child,typed⟩ := policy ok
  obtain ⟨parent,settled,rest⟩ := authorized typed
  rw [child] at parent settled
  have paid : 129400 ≤ j.budget := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  refine ⟨parent,child,?_,?_,rest⟩
  · simpa [Policy.response,settle] using settled
  · rw [parent]; exact charge _ _ _ _ paid

#print axioms authorized
#print axioms policy
#print axioms exact_pair
end MeteredCounter.Callback
