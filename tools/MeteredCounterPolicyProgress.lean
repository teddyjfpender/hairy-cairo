import MeteredCounterPolicyCPU
import MeteredCounterPolicyJournal
import MeteredCounterPolicyHost
import MeteredCounterPolicyChild

/-! Exact reachability of both deployed Boolean policies. No premise
mentions a witness, trace, hidden host result or past successful run.
This is a two-frame testing ABI theorem. It assumes the caller selected
the original counter and the declared policy in the initial worlds. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

/-- Public data accepted by this profile. The caps are exclusive CPU
counts. Gas is the parent's testing budget including all precharges. -/
structure Ready (j : Job) (allow : Bool) : Prop where
  funded : 129400 ≤ j.budget
  budget : j.budget < 2^64
  caller : j.caller < 2^251
  owner : j.owner < 2^251
  storage : ∀ kv ∈ j.before.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus
  policyStorage : ∀ kv ∈ j.policyBefore.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus
  distinct : j.before.get ownerKey ≠ j.owner
  address : j.before.get ownerKey < 2^251
  value : j.before.get key < 2^128
  amount : j.amount < 2^128
  parentCap : (expected j.before j.amount j.budget allow).steps ≤ j.parentLimit
  childCap : 16 ≤ j.childLimit

variable {j : Job} {allow : Bool}
local notation "main" => invoke j.caller j.owner j.before j.amount j.budget
local notation "callee" => Policy.query allow j.owner (j.before.get ownerKey) j.policyBefore
  (childBudget j.budget)
local notation "chargeLeft" => childBudget j.budget-1570
local notation "rcpt" => expected j.before j.amount j.budget allow
local notation "reply" => Policy.response allow j.policyBefore (childBudget j.budget)
local notation "run" => proposal j allow

/-- Name the source world before considering the rule for the second
read. This avoids expanding the lookup on a symbolic request. -/
private theorem journal {q : Request} {s : World} {st : Stage} {amount owner g left : Nat}
    (eq : q.before = s) (addr : q.ctx.address = owner) (live : q.ctx.emptyDeployments = false)
    (valid : s.get key < 2^128) (fits : amount < 2^128) (address : s.get ownerKey < 2^251)
    (distinct : s.get ownerKey ≠ owner) (bound : g < 2^64) (funds : 66000 ≤ g)
    (low : 4900 ≤ left) (cost : left ≤ g-5000-51000)
    (how : st.covers amount (s.get key) left) :
    (st.plan s amount g left).Issued q external228 (st.receipt s amount g left) := by
  subst s owner
  exact transcript valid fits address live distinct bound funds low cost how

-- Compose all five paths at the exact public step cap. The kernel
-- compares the concrete plan with its two-frame witness projection.
set_option maxHeartbeats 350000 in
private theorem parentFrame (h : Ready j allow) :
    frame {(main) with stepLimit := j.parentLimit} external228 rcpt (run).main := by
  have auth : (main).valid external228 :=
    valid_iff.mpr ⟨h.caller,h.owner,h.budget,h.storage⟩
  have budget := h.budget
  have paid := h.funded
  let left := chargeLeft
  let g := j.budget-63400
  let st := Stage.select j.amount (j.before.get key) left allow
  have low : 4900 ≤ left := by unfold left childBudget; omega
  have price : left+35060 ≤ j.budget := by unfold left childBudget; omega
  have cost : left ≤ g-5000-51000 := by unfold left childBudget g; omega
  have bound : g < 2^64 := by unfold g; omega
  have high : left < 2^64 := by omega
  have cap := h.parentCap
  obtain ⟨_,how,path,res⟩ := schedule j allow left
  change st.receipt j.before j.amount g left = rcpt at res
  change st.plan j.before j.amount g left = Plan.main j left allow.toNat at path
  change frame {(main) with stepLimit := j.parentLimit} external228 rcpt
    ((Plan.main j left allow.toNat).fixture main external228 rcpt)
  rw [← res,← path]
  rw [← res] at cap
  have ready := host (st := st) (g := g) (left := left) auth h.amount h.value h.address paid rfl price how
    (walked (q := main) (st := st) (s := j.before) (amount := j.amount) rfl h.amount h.value h.address
      bound high how)
    (journal (q := main) (st := st) (s := j.before) (amount := j.amount) rfl rfl rfl
      h.value h.amount h.address h.distinct bound
      (by unfold g; omega) low cost how)
  exact (frame_limit ready j.parentLimit).mpr cap

private theorem policyFrame (h : Ready j allow) :
    Metered.check {(callee) with stepLimit := j.childLimit} Policy.method reply (run).child := by
  have auth : (callee).valid Policy.method :=
    Policy.valid_iff.mpr ⟨h.owner,h.address,(Nat.sub_le ..).trans_lt h.budget,h.policyStorage⟩
  have paid : 10000 ≤ childBudget j.budget := by
    have := h.funded
    unfold childBudget
    omega
  have child := (Bool.and_eq_true_iff.mp (Child.complete auth paid)).2
  exact Bool.and_eq_true_iff.mpr ⟨rfl,(frame_limit child j.childLimit).mpr h.childCap⟩

private theorem linked (paid : 129400 ≤ j.budget) :
    (rcpt).ops.filter Op.edge = [invocation callee reply] := by
  have gas : childBudget j.budget+51000 = j.budget-63400-5000 := by unfold childBudget; omega
  simp only [expected,result,invocation,Policy.query,Policy.response,gas]
  cases allow <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  all_goals first | rfl | split_ifs <;> rfl

/-- The concrete witness builder succeeds for all public data in scope,
including policy denial, arithmetic panic and either syscall failure. -/
theorem progress (h : Ready j allow) : verify j allow run := by
  have settled : j.policyBefore = settle j.policyBefore (reply).after (rcpt).outcome := by
    simp [Policy.response,settle]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨h.funded,h.value,h.amount,h.address⟩,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨parentFrame h,policyFrame h⟩,
      decide_eq_true ⟨rfl,rfl,rfl,h.distinct,linked h.funded,settled,rfl,rfl⟩⟩⟩

/-- In particular neither insufficient funding nor a short step cap
admits a paired receipt. Below child admission a standalone parent
panic lies outside this two-frame interface. -/
theorem ready_of {x : Execution} (ok : verify j allow x) : Ready j allow := by
  obtain ⟨supported,both⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨funded,valid,fits,address⟩ := of_decide_eq_true supported
  obtain ⟨⟨_,pc⟩,⟨_,cc⟩,_⟩ := pair_sound both
  have p : (main).valid external228 := pc.valid
  have a : (callee).valid Policy.method := cc.valid
  obtain ⟨caller,owner,budget,storage⟩ := valid_iff.mp p
  have policyStorage := (Policy.valid_iff.mp a).2.2.2
  obtain ⟨outer,inner,_,_,distinct,cap,limit⟩ := exact_pair ok
  rw [outer] at cap
  rw [inner] at limit
  exact ⟨funded,budget,caller,owner,storage,policyStorage,distinct,address,valid,fits,cap,limit⟩

/-- Characterize publicly observable behavior without exposing the
builder's private memory layout. Both receipts include the full ordered
journal and poststate. Publication is a separate check of the child. -/
theorem exact_funded (j : Job) (allow : Bool) (parent child : Receipt) (published : World) :
    (∃ x : Execution, verify j allow x ∧ x.receipt = parent ∧ x.callback = child ∧
      x.policyAfter = published) ↔
    Ready j allow ∧ parent = expected j.before j.amount j.budget allow ∧
      child = Policy.response allow j.policyBefore (childBudget j.budget) ∧
      published = j.policyBefore := by
  constructor
  · rintro ⟨x,ok,rfl,rfl,rfl⟩
    obtain ⟨parent,child,post,_⟩ := exact_pair ok
    exact ⟨ready_of ok,parent,child,post⟩
  · rintro ⟨h,rfl,rfl,rfl⟩
    exact ⟨proposal j allow,progress h,rfl,rfl,rfl⟩

#print axioms progress
#print axioms ready_of
#print axioms exact_funded
end MeteredCounter.Callback
