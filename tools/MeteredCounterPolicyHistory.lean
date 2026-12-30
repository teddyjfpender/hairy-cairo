import MeteredCounterPolicySchedule
import MeteredCounterPolicySource

/-! Thread both published worlds through a sequence of actual parent and
child frame checks. The policy image and address of the counter are fixed
for the entire run. Callers, amounts, gas and both caps can vary. -/
namespace MeteredCounter.Source.Live
open HairyCairoSpec
open CairoVM.Contracts.Metered
open MeteredCounter.Callback

structure Worlds where
  parent : World
  child : World

structure Initial (owner : Nat) (s : Worlds) : Prop where
  ownerBound : owner < 2^251
  storage : ∀ kv ∈ s.parent.cells, kv.1 < 2^251 ∧ kv.2 < CairoVM.feltModulus
  policyStorage : ∀ kv ∈ s.child.cells, kv.1 < 2^251 ∧ kv.2 < CairoVM.feltModulus
  distinct : s.parent.get ownerKey ≠ owner
  address : s.parent.get ownerKey < 2^251
  count : s.parent.get key < 2^128

structure Observed where
  outer : Receipt
  inner : Receipt
  published : World

def Observed.after (p : Observed) : Worlds := ⟨p.outer.after,p.published⟩

def job (owner : Nat) (s : Worlds) (c : Call) : Job :=
  ⟨c.caller,owner,s.parent,s.child,c.amount,c.budget,c.parentLimit,c.childLimit⟩

def recorded (allow : Bool) (s : Worlds) (c : Call) : Observed :=
  ⟨expected s.parent c.amount c.budget allow,
    Policy.response allow s.child (childBudget c.budget),s.child⟩

/-- Only the witnesses are hidden. Every byte of both receipts, including
their journals, and the separately settled child are retained. -/
def acceptsPair (owner : Nat) (allow : Bool) (s : Worlds) (c : Call) (p : Observed) :=
  ∃ x : Execution, verify (job owner s c) allow x ∧ x.receipt = p.outer ∧
    x.callback = p.inner ∧ x.policyAfter = p.published

private theorem paired (owner : Nat) (allow : Bool) (s : Worlds) (c : Call) (p : Observed) :
    acceptsPair owner allow s c p ↔
    Ready (job owner s c) allow ∧ p = recorded allow s c := by
  cases p
  rw [acceptsPair,exact_funded]
  simp only [job,recorded,Observed.mk.injEq]

/-- Both the count of calls and the order must agree. The next pair
starts at the actual published worlds, including after a failed event. -/
def Checked (owner : Nat) (allow : Bool) : Worlds → List Call → List Observed → Worlds → Prop
  | s, [], [], t => t = s
  | s, c :: cs, p :: ps, t =>
    acceptsPair owner allow s c p ∧ Checked owner allow p.after cs ps t
  | _, _, _, _ => False

def forecast (allow : Bool) : Worlds → List Call → List Observed × Worlds
  | s, [] => ([],s)
  | s, c :: cs =>
    let p := recorded allow s c
    let t := forecast allow p.after cs
    (p :: t.1,t.2)

/-- A scalar specification of the actual charges, including the child
precharge. A refused emit and a committed emit have different refunds. -/
theorem metering (allow : Bool) (s : Worlds) (c : Call) (funded : 129400 ≤ c.budget) :
    let p := recorded allow s c
    let b := branch allow (s.parent.get key) c
    p.outer.steps = b.steps ∧ p.outer.remaining + b.cost = c.budget ∧
    p.outer.outcome.panic = b.panic ∧ p.inner.steps = 16 := by
  have low : childBudget c.budget - 1570 < 9900 ↔ c.budget < 130870 := by
    unfold childBudget
    omega
  have high : childBudget c.budget - 1570 < 10900 ↔ c.budget < 131870 := by
    unfold childBudget
    omega
  simp only [recorded,expected,result,branch,low,high,Policy.response]
  split <;> try split <;> try split <;> try split
  all_goals
    simp only [Branch.steps,Branch.cost,Branch.panic,deny,Callback.shortfall,noWrite,noEvent,
      Callback.debit,childBudget,true_and,and_true]
    omega

variable {owner : Nat} {s : Worlds} {c : Call} {allow : Bool}

private theorem ready (h : Initial owner s) :
    Ready (job owner s c) allow ↔ c.admits (branch allow (s.parent.get key) c) := by
  constructor
  · intro r
    have cap : (recorded allow s c).outer.steps ≤ c.parentLimit := r.parentCap
    rw [(metering allow s c r.funded).1] at cap
    exact ⟨r.caller,r.amount,r.funded,r.budget,cap,r.childCap⟩
  · rintro ⟨caller,amount,funded,budget,cap,child⟩
    rw [← (metering allow s c funded).1] at cap
    exact ⟨funded,budget,caller,h.ownerBound,h.storage,h.policyStorage,h.distinct,
      h.address,h.count,amount,cap,child⟩

def advance (s : Worlds) (c : Call) (b : Branch) : Worlds :=
  if b = .committed then ⟨committedWorld s.parent c.amount,s.child⟩ else s

private theorem next (allow : Bool) (s : Worlds) (c : Call) (h : 129400 ≤ c.budget) :
    (recorded allow s c).after = advance s c (branch allow (s.parent.get key) c) := by
  simp only [Observed.after,recorded,charge _ _ _ _ h,advance,commits]
  split <;> rfl

private theorem newValue (s : Worlds) (c : Call) :
    (committedWorld s.parent c.amount).get key = s.parent.get key - c.amount := by
  simp [committedWorld,World.get]

private theorem otherValue (s : Worlds) (c : Call) (k : Nat) (other : k ≠ key) :
    (committedWorld s.parent c.amount).get k = s.parent.get k := by
  simp only [committedWorld,World.get,List.lookup,beq_eq_false_iff_ne.mpr other]

private theorem preserved (h : Initial owner s) (c : Call) (b : Branch) :
    Initial owner (advance s c b) ∧
      (advance s c b).parent.get key = nextCount (s.parent.get key) c b := by
  unfold advance nextCount
  split
  · have ownerSlot := otherValue s c ownerKey (by decide)
    refine ⟨⟨h.ownerBound,?_,h.policyStorage,?_,?_,?_⟩,newValue s c⟩
    · intro kv mem
      rcases List.mem_cons.mp mem with eq | rest
      · subst kv
        exact ⟨show key < 2^251 by decide,Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.count)
          (show 2^128 < CairoVM.feltModulus by decide)⟩
      · exact h.storage _ rest
    · exact ownerSlot.symm ▸ h.distinct
    · exact ownerSlot.symm ▸ h.address
    · exact (newValue s c).symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.count
  · exact ⟨h,rfl⟩

/-- Exact existence and uniqueness for a public schedule. No condition
on the intermediate worlds or on private witnesses appears on the right. -/
theorem exact_history (h : Initial owner s) (allow : Bool) (cs : List Call)
    (ps : List Observed) (t : Worlds) :
    Checked owner allow s cs ps t ↔
      admitted allow (s.parent.get key) cs ∧ (ps,t) = forecast allow s cs := by
  induction cs generalizing s ps with
  | nil => cases ps <;> simp [Checked,admitted,forecast]
  | cons c cs ih =>
    cases ps with
    | nil => simp [Checked,forecast]
    | cons p ps =>
      rw [Checked,paired,ready h]
      simp only [admitted,forecast,Prod.mk.injEq,List.cons.injEq]
      constructor
      · rintro ⟨⟨a,rfl⟩,tail⟩
        have step := next allow s c a.2.2.1
        obtain ⟨valid,count⟩ := preserved h c (branch allow (s.parent.get key) c)
        rw [← step] at valid count
        obtain ⟨rest,eq⟩ := (ih valid ps).mp tail
        rw [count] at rest
        exact ⟨⟨a,rest⟩,⟨rfl,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩
      · rintro ⟨⟨a,rest⟩,⟨rfl,eq⟩,post⟩
        have step := next allow s c a.2.2.1
        obtain ⟨valid,count⟩ := preserved h c (branch allow (s.parent.get key) c)
        rw [← step] at valid count
        rw [← count] at rest
        exact ⟨⟨a,rfl⟩,(ih valid ps).mpr ⟨rest,Prod.ext eq post⟩⟩

theorem progress_iff (h : Initial owner s) (allow : Bool) (cs : List Call) :
    (∃ ps t, Checked owner allow s cs ps t) ↔ admitCalls allow (s.parent.get key) cs := by
  rw [admitCalls_iff]
  constructor
  · rintro ⟨ps,t,ok⟩
    exact ((exact_history h allow cs ps t).mp ok).1
  · intro ok
    exact ⟨(forecast allow s cs).1,(forecast allow s cs).2,(exact_history h allow cs _ _).mpr ⟨ok,rfl⟩⟩

/-- A source derivation for every parent receipt, together with the branch,
public budget and exact exclusive step counts of both frames. -/
def Correlates (hash : Contract.Hash) : List Call → List Observed → List Branch → Prop
  | [], [], [] => True
  | c :: cs, p :: ps, b :: bs =>
    runs hash c.amount p.outer ∧ p.outer.outcome.panic = b.panic ∧
    p.outer.remaining + b.cost = c.budget ∧ p.outer.steps = b.steps ∧
    p.inner.steps = 16 ∧ Correlates hash cs ps bs
  | _, _, _ => False

def topic (amount : Nat) := ([decreasedKey],[amount])

def Result (hash : Contract.Hash) (s : Worlds) (cs : List Call) (ps : List Observed)
    (t : Worlds) (r : Summary) : Prop :=
  Correlates hash cs ps r.decisions ∧
  t.parent.get key = r.count ∧
  t.parent.events = s.parent.events ++ r.emitted.map topic ∧
  (∀ k, k ≠ key → t.parent.get k = s.parent.get k) ∧
  t.child = s.child ∧
  r.gas + (ps.map fun p => p.outer.remaining).sum = (cs.map Call.budget).sum ∧
  r.cpu = (ps.map fun p => p.outer.steps + p.inner.steps).sum

private theorem stepEvents (s : Worlds) (c : Call) (b : Branch) (z : Summary) :
    (advance s c b).parent.events ++ z.emitted.map topic =
      s.parent.events ++ (z.prepend c b).emitted.map topic := by
  by_cases h : b = .committed <;> simp [advance,h,committedWorld,Summary.prepend,topic]

private theorem unchanged (s : Worlds) (c : Call) (b : Branch) :
    (advance s c b).child = s.child ∧
    ∀ k, k ≠ key → (advance s c b).parent.get k = s.parent.get k := by
  unfold advance
  split
  · exact ⟨rfl,otherValue s c⟩
  · exact ⟨rfl,fun _ _ => rfl⟩

/-- Total costs are sums over receipts. The child gas is included once
in the parent charge, while the two exclusive CPU counts are added. -/
theorem source_history (hash : Contract.Hash) (h : Initial owner s) {cs : List Call}
    {ps : List Observed} {t : Worlds} (ok : Checked owner allow s cs ps t) :
    selected ∧ Result hash s cs ps t (simulate allow (s.parent.get key) cs) := by
  refine ⟨selects,?_⟩
  induction cs generalizing s ps with
  | nil =>
    cases ps with
    | nil =>
      have eq : t = s := ok
      subst t
      simp [Result,Correlates,simulate]
    | cons => cases ok
  | cons c cs ih =>
    cases ps with
    | nil => cases ok
    | cons p ps =>
      rw [Checked,paired] at ok
      obtain ⟨⟨r,rfl⟩,tail⟩ := ok
      let b := branch allow (s.parent.get key) c
      let z := simulate allow (nextCount (s.parent.get key) c b) cs
      have step := next allow s c r.funded
      obtain ⟨valid,count⟩ := preserved h c b
      have facts := unchanged s c b
      have logs := stepEvents s c b z
      rw [← step] at valid count facts logs
      specialize ih valid tail
      rw [count] at ih
      obtain ⟨corr,finalCount,events,slots,child,gas,cpu⟩ := ih
      obtain ⟨steps,refund,panic,childSteps⟩ := metering allow s c r.funded
      refine ⟨⟨result_runs hash _ _ _ h.count r.amount h.address,panic,refund,steps,childSteps,corr⟩,
        finalCount,events.trans logs,fun k ne => (slots k ne).trans (facts.2 k ne),
        child.trans facts.1,?_,?_⟩
      · change b.cost + z.gas + ((recorded allow s c).outer.remaining +
          (ps.map fun p => p.outer.remaining).sum) = c.budget + (cs.map Call.budget).sum
        change z.gas + _ = _ at gas
        change _ + b.cost = _ at refund
        omega
      · change b.steps + 16 + z.cpu = (recorded allow s c).outer.steps +
          (recorded allow s c).inner.steps + (ps.map fun p => p.outer.steps + p.inner.steps).sum
        rw [steps,childSteps,← cpu]

private theorem length_eq {cs : List Call} {ps : List Observed} {t : Worlds}
    (ok : Checked owner allow s cs ps t) : ps.length = cs.length := by
  induction cs generalizing s ps with
  | nil => cases ps <;> simp_all [Checked]
  | cons c cs ih =>
    cases ps with
    | nil => cases ok
    | cons p ps => exact congrArg Nat.succ (ih (s := p.after) ok.2)

theorem balance_and_cost (hash : Contract.Hash) (h : Initial owner s) {cs : List Call}
    {ps : List Observed} {t : Worlds} (ok : Checked owner allow s cs ps t) :
    let summary := simulate allow (s.parent.get key) cs
    t.parent.get key + summary.emitted.sum = s.parent.get key ∧
    summary.emitted.length = summary.decisions.count .committed ∧
    ps.length = cs.length ∧
    (ps.map fun p => p.outer.steps + p.inner.steps).sum ≤ 145 * cs.length := by
  obtain ⟨ready,_⟩ := (exact_history h allow cs ps t).mp ok
  obtain ⟨_,_,finalCount,_,_,_,_,cpu⟩ := source_history hash h ok
  have head := conservation allow (s.parent.get key) cs
  exact ⟨finalCount ▸ head.1,head.2.1,length_eq ok,cpu ▸ (spending allow _ cs ready).2⟩

#print axioms metering
#print axioms exact_history
#print axioms progress_iff
#print axioms source_history
#print axioms balance_and_cost
end MeteredCounter.Source.Live
