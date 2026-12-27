import MeteredOZSpendDelegated

/-! An executable, sequential specification on the actual sparse storage
and event log. It even defines overlapping updates. No function below
consults a receipt, hint, execution trace or private auxiliary data. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPayment

namespace MeteredOZ.Spend

def amountAt (s : World) (k : Nat) := s.get k + limb * s.get (k+1)

def readable (s : World) (k : Nat) : Bool := decide (s.get k < limb ∧ s.get (k+1) < limb)

def setPair (s : World) (k v : Nat) : World :=
  {s with cells := (k+1,v / limb) :: (k,v % limb) :: s.cells}

def logEvent (s : World) (topic a b v : Nat) : World :=
  {s with events := s.events ++ [([topic,a,b],[v % limb,v / limb])]}

/-- A failed economic check excludes every accepted success. Passing
the check alone does not mean that a call has enough gas to finish. -/
def sendDecision (s : World) (a b : Nat) (n : Amount) : Option World := do
  guard (a ≠ 0 ∧ b ≠ 0 ∧ readable s (balance a) ∧ n.value ≤ amountAt s (balance a))
  let t := setPair s (balance a) (amountAt s (balance a) - n.value)
  let total := amountAt t (balance b) + n.value
  guard (readable t (balance b) ∧ total < 2^256)
  return logEvent (setPair t (balance b) total) sent a b n.value

def grantDecision (s : World) (a spender value : Nat) : Option World := do
  guard (a ≠ 0 ∧ spender ≠ 0 ∧ value < 2^256)
  return logEvent (setPair s (grant a spender) value) approved a spender value

def chargeDecision (s : World) (a spender : Nat) (n : Amount) : Option World := do
  let left := amountAt s (grant a spender)
  guard (readable s (grant a spender))
  if left = maximum.value then return s
  guard (n.value ≤ left)
  grantDecision s a spender (left - n.value)

def spendDecision (s : World) (a b spender : Nat) (n : Amount) : Option World :=
  (chargeDecision s a spender n).bind fun t => sendDecision t a b n

variable {s t : World} {a b spender k p : Nat} {n x : Amount} {gas : Nat → Nat}
  {rest : List Op}

theorem Amount.lo_eq (x : Amount) : x.value % limb = x.lo.val := by
  have := x.lo.isLt
  simp only [Amount.value,limb,B] at *
  omega

theorem Amount.hi_eq (x : Amount) : x.value / limb = x.hi.val := by
  have := x.lo.isLt
  simp only [Amount.value,limb,B] at *
  omega

theorem read_old (h : replay s (readsAt gas p k x ++ rest) = some t) :
    readable s k ∧ amountAt s k = x.value ∧ replay s rest = some t := by
  simp only [readsAt,List.cons_append,List.nil_append,replay] at h
  split at h
  · next lo =>
    split at h
    · next hi =>
      refine ⟨decide_eq_true (by rw [lo,hi]; exact ⟨x.lo.isLt,x.hi.isLt⟩),?_,h⟩
      rw [amountAt,lo,hi]; rfl
    · contradiction
  · contradiction

theorem write_new (h : replay s (writesAt gas p k x ++ rest) = some t) :
    replay (setPair s k x.value) rest = some t := by
  rw [setPair,x.lo_eq,x.hi_eq]
  exact h

theorem log_new {topic : Nat}
    (h : replay s (publish p topic a b x :: rest) = some t) :
    replay (logEvent s topic a b x.value) rest = some t := by
  rw [logEvent,x.lo_eq,x.hi_eq]
  exact h

theorem replay_grant (ha : a ≠ 0) (hb : spender ≠ 0)
    (h : replay s (permitOps gas p a spender x ++ rest) = some t) :
    ∃ u, grantDecision s a spender x.value = some u ∧ replay u rest = some t := by
  rw [permitOps,List.append_assoc] at h
  have wr := write_new h
  have ev : replay (logEvent _ approved a spender x.value) rest = some t :=
    log_new (x := x) (p := gas (p+14)) wr
  exact ⟨_,by simp [grantDecision,ha,hb,x.lt,-Nat.reducePow],ev⟩

theorem replay_charge (ha : a ≠ 0) (c : Charge n spender)
    (h : replay s (c.ops gas a ++ rest) = some t) :
    ∃ u, chargeDecision s a spender n = some u ∧ replay u rest = some t := by
  cases c with
  | free =>
    obtain ⟨ok,old,tail⟩ := read_old h
    exact ⟨s,by simp [chargeDecision,ok,old],tail⟩
  | paid x y finite eq hb =>
    rw [Charge.ops,List.append_assoc] at h
    obtain ⟨ok,old,tail⟩ := read_old h
    have ne : x.value ≠ maximum.value := fun h => finite (Amount.unique h)
    obtain ⟨u,wrote,last⟩ := replay_grant ha hb tail
    have sub : x.value - n.value = y.value := by omega
    have enough : n.value ≤ x.value := by omega
    exact ⟨u,by simp [chargeDecision,ok,old,ne,enough,sub,wrote],last⟩

theorem replay_send (ha : a ≠ 0) (hb : b ≠ 0) (update : Change n)
    (h : replay s (update.ops gas p a b) = some t) :
    sendDecision s a b n = some t := by
  rw [Change.ops,takeOps,List.append_assoc] at h
  obtain ⟨validA,oldA,debited⟩ := read_old h
  have read := write_new debited
  rw [giveOps,List.append_assoc] at read
  obtain ⟨validB,oldB,credited⟩ := read_old read
  have wr := write_new credited
  have ok := log_new (rest := []) (x := n) (p := gas (p+28+28)) (topic := sent)
    (a := a) (b := b) wr
  have debit := update.debit
  have sub : amountAt s (balance a) - n.value = update.newA.value := by omega
  have enough : n.value ≤ amountAt s (balance a) := by omega
  have add := update.credit
  simp only [replay] at ok
  simpa [sendDecision,ha,hb,validA,enough,sub,validB,oldB,← add,update.newB.lt,-Nat.reducePow] using ok

theorem replay_spend (ha : a ≠ 0) (hb : b ≠ 0) (c : Charge n spender) (update : Change n)
    (h : replay s (c.ops gas a ++ update.ops gas c.stop a b) = some t) :
    spendDecision s a b spender n = some t := by
  obtain ⟨u,consumed,left⟩ := replay_charge ha c h
  rw [spendDecision,consumed]
  exact replay_send ha hb update left

#print axioms replay_grant
#print axioms replay_send
#print axioms replay_spend
end MeteredOZ.Spend
