/-! A public specification for finite sequences of decreases on one
counter with one of the two compiled Boolean policies. It uses only
inputs, the initial count and the choice of deployment. In particular
admission never asks for a receipt, CPU witness or intermediate world. -/
namespace MeteredCounter.Source.Live

structure Call where
  caller : Nat
  amount : Nat
  budget : Nat
  parentLimit : Nat := 129
  childLimit : Nat := 16
  deriving DecidableEq

inductive Branch where
  | denied
  | underflow
  | failedWrite
  | failedEvent
  | committed
  deriving DecidableEq, Repr

/-- Only meaningful after admission. In particular a missing child
cannot count as a denial. Arithmetic failure precedes the write attempt. -/
def branch (allow : Bool) (balance : Nat) (c : Call) : Branch :=
  if !allow then .denied
  else if balance < c.amount then .underflow
  else if c.budget < 130870 then .failedWrite
  else if c.budget < 131870 then .failedEvent
  else .committed

def Branch.steps : Branch → Nat
  | .denied => 78
  | .underflow | .failedWrite => 101
  | .failedEvent => 128
  | .committed => 129

/-- Testing gas consumed by the whole call, including the child. -/
def Branch.cost : Branch → Nat
  | .denied => 85910
  | .underflow | .failedWrite => 125870
  | .failedEvent => 130870
  | .committed => 131860

def Branch.panic : Branch → Bool
  | .denied | .committed => false
  | _ => true

def Call.admits (c : Call) (b : Branch) : Prop :=
  c.caller < 2^251 ∧ c.amount < 2^128 ∧ 129400 ≤ c.budget ∧ c.budget < 2^64 ∧
    b.steps ≤ c.parentLimit ∧ 16 ≤ c.childLimit

def nextCount (balance : Nat) (c : Call) (b : Branch) :=
  if b = .committed then balance - c.amount else balance

/-- A low cap on a later call is assessed using the count at that
position, including rollback of every earlier panic. -/
def admitted (allow : Bool) : Nat → List Call → Prop
  | _, [] => True
  | n, c :: cs =>
    let b := branch allow n c
    c.admits b ∧ admitted allow (nextCount n c b) cs

/-- Executable check used before constructing either VM frame. -/
def admitCalls (allow : Bool) : Nat → List Call → Bool
  | _, [] => true
  | n, c :: cs =>
    let b := branch allow n c
    decide (c.caller < 2^251 ∧ c.amount < 2^128 ∧ 129400 ≤ c.budget ∧ c.budget < 2^64 ∧
      b.steps ≤ c.parentLimit ∧ 16 ≤ c.childLimit) && admitCalls allow (nextCount n c b) cs

theorem admitCalls_iff (allow : Bool) (n : Nat) (cs : List Call) :
    admitCalls allow n cs ↔ admitted allow n cs := by
  induction cs generalizing n with
  | nil => exact iff_of_true rfl trivial
  | cons c cs ih => simp only [admitCalls,admitted,Bool.and_eq_true,decide_eq_true_eq,Call.admits,ih]

structure Summary where
  count : Nat
  emitted : List Nat
  decisions : List Branch
  gas : Nat
  cpu : Nat
  deriving DecidableEq, Repr

def Summary.prepend (t : Summary) (c : Call) (b : Branch) : Summary :=
  ⟨t.count, if b = .committed then c.amount :: t.emitted else t.emitted,
    b :: t.decisions, b.cost + t.gas, b.steps + 16 + t.cpu⟩

def simulate (allow : Bool) : Nat → List Call → Summary
  | n, [] => ⟨n,[],[],0,0⟩
  | n, c :: cs =>
    let b := branch allow n c
    (simulate allow (nextCount n c b) cs).prepend c b

theorem commits (allow : Bool) (n : Nat) (c : Call) :
    branch allow n c = .committed ↔ allow ∧ c.amount ≤ n ∧ 131870 ≤ c.budget := by
  cases allow
  · simp [branch]
  · simp only [branch,Bool.not_true,Bool.false_eq_true,↓reduceIte,true_and]
    split <;> try split <;> try split
    all_goals simp <;> omega

/-- Even an unbounded number of successful zero debits produces one
event per commit. Reverted calls cannot decrease the final count. -/
theorem conservation (allow : Bool) (n : Nat) (cs : List Call) :
    let t := simulate allow n cs
    t.count + t.emitted.sum = n ∧
      t.emitted.length = t.decisions.count .committed ∧ t.decisions.length = cs.length := by
  induction cs generalizing n with
  | nil => simp [simulate]
  | cons c cs ih =>
    specialize ih (nextCount n c (branch allow n c))
    by_cases paid : branch allow n c = .committed
    · have h := ((commits allow n c).mp paid).2.1
      simp [nextCount,paid] at ih
      simp [simulate,Summary.prepend,paid,nextCount,ih]
      omega
    · simp [nextCount,paid] at ih
      simp [simulate,Summary.prepend,paid,nextCount,ih]

/-- Uniform funding and step caps suffice without knowing the future
branches. The exact predicate also allows smaller path-specific caps. -/
theorem sufficient (allow : Bool) (n : Nat) (cs : List Call)
    (h : ∀ c ∈ cs, c.admits .committed) : admitted allow n cs := by
  induction cs generalizing n with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨ca,am,lo,hi,steps,child⟩ := h c (.head _)
    have le : (branch allow n c).steps ≤ Branch.committed.steps := by
      cases branch allow n c <;> decide
    exact ⟨⟨ca,am,lo,hi,Nat.le_trans le steps,child⟩,ih _ (fun x hx => h x (.tail _ hx))⟩

theorem spending (allow : Bool) (n : Nat) (cs : List Call)
    (h : admitted allow n cs) :
    let t := simulate allow n cs
    t.gas ≤ (cs.map Call.budget).sum ∧ t.cpu ≤ 145 * cs.length := by
  induction cs generalizing n with
  | nil => simp [simulate]
  | cons c cs ih =>
    obtain ⟨⟨_,_,lo,_,_,_⟩,rest⟩ := h
    have cost : (branch allow n c).cost ≤ c.budget := by
      unfold branch
      split <;> try split <;> try split <;> try split
      all_goals simp only [Branch.cost] <;> omega
    have cpu : (branch allow n c).steps ≤ 129 := by cases branch allow n c <;> decide
    specialize ih _ rest
    simp only [simulate,Summary.prepend,List.map_cons,List.sum_cons,List.length_cons]
    omega

-- Public checks at the first admissible budget, both syscall boundaries
-- and a second spend that can succeed only if the failed event rolled back.
private def scenario : List Call :=
  [⟨9,2,129400,101,16⟩,⟨3,2,130870,128,16⟩,⟨7,7,131869,128,16⟩,
   ⟨5,7,131870,129,16⟩,⟨9,1,131870,101,16⟩,⟨2,0,131870,129,16⟩]

example : admitCalls true 7 scenario = true := by decide
example : simulate true 7 scenario =
    ⟨0,[7,0],[.failedWrite,.failedEvent,.failedEvent,.committed,.underflow,.committed],
      777200,812⟩ := by decide
example : simulate false 7 scenario =
    ⟨7,[],List.replicate 6 .denied,515460,564⟩ := by decide
example : admitCalls true 7 [⟨3,1,129399,129,16⟩] = false := by decide
example : admitCalls true 7 [⟨3,1,131869,127,16⟩] = false := by decide
example : admitCalls true 7 [⟨3,1,131870,128,16⟩] = false := by decide
example : admitCalls false 7 [⟨3,1,131870,78,15⟩] = false := by decide
example : admitCalls true 7 [⟨3,2^128,131870,129,16⟩] = false := by decide
example : admitCalls true 7 [⟨3,1,2^64,129,16⟩] = false := by decide
example : admitCalls true 7 [⟨2^251,1,131870,129,16⟩] = false := by decide

#print axioms admitCalls_iff
#print axioms commits
#print axioms conservation
#print axioms sufficient
#print axioms spending
/-- Continue at the last published count. Failed calls stay in the branch
log and use resources, even though they add no event. -/
def Summary.join (left right : Summary) : Summary :=
  ⟨right.count, left.emitted ++ right.emitted, left.decisions ++ right.decisions,
    left.gas + right.gas, left.cpu + right.cpu⟩

private theorem join_prepend (t u : Summary) (c : Call) (b : Branch) :
    (t.prepend c b).join u = (t.join u).prepend c b := by
  by_cases h : b = .committed <;> simp [Summary.join, Summary.prepend, h, Nat.add_assoc]

/-- Splitting an input stream at any checkpoint preserves all observations,
including a zero debit event on either side of the split. -/
theorem simulate_append (allow : Bool) (n : Nat) (xs ys : List Call) :
    simulate allow n (xs ++ ys) =
      (simulate allow n xs).join (simulate allow (simulate allow n xs).count ys) := by
  induction xs generalizing n with
  | nil => simp [simulate, Summary.join]
  | cons c xs ih =>
    simp only [List.cons_append, simulate, ih, join_prepend]
    rfl

/-- A prefix can be checked before the suffix is known. The second check
uses the exact intermediate count. No budget or step cap carries over. -/
theorem admitted_append (allow : Bool) (n : Nat) (xs ys : List Call) :
    admitted allow n (xs ++ ys) ↔
      admitted allow n xs ∧ admitted allow (simulate allow n xs).count ys := by
  induction xs generalizing n with
  | nil => simp [admitted, simulate]
  | cons c xs ih =>
    simp only [List.cons_append, admitted, ih, simulate, and_assoc]
    rfl

/-- The streaming API is equivalent to running the check once. -/
theorem admitCalls_append (allow : Bool) (n : Nat) (xs ys : List Call) :
    admitCalls allow n (xs ++ ys) =
      (admitCalls allow n xs && admitCalls allow (simulate allow n xs).count ys) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, admitCalls_iff, admitCalls_iff, admitCalls_iff, admitted_append]

-- A committed debit changes a subsequent 101-step call into an underflow.
-- The same cap is insufficient after a failed event restores the balance.
example : admitCalls true 7 [⟨5,7,131870,129,16⟩,⟨9,1,131870,101,16⟩] := by decide
example : admitCalls true 7 [⟨5,7,131869,128,16⟩,⟨9,1,131870,101,16⟩] = false := by decide
example : admitCalls true 7 [⟨5,7,131870,129,16⟩,⟨9,1,131870,100,16⟩] = false := by decide

#print axioms simulate_append
#print axioms admitted_append
#print axioms admitCalls_append
end MeteredCounter.Source.Live
