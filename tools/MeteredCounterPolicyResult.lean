import MeteredCounterPolicyEmit
import MeteredCounterPolicyUnderflow

/-! The caller's exact receipt after a live one-bit callback. Consuming
the bit is part of this specific application policy. Neither a generic
frame nor an unchecked call transcript discharges the child obligation.
See MeteredCounterPolicyPair for the paired interface. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter.Callback

/-- Keep the original counter image and dispatch, and use an explicit
deployment at the address stored by its constructor. -/
def invoke (caller owner : Nat) (s : World) (amount budget : Nat) : Request :=
  let q := request caller owner s budget
  {q with ctx := {q.ctx with selector := external228.selector}
          args := Update.calldata amount}

/-- Exact charge before the child precharge. The caller has already
paid 63,400 for entry and withdrawal and 5,000 for the policy read. -/
def childBudget (budget : Nat) := budget - 119400

def route (s : World) (g left : Nat) (allow : Bool) :=
  outgoing (g-5000) (s.get ownerKey) left 0 [allow.toNat]

def committedWorld (s : World) (amount : Nat) : World :=
  ⟨(key,s.get key-amount)::s.cells,s.events ++ [([decreasedKey],[amount])]⟩

def deny (s : World) (g left : Nat) : Receipt :=
  ⟨⟨false,[]⟩,left+35060,[.read g ownerKey (s.get ownerKey),route s g left false],s,78,[5]⟩

def shortfall (s : World) (g left : Nat) : Receipt :=
  ⟨⟨true,[underflowWord]⟩,left+100-5000,
    [.read g ownerKey (s.get ownerKey),route s g left true,.read (left+100) key (s.get key)],s,101,[7]⟩

def noWrite (s : World) (amount g left : Nat) : Receipt :=
  let a := s.get key
  ⟨⟨true,[ascii "Syscall out of gas"]⟩,left+100-5000,
    [.read g ownerKey (s.get ownerKey),route s g left true,.read (left+100) key a,
      .storageFailure (left+100-5000) key (some (a-amount))],s,101,[7]⟩

def noEvent (s : World) (amount g left : Nat) : Receipt :=
  let a := s.get key
  ⟨⟨true,[ascii "Syscall out of gas"]⟩,left+100-5000-5000,
    [.read g ownerKey (s.get ownerKey),route s g left true,.read (left+100) key a,
      .write (left+100-5000) key (a-amount),.eventFailure (left+100-5000-5000) [decreasedKey] [amount]],
    s,128,[7]⟩

def debit (s : World) (amount g left : Nat) : Receipt :=
  let a := s.get key
  ⟨⟨false,[]⟩,left+100-5000-5000-1000+10,
    [.read g ownerKey (s.get ownerKey),route s g left true,.read (left+100) key a,
      .write (left+100-5000) key (a-amount),.emit (left+100-5000-5000) [decreasedKey] [amount]],
    committedWorld s amount,129,[7]⟩

/-- The child entered and returned exactly one bit. In the allow case
it had at least 4,900 gas left to complete the next read. -/
def result (s : World) (amount budget left : Nat) (allow : Bool) : Receipt :=
  let g := budget-63400
  if !allow then deny s g left
  else if s.get key < amount then shortfall s g left
  else if left < 9900 then noWrite s amount g left
  else if left < 10900 then noEvent s amount g left
  else debit s amount g left

/-- Specialization to the separately compiled boolean contracts. -/
def expected (s : World) (amount budget : Nat) (allow : Bool) : Receipt :=
  result s amount budget (childBudget budget-1570) allow

theorem published (s : World) (amount budget left : Nat) (allow : Bool) :
    (result s amount budget left allow).after =
      if allow ∧ amount ≤ s.get key ∧ 10900 ≤ left then committedWorld s amount else s := by
  cases allow
  · simp [result,deny]
  · simp only [result,Bool.not_true,Bool.false_eq_true,↓reduceIte,true_and]
    split_ifs <;> first | rfl | omega

theorem charge (s : World) (amount budget : Nat) (allow : Bool) (funded : 129400 ≤ budget) :
    (expected s amount budget allow).after =
      if allow ∧ amount ≤ s.get key ∧ 131870 ≤ budget then committedWorld s amount else s := by
  rw [expected,published]
  have enough : 10900 ≤ childBudget budget-1570 ↔ 131870 ≤ budget := by
    unfold childBudget
    rw [Nat.sub_sub,Nat.le_sub_iff_add_le (show 119400+1570 ≤ budget by omega)]
  simp only [enough]

#print axioms published
#print axioms charge
end MeteredCounter.Callback
