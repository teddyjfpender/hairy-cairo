import HairyCairoSpec.Source.Contract

/-!
# Atomic fungible-token calls

Two executable levels. The source uses simultaneous balance replacement.
The target executes ordered debit, credit and log instructions. The schedule
is supplied by the consumer and charges each action before entry. These
instructions are an abstract machine, independent of Sierra, CASM and the
Starknet syscall price schedule. Addresses and storage keys are logical.
-/

namespace HairyCairoSpec.Host.Token

/-- Two 128-bit limbs, little limb first on the ABI. -/
abbrev Amount := Fin (2^256)

/-- Largest allowance is persistent. -/
def unlimited : Nat := 2^256 - 1

/-- Committed log entries include the emitting asset. -/
inductive Event where
  /-- token, sender, receiver, amount -/
  | transfer (token src dst amount : Nat)
  /-- token, owner, spender, remaining allowance -/
  | approval (token owner spender amount : Nat)
  deriving DecidableEq, Repr

/-- All assets share one world. The functions also describe untouched storage. -/
structure Ledger where
  /-- Asset, then holder. -/
  balance : Nat → Nat → Nat
  /-- Asset, owner, spender. -/
  allowance : Nat → Nat → Nat → Nat
  /-- Committed events in emission order. -/
  events : List Event := []

/-- Input states with representable balances and allowances. -/
def Ledger.Valid (s : Ledger) : Prop :=
  (∀ t a, s.balance t a < 2^256) ∧ (∀ t a b, s.allowance t a b < 2^256)

/-- Observable failure classes of this model. -/
inductive Fault where
  /-- Zero sender, recipient or spender. -/
  | zero
  /-- Insufficient allowance. -/
  | denied
  /-- Insufficient balance. -/
  | funds
  /-- Recipient balance outside u256. -/
  | overflow
  /-- Action reservation failed. -/
  | exhausted
  deriving DecidableEq, Repr

/-- A call after resolving its caller and token. -/
inductive Action where
  /-- A direct transfer from caller. -/
  | transfer (t caller dst : Nat) (amount : Amount)
  /-- Replace caller's allowance for spender. -/
  | approve (t caller spender : Nat) (amount : Amount)
  /-- Delegated transfer by caller. -/
  | delegated (t caller owner dst : Nat) (amount : Amount)
  deriving DecidableEq

/-- Relate the new state directly to the state before a transfer.
The self-transfer branch also checks available funds. -/
def move (s : Ledger) (t a b n : Nat) : Except Fault Ledger :=
  if a = 0 ∨ b = 0 then .error .zero
  else if s.balance t a < n then .error .funds
  else if a ≠ b ∧ 2^256 ≤ s.balance t b + n then .error .overflow
  else .ok { s with
    balance := fun u x =>
      if u ≠ t ∨ a = b then s.balance u x
      else if x = a then s.balance t a - n
      else if x = b then s.balance t b + n else s.balance u x
    events := s.events ++ [.transfer t a b n] }

/-- Simultaneous allowance and log update. -/
def grant (s : Ledger) (t a b n : Nat) : Ledger :=
  { s with
    allowance := fun u x y =>
      if u = t ∧ x = a ∧ y = b then n else s.allowance u x y
    events := s.events ++ [.approval t a b n] }

/-- Source state transition. No intermediate state escapes on failure. -/
def step (s : Ledger) : Action → Except Fault Ledger
  | .transfer t a b n => move s t a b n.val
  | .approve t a b n =>
    if a = 0 ∨ b = 0 then .error .zero else .ok (grant s t a b n.val)
  | .delegated t c a b n =>
    let left := s.allowance t a c
    if c = 0 ∨ a = 0 then .error .zero
    else if left < n.val then .error .denied
    else move (if left = unlimited then s else grant s t a c (left - n.val)) t a b n.val

/-- Conservation for both distinct accounts and the alias case. -/
theorem conservation {s r : Ledger} {t a b n : Nat} (h : move s t a b n = .ok r) :
    r.balance t a + r.balance t b = s.balance t a + s.balance t b ∧
    r.events = s.events ++ [.transfer t a b n] ∧
    (∀ u x, (u ≠ t ∨ (x ≠ a ∧ x ≠ b)) → r.balance u x = s.balance u x) ∧
    r.allowance = s.allowance := by
  unfold move at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  refine ⟨?_, rfl, ?_, rfl⟩
  · by_cases eq : a = b
    · simp [eq]
    · simp [eq, Ne.symm eq]; omega
  · rintro u x (ne | ⟨ha,hb⟩)
    · simp [ne]
    · simp [ha,hb]

private theorem valid_move {s r : Ledger} {t a b n : Nat} (v : s.Valid)
    (h : move s t a b n = .ok r) : r.Valid := by
  unfold move at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  refine ⟨?_, v.2⟩
  intro u x
  have old := v.1 u x
  have src := v.1 t a
  dsimp
  repeat' first | split | omega

private theorem valid_grant {s : Ledger} {t a b n : Nat} (v : s.Valid)
    (bound : n < 2^256) : (grant s t a b n).Valid := by
  refine ⟨v.1, ?_⟩
  intro u x y
  have old := v.2 u x y
  simp only [grant]
  split <;> assumption

/-- No successful source action overflows even with arbitrary token aliases. -/
theorem valid_step {s r : Ledger} (v : s.Valid) (a : Action) (h : step s a = .ok r) :
    r.Valid := by
  cases a with
  | transfer => exact valid_move v h
  | approve t a b n =>
    simp only [step] at h
    split at h <;> try contradiction
    cases h
    exact valid_grant v n.isLt
  | delegated t c a b n =>
    simp only [step] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    apply valid_move _ h
    split
    · exact v
    · exact valid_grant v (Nat.lt_of_le_of_lt (Nat.sub_le ..) (v.2 t a c))

/-- Ordered effects executed against the current state. -/
inductive Instr where
  /-- Reject either zero address. -/
  | check (a b : Nat)
  /-- Checked subtraction. -/
  | debit (t a n : Nat)
  /-- Checked addition. -/
  | credit (t b n : Nat)
  /-- Write allowance and append its event. -/
  | set (t a c n : Nat)
  /-- Spend allowance unless persistent. -/
  | spend (t a c n : Nat)
  /-- Emit a transfer. -/
  | log (t a b n : Nat)

/-- Replace the balance of one holder in one asset. -/
def store (s : Ledger) (t a n : Nat) : Ledger :=
  { s with balance := fun u x => if u = t ∧ x = a then n else s.balance u x }

/-- Write an allowance and append its approval. -/
def setAllowance (s : Ledger) (t a c n : Nat) : Ledger :=
  { s with allowance := fun u x y => if (u,x,y) = (t,a,c) then n else s.allowance u x y
           events := s.events ++ [.approval t a c n] }

/-- Instruction semantics, including ordered reads after writes. -/
def exec (s : Ledger) : List Instr → Except Fault Ledger
  | [] => .ok s
  | .check a b :: k => if a = 0 ∨ b = 0 then .error .zero else exec s k
  | .debit t a n :: k =>
    if n > s.balance t a then .error .funds else exec (store s t a (s.balance t a - n)) k
  | .credit t b n :: k =>
    let z := s.balance t b + n
    if z < 2^256 then exec (store s t b z) k else .error .overflow
  | .set t a c n :: k => exec (setAllowance s t a c n) k
  | .spend t a c n :: k =>
    let x := s.allowance t a c
    if n > x then .error .denied
    else if x = unlimited then exec s k else exec (setAllowance s t a c (x - n)) k
  | .log t a b n :: k => exec {s with events := s.events ++ [.transfer t a b n]} k

private def transferCode (t a b n : Nat) : List Instr :=
  [.check a b, .debit t a n, .credit t b n, .log t a b n]

/-- A compiler for the three logical token actions. -/
def lower : Action → List Instr
  | .transfer t a b n => transferCode t a b n.val
  | .approve t a c n => [.check a c, .set t a c n.val]
  | .delegated t c a b n =>
    .check c a :: .spend t a c n.val :: transferCode t a b n.val

private theorem set_eq (s : Ledger) (t a c n : Nat) :
    setAllowance s t a c n = grant s t a c n := by
  simp [setAllowance, grant]

private theorem transfer_eq (s : Ledger) (v : s.Valid) (t a b n : Nat) :
    exec s (transferCode t a b n) = move s t a b n := by
  simp only [transferCode, exec, move, gt_iff_lt]
  by_cases zero : a = 0 ∨ b = 0
  · simp [zero]
  simp only [ite_eq_right zero]
  by_cases short : s.balance t a < n
  · simp [short]
  simp only [ite_eq_right short, store]
  by_cases eq : a = b
  · subst b
    have back : s.balance t a - n + n = s.balance t a := by omega
    simp [back, v.1]
    funext u x
    by_cases ut : u = t <;> by_cases xa : x = a <;> simp [ut, xa]
  · by_cases full : 2^256 ≤ s.balance t b + n
    · simp [Ne.symm eq, eq, full, Nat.not_lt.mpr full]
    simp [Ne.symm eq, eq, full, Nat.lt_of_not_ge full]
    funext u x
    by_cases ut : u = t
    · subst u
      by_cases xa : x = a
      · subst x; simp [eq]
      · simp [xa]
    · simp [ut]

/-- The ordered implementation realizes simultaneous updates, including
self-transfer, delegated failure after spending, and infinite allowance. -/
theorem lower_correct (s : Ledger) (v : s.Valid) (action : Action) :
    exec s (lower action) = step s action := by
  cases action with
  | transfer => exact transfer_eq s v ..
  | approve => simp [lower, exec, step, set_eq]
  | delegated t c a b n =>
    simp only [lower, exec, step, gt_iff_lt, set_eq]
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    split
    · exact transfer_eq s v ..
    · exact transfer_eq _ (valid_grant v (Nat.lt_of_le_of_lt (Nat.sub_le ..) (v.2 t a c))) ..

end HairyCairoSpec.Host.Token
