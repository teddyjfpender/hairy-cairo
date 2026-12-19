import HairyCairoSpec.Host.Token
import HairyCairoSpec.Host.Pool

/-!
# Account batches and token settlement

The caller supplies a tariff for each resolved action. All actions in one
batch share gas and roll back together. The account boundary starts after
authentication. A pool quote and the caller's authority to settle it are
separate obligations from executing its payment legs.
-/
namespace HairyCairoSpec.Host.Token

open HairyCairoSpec.Source

/-- Observations include the remaining gas even when the batch reverted. -/
structure Receipt where
  /-- All intermediate writes and events have either committed or rolled back. -/
  world : Ledger
  /-- First failure, or success of the entire batch. -/
  failure : Option Fault
  /-- Unspent gas. Failed reservations retain their full amount. -/
  gas : Nat

/-- Run a list of precharged blocks under a single rollback boundary. -/
def batch {A : Type} (apply : Ledger → A → Except Fault Ledger) (prior : Ledger) :
    List (Nat × A) → Ledger → Nat → Receipt
  | [], s, gas => ⟨s, none, gas⟩
  | (fee, a) :: rest, s, gas =>
    if fee ≤ gas then
      match apply s a with
      | .error f => ⟨prior, some f, gas - fee⟩
      | .ok next => batch apply prior rest next (gas - fee)
    else ⟨prior, some .exhausted, gas⟩

/-- Failure anywhere discards all logs and writes, including successful prefixes. -/
theorem batch_rollback {A : Type} (apply : Ledger → A → Except Fault Ledger)
    (prior : Ledger) (p : List (Nat × A)) (s : Ledger) (gas : Nat)
    (failed : (batch apply prior p s gas).failure ≠ none) :
    (batch apply prior p s gas).world = prior := by
  induction p generalizing s gas with
  | nil => exact (failed rfl).elim
  | cons a rest ih =>
    simp only [batch] at *
    split at failed
    · rename_i paid
      rw [ite_eq_left paid]
      split at failed
      · rfl
      · exact ih _ _ failed
    · rename_i short
      rw [ite_eq_right short]

/-- On success every block has been charged exactly once. -/
theorem spent {A : Type} (apply : Ledger → A → Except Fault Ledger)
    (prior : Ledger) (p : List (Nat × A)) (s : Ledger) (gas : Nat)
    (ok : (batch apply prior p s gas).failure = none) :
    (batch apply prior p s gas).gas + (p.map Prod.fst).sum = gas := by
  induction p generalizing s gas with
  | nil => simp [batch]
  | cons a rest ih =>
    simp only [batch, List.map_cons, List.sum_cons] at *
    split at ok <;> try contradiction
    rename_i affordable
    rw [ite_eq_left affordable]
    split at ok <;> try contradiction
    rename_i next good
    have := ih next (gas - a.1) ok
    omega

/-- Lower each call preserving order and the original reservation. -/
def compile (p : List (Nat × Action)) := p.map fun (cost, a) => (cost, lower a)

/-- Simulation carries the ledger invariant through every successful prefix. -/
theorem batch_correct (p : List (Nat × Action)) (s prior : Ledger) (v : s.Valid) (gas : Nat) :
    batch exec prior (compile p) s gas = batch step prior p s gas := by
  induction p generalizing s gas with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨cost, action⟩
    simp only [compile, List.map_cons, batch, lower_correct s v]
    split
    · cases h : step s action with
      | error => rfl
      | ok next => exact ih next (valid_step v action h) _
    · rfl

/-- All well-formed starting ledgers, including arbitrary pre-existing logs. -/
abbrev Input := {s : Ledger // s.Valid} × Nat

/-- A deterministic, total machine over valid input worlds. -/
def meaning {A : Type} (apply : Ledger → A → Except Fault Ledger) :
    Semantics (List (Nat × A)) Input Receipt where
  admissible _ := True
  possible p i r := r = batch apply i.1.val p i.1.val i.2
  honest p i r := r = some (batch apply i.1.val p i.1.val i.2)
  honest_possible h := Option.some.inj h

/-- Exact preservation at the logical instruction boundary, for every gas
budget, with no premises about the outcome of a run. -/
theorem preserves (p : List (Nat × Action)) :
    Preserves (meaning step) (meaning exec) p (compile p) := by
  let zero : Ledger := ⟨fun _ _ => 0, fun _ _ _ => 0, []⟩
  have valid : zero.Valid := ⟨fun _ _ => by change 0 < 2^256; decide, fun _ _ _ => by change 0 < 2^256; decide⟩
  refine ⟨⟨⟨⟨⟨zero,valid⟩,0⟩⟩, trivial, fun _ => ⟨_, rfl⟩, fun _ h => ?_⟩,
    trivial, fun _ h => ?_, ?_, ?_⟩
  · cases h
  · cases h
  · intro i o h
    exact h.trans (batch_correct p _ _ i.1.property i.2)
  · intro i o h
    exact congrArg some (h.trans (batch_correct p _ _ i.1.property i.2).symm)

/-- Account requests cannot choose another direct sender or delegated spender. -/
inductive Request where
  /-- Direct payment. -/
  | send (asset recipient : Nat) (amount : Amount)
  /-- Approve a spender. -/
  | approve (asset spender : Nat) (amount : Amount)
  /-- Spend an owner's allowance. -/
  | collect (asset owner recipient : Nat) (amount : Amount)

/-- Caller injection happens at the account boundary. -/
def resolve (caller : Nat) : Request → Action
  | .send t dst n => .transfer t caller dst n
  | .approve t dst n => .approve t caller dst n
  | .collect t a dst n => .delegated t caller a dst n

/-- A list of already authenticated calls. Authentication and nonce
checks are outside this model. -/
def account (caller : Nat) (calls : List (Nat × Request)) :=
  calls.map fun (fee, r) => (fee, resolve caller r)

/-- Account execution preserves all observations for any authenticated batch. -/
theorem account_preserves (caller : Nat) (calls : List (Nat × Request)) :
    Preserves (meaning step) (meaning exec) (account caller calls)
      (compile (account caller calls)) :=
  preserves _

/-- External payment of a positive locker debt. The projected pool book
changes only if the token leg commits. -/
def settle (s : Ledger) (book : V1.Pool.Ledger) (asset locker pool : Nat)
    (n : Amount) (charge gas : Nat) : Receipt × V1.Pool.Ledger :=
  if locker = pool ∨ book.debt ≠ n.val then (⟨s, some .denied, gas⟩, book) else
  let r := batch exec s (compile [(charge, .transfer asset locker pool n)]) s gas
  (r, if r.failure = none then {book with debt := book.debt - n.val} else book)

/-- A failed external payment cannot reduce the debt or publish a transfer. -/
theorem settlement_rollback (s : Ledger) (book : V1.Pool.Ledger)
    (t a b : Nat) (n : Amount) (fee gas : Nat)
    (h : (settle s book t a b n fee gas).1.failure ≠ none) :
    (settle s book t a b n fee gas).1.world = s ∧
    (settle s book t a b n fee gas).2 = book := by
  unfold settle at *
  split
  · exact ⟨rfl, rfl⟩
  · rename_i good
    rw [ite_eq_right good] at h
    exact ⟨batch_rollback exec s _ s gas h, ite_eq_right h⟩

/-- For a successful full payment between distinct parties the debt is
cleared and the pool actually receives the exact amount. -/
theorem settlement_paid (s : Ledger) (v : s.Valid) (book : V1.Pool.Ledger)
    (t a b : Nat) (ne : a ≠ b) (n : Amount) (fee gas : Nat)
    (due : book.debt = n.val) (ok : (settle s book t a b n fee gas).1.failure = none) :
    (settle s book t a b n fee gas).2.debt = 0 ∧
    (settle s book t a b n fee gas).1.world.balance t b = s.balance t b + n.val ∧
    (settle s book t a b n fee gas).1.world.balance t a + n.val = s.balance t a := by
  simp only [settle, ne, due, ne_eq, not_true_eq_false, or_self, ite_false, batch_correct _ s _ v, batch, step, move] at ok ⊢
  split at ok <;> try contradiction
  rename_i paid
  simp only [paid, ite_true]
  split at ok <;> try contradiction
  rename_i next result
  split at result <;> try contradiction
  split at result <;> try contradiction
  rename_i funds
  split at result <;> try contradiction
  cases result
  simp [Ne.symm ne, Nat.sub_add_cancel (Nat.le_of_not_gt funds)]

end HairyCairoSpec.Host.Token
