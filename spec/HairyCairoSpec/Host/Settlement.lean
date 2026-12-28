import HairyCairoSpec.Host.Batch

/-! # Token calls with account policy and pool quotes

Composing token calls with account policy and two-asset pool quotes.
Approvals are identities authenticated for this exact transaction upstream
of this model. No signature verification or cross-transaction replay claim.
-/
namespace HairyCairoSpec.Host.Token

open HairyCairoSpec.Source
open HairyCairoSpec.Host.V1.Pool (Order Band Quote)

/-- A single-key account is the one-of-one instance. -/
structure Wallet where
  /-- Address that initiates all inner token calls. -/
  address : Nat
  /-- Current signer identities. -/
  signers : List Nat
  /-- Minimum number of different approvals. -/
  quorum : Nat
  deriving DecidableEq

/-- Well-formed signer policy. -/
def Wallet.valid (w : Wallet) : Bool :=
  w.address != 0 && decide w.signers.Nodup && !w.signers.contains 0 &&
  0 < w.quorum && w.quorum ≤ w.signers.length

/-- Replace the signer list only via the wallet's self-call boundary. -/
def Wallet.replace (w : Wallet) (caller : Nat) (members : List Nat) (q : Nat) : Option Wallet :=
  let r := {w with signers := members, quorum := q}
  if caller == w.address && w.valid && r.valid then some r else none

/-- Every accepted update retained the wallet identity, was a self-call
and resulted in a nonempty attainable threshold. -/
theorem Wallet.replace_sound {w r : Wallet} {caller q : Nat} {members : List Nat}
    (accepted : w.replace caller members q = some r) :
    caller = w.address ∧ r.address = w.address ∧ r.valid ∧
    0 < r.quorum ∧ r.quorum ≤ r.signers.length := by
  simp only [replace] at accepted
  split at accepted <;> try contradiction
  rename_i ok
  cases accepted
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨ok.1.1, rfl, ok.2, ?_⟩
  have v := ok.2
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
  exact ⟨v.1.2,v.2⟩

/-- A duplicate identity can never provide a second vote. -/
def Wallet.allows (w : Wallet) (votes : List Nat) : Bool :=
  w.valid && decide votes.Nodup && w.quorum ≤ votes.length &&
    votes.all (fun x => w.signers.contains x)

/-- The exact quorum and signer set are taken from the existing account. -/
theorem Wallet.authorized {w : Wallet} {votes : List Nat} (h : w.allows votes) :
    w.valid ∧ votes.Nodup ∧ w.quorum ≤ votes.length ∧ ∀ x ∈ votes, x ∈ w.signers := by
  simpa [allows, and_assoc] using h

/-- Refusal prevents any call or token charge, even in a nonempty batch. -/
def invoke (w : Wallet) (votes : List Nat) (calls : List (Nat × Request))
    (s : Ledger) (gas : Nat) : Receipt :=
  if w.allows votes then batch exec s (compile (account w.address calls)) s gas
  else ⟨s, some .denied, gas⟩

/-- The wallet's target implementation refines the specification for all
authorized calls, including a revert in the final call. -/
theorem invoke_correct (w : Wallet) (votes : List Nat) (calls : List (Nat × Request))
    (s : Ledger) (v : s.Valid) (gas : Nat) :
    invoke w votes calls s gas =
      if w.allows votes then batch step s (account w.address calls) s gas
      else ⟨s, some .denied, gas⟩ := by
  simp only [invoke, batch_correct _ _ _ v]

/-- Actual two-token exchange after approval of a quote. The two postings
have opposite directions. No balance may wrap when encoding its limbs. -/
def legs (q : Quote) (token0 token1 pool payer : Nat) (increasing : Bool)
    (feeIn feeOut : Nat) : Option (List (Nat × Action)) :=
  if token0 = token1 ∨ pool = payer then none
  else if h : q.paid < 2^256 ∧ q.received < 2^256 then
    let (src,dst) := if increasing then (token1,token0) else (token0,token1)
    some [(feeIn, .transfer src payer pool ⟨q.paid,h.1⟩),
          (feeOut, .transfer dst pool payer ⟨q.received,h.2⟩)]
  else none

/-- Bind both transfers to amounts computed by the concentrated liquidity
model. The caller cannot submit a substitute quote or reverse its direction. -/
def exchange (o : Order) (bands : List Band) (token0 token1 pool payer feeIn feeOut : Nat) :
    Option (Quote × List (Nat × Action)) := do
  let q ← o.quote bands
  let calls ← legs q token0 token1 pool payer o.increasing feeIn feeOut
  return (q,calls)

/-- Each generated exchange respects the order fill constraint and its entire
payment batch is preserved. This relates the two logical models only. -/
theorem exchange_correct {o : Order} {bands : List Band} {a b pool payer i j : Nat}
    {q : Quote} {p : List (Nat × Action)}
    (h : exchange o bands a b pool payer i j = some (q,p)) :
    let used := if o.exactOut then q.received else q.paid
    used ≤ o.amount ∧ (used = o.amount ∨ q.price = o.limit) ∧
      a ≠ b ∧ pool ≠ payer ∧
      q.paid < 2^256 ∧ q.received < 2^256 ∧
      Preserves (meaning step) (meaning exec) p (compile p) := by
  simp [exchange, Option.bind_eq_some_iff] at h
  obtain ⟨quote,legsEq⟩ := h
  have fill := Order.fill quote
  unfold legs at legsEq
  split at legsEq <;> try contradiction
  rename_i distinct
  split at legsEq <;> try contradiction
  rename_i bounds
  exact ⟨fill.1, fill.2, (not_or.mp distinct).1, (not_or.mp distinct).2,
    bounds.1, bounds.2, preserves _⟩

end HairyCairoSpec.Host.Token
