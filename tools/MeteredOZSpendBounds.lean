import MeteredOZSpendState

/-! Storage consequences use explicit physical separation of two-slot
values. They make no disjointness assumption about the map function. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPayment

namespace MeteredOZ.Spend

def Separate (i j : Nat) := i+1 < j ∨ j+1 < i

variable {s t u : World} {a b spender k j v : Nat} {n : Amount}

theorem Separate.symm (h : Separate k j) : Separate j k := Or.symm h

theorem set_here (s : World) (k v : Nat) : amountAt (setPair s k v) k = v := by
  have ne : (k == k+1) = false := by simp
  simp [amountAt,World.get,List.lookup,setPair,ne,Nat.mod_add_div]

theorem set_frame (s : World) (k v : Nat) (lo : j ≠ k) (hi : j ≠ k+1) :
    (setPair s k v).get j = s.get j := by
  have l : (j == k) = false := by simpa using lo
  have h : (j == k+1) = false := by simpa using hi
  simp [World.get,List.lookup,setPair,l,h]

theorem set_away (s : World) (v : Nat) (h : Separate k j) :
    amountAt (setPair s k v) j = amountAt s j := by
  unfold Separate at h
  unfold amountAt
  rw [set_frame s k v (j := j) (by omega) (by omega),
    set_frame s k v (j := j+1) (by omega) (by omega)]

private theorem tested {p : Prop} [Decidable p] {f : Unit → Option World} :
    (guard p : Option Unit).bind f = some t ↔ p ∧ f () = some t := by
  by_cases h : p
  · simp [h]
  · simp [h]
    change ¬ (none : Option World) = some t
    exact nofun

theorem grant_ok (ok : grantDecision s a spender v = some t) :
    a ≠ 0 ∧ spender ≠ 0 ∧ v < 2^256 ∧
    t = logEvent (setPair s (grant a spender) v) approved a spender v := by
  simp [grantDecision,tested] at ok
  obtain ⟨⟨ha,hb,fit⟩,rfl⟩ := ok
  exact ⟨ha,hb,fit,rfl⟩

def debited (s : World) (a : Nat) (n : Amount) :=
  setPair s (balance a) (amountAt s (balance a)-n.value)

theorem send_ok (ok : sendDecision s a b n = some t) :
    a ≠ 0 ∧ b ≠ 0 ∧ readable s (balance a) ∧ n.value ≤ amountAt s (balance a) ∧
    readable (debited s a n) (balance b) ∧ amountAt (debited s a n) (balance b) + n.value < 2^256 ∧
    t = logEvent (setPair (debited s a n) (balance b)
      (amountAt (debited s a n) (balance b) + n.value)) sent a b n.value := by
  simp [sendDecision,tested] at ok
  obtain ⟨⟨ha,hb,valid,enough⟩,⟨validB,fit⟩,rfl⟩ := ok
  exact ⟨ha,hb,valid,enough,validB,fit,rfl⟩

theorem charge_ok (ok : chargeDecision s a spender n = some t) :
    readable s (grant a spender) ∧ n.value ≤ amountAt s (grant a spender) ∧
    ((amountAt s (grant a spender) = maximum.value ∧ t = s) ∨
      (amountAt s (grant a spender) ≠ maximum.value ∧
       grantDecision s a spender (amountAt s (grant a spender) - n.value) = some t)) := by
  by_cases eq : amountAt s (grant a spender) = maximum.value
  · simp [chargeDecision,tested,eq] at ok
    obtain ⟨valid,rfl⟩ := ok
    have top : maximum.value = 2^256-1 := by decide
    have small := n.lt
    exact ⟨valid,by omega,.inl ⟨eq,rfl⟩⟩
  · simp [chargeDecision,tested,eq] at ok
    exact ⟨ok.1,ok.2.1,.inr ⟨eq,ok.2.2⟩⟩

theorem grant_amount (ok : grantDecision s a spender v = some t) :
    amountAt t (grant a spender) = v := by
  rw [(grant_ok ok).2.2.2]
  exact set_here s _ _

theorem grant_away (ok : grantDecision s a spender v = some t)
    (untouched : Separate (grant a spender) k) : amountAt t k = amountAt s k := by
  rw [(grant_ok ok).2.2.2]
  exact set_away s v untouched

theorem charge_away (ok : chargeDecision s a spender n = some t)
    (untouched : Separate (grant a spender) k) : amountAt t k = amountAt s k := by
  rcases (charge_ok ok).2.2 with ⟨_,rfl⟩ | ⟨_,permit⟩
  · rfl
  exact grant_away permit untouched

theorem send_away (ok : sendDecision s a b n = some t)
    (ha : Separate (balance a) k) (hb : Separate (balance b) k) :
    amountAt t k = amountAt s k := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := send_ok ok
  exact (set_away _ _ hb).trans (set_away s _ ha)

theorem send_balances (ok : sendDecision s a b n = some t)
    (apart : Separate (balance a) (balance b)) :
    amountAt t (balance a) + n.value = amountAt s (balance a) ∧
    amountAt t (balance b) = amountAt s (balance b) + n.value := by
  obtain ⟨_,_,_,enough,_,_,rfl⟩ := send_ok ok
  constructor
  · exact congrArg (· + n.value) ((set_away _ _ apart.symm).trans (set_here s _ _)) |>.trans
      (Nat.sub_add_cancel enough)
  · exact (set_here _ _ _).trans (congrArg (· + n.value) (set_away s _ apart))

theorem send_self (ok : sendDecision s a a n = some t) :
    amountAt t (balance a) = amountAt s (balance a) := by
  obtain ⟨_,_,_,enough,_,_,rfl⟩ := send_ok ok
  exact (set_here _ _ _).trans ((congrArg (· + n.value) (set_here s _ _)).trans
    (Nat.sub_add_cancel enough))

theorem spend_ledger (ok : spendDecision s a b spender n = some t)
    (ap : Separate (grant a spender) (balance a))
    (bp : Separate (grant a spender) (balance b)) :
    n.value ≤ amountAt s (grant a spender) ∧
    (if amountAt s (grant a spender) = maximum.value then
      amountAt t (grant a spender) = maximum.value
    else amountAt t (grant a spender) + n.value = amountAt s (grant a spender)) ∧
    (a = b → amountAt t (balance a) = amountAt s (balance a)) ∧
    (Separate (balance a) (balance b) →
      amountAt t (balance a) + n.value = amountAt s (balance a) ∧
      amountAt t (balance b) = amountAt s (balance b) + n.value) := by
  obtain ⟨u,charged,paid⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,enough,choice⟩ := charge_ok charged
  have unchanged := send_away paid ap.symm bp.symm
  refine ⟨enough,?_,?_,?_⟩
  · rw [unchanged]
    rcases choice with ⟨top,rfl⟩ | ⟨finite,wrote⟩
    · rw [if_pos top]; exact top
    · rw [if_neg finite,grant_amount wrote,Nat.sub_add_cancel enough]
  · rintro rfl
    exact (send_self paid).trans (charge_away charged ap)
  · intro apart
    rw [← charge_away charged ap,← charge_away charged bp]
    exact send_balances paid apart

#print axioms set_frame
#print axioms grant_amount
#print axioms send_balances
#print axioms send_self
#print axioms spend_ledger
end MeteredOZ.Spend
