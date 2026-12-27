import MeteredOZWide

/-! Reuse after an arbitrary admitted call, including one which moves
value from the low balance limb to the high limb. A caller that wants
to switch modes must open a valid grant as well as both balances. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors positions)

namespace MeteredOZ.Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def Tracked (a : Actors) (k : Nat) := k = a.source ∨ k = a.sink ∨ k = a.authority

structure Live (a : Actors) (s : World) : Prop where
  cells : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)
  pairs : ∀ k, Tracked a k → readable s k

variable {a : Actors} {s t : World} {k j v : Nat}

private theorem aligned (apart : a.separate) (first : Tracked a k) (other : Tracked a j) :
    k = j ∨ Separate k j := by
  obtain ⟨x,y,z⟩ := positions apart
  rcases first with rfl|rfl|rfl <;> rcases other with rfl|rfl|rfl <;>
    first | exact .inl rfl | exact .inr x | exact .inr x.symm | exact .inr y |
      exact .inr y.symm | exact .inr z | exact .inr z.symm

private theorem away (apart : Separate k j) (given : readable s j) :
    readable (setPair s k v) j := by
  unfold Separate at apart
  unfold readable
  rw [set_frame s k v (j := j) (by omega) (by omega),
    set_frame s k v (j := j+1) (by omega) (by omega)]
  exact given

theorem Live.store (h : Live a s) (apart : a.separate) (where_ : Tracked a k)
    (small : v < 2^256) : Live a (setPair s k v) := by
  have addr : k < bound := by
    rcases where_ with eq|eq|eq
    · rw [eq,a.from_key]; exact balance_lt _
    · rw [eq,a.to_key]; exact balance_lt _
    · rw [eq,a.grant_key]; exact grant_lt _ _
  have lo : v % limb < limb := Nat.mod_lt _ (by decide)
  have hi : v / limb < limb := (Nat.div_lt_iff_lt_mul (by decide : 0 < limb)).mpr small
  constructor
  · simp only [setPair,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    have low : limb < feltModulus := by decide
    have end_ : k+1 < 2^251 := by unfold bound at addr; omega
    exact ⟨⟨end_,hi.trans low⟩,⟨Nat.lt_of_succ_lt end_,lo.trans low⟩,h.cells⟩
  · intro i used
    rcases aligned apart where_ used with rfl|ne
    · have skip : (k == k+1) = false := by simp
      simp [readable,World.get,setPair,List.lookup,skip,lo,hi]
    exact away ne (h.pairs _ used)

theorem Live.log (h : Live a s) (topic α β total : Nat) : Live a (logEvent s topic α β total) :=
  ⟨h.cells,h.pairs⟩

private theorem moved {n : Amount} (h : Live a s) (apart : a.separate)
    (paid : sendDecision s a.payer.val a.recipient.val n = some t) : Live a t := by
  obtain ⟨_,_,read,_,_,cap,rfl⟩ := send_ok paid
  have debit : amountAt s (balance a.payer.val) - n.value < 2^256 := by
    simp only [readable,decide_eq_true_eq,limb] at read
    unfold amountAt limb
    omega
  have next : Live a (debited s a.payer.val n) :=
    h.store apart (.inl a.from_key.symm) debit
  exact (next.store apart (.inr (.inl a.to_key.symm)) cap).log _ _ _ _

theorem after_payment {q : Query} (cls : Class) (apart : a.separate) (h : Live a q.before)
    (paid : (q.command a).decision q.before (q.request a cls).ctx.caller = some t) :
    Live a t := by
  by_cases yes : q.delegated
  · have z : spendDecision q.before a.payer.val a.recipient.val a.spender.val q.amount = some t := by
      simpa only [Query.command,Query.request,yes,↓reduceIte,Command.decision] using paid
    obtain ⟨temp,charged,move⟩ := Option.bind_eq_some_iff.mp z
    apply moved _ apart move
    rcases (charge_ok charged).2.2 with ⟨_,rfl⟩|⟨_,grant⟩
    · exact h
    obtain ⟨_,_,small,rfl⟩ := grant_ok grant
    exact (h.store apart (.inr (.inr a.grant_key.symm)) small).log _ _ _ _
  · exact moved (n := q.amount) h apart (by
      simpa only [Query.command,Query.request,yes,↓reduceIte,Command.decision] using paid)

theorem valid {q : Query} (h : Live a q.before) (fuel : 1024 ≤ q.limit) : q.valid a := by
  simp only [Query.valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  exact ⟨⟨⟨⟨fuel,h.cells⟩,h.pairs _ (.inl rfl)⟩,h.pairs _ (.inr (.inl rfl))⟩,
    .inr (h.pairs _ (.inr (.inr rfl)))⟩

#print axioms Live.store
#print axioms Live.log
#print axioms after_payment
#print axioms valid
end MeteredOZ.Wide
