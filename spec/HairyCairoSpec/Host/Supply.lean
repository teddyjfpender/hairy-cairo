import HairyCairoSpec.Host.Settlement

/-!
# Fixed supply under composite calls

Addresses are unbounded in the logical model. A finite supply means the
sum over all addresses below a cutoff is constant for every sufficiently
large cutoff. The cutoff may grow when a new address receives payment.
-/
namespace HairyCairoSpec.Host.Token

/-- Amount held by the first n addresses, starting at zero. -/
def prefixBalance (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixBalance f n + f n

/-- Total supply across holders, with no caller-supplied account list. -/
def Supply (s : Ledger) (t total : Nat) : Prop :=
  ∃ bound, ∀ n ≥ bound, prefixBalance (s.balance t) n = total

private theorem pair_sum (f g : Nat → Nat) (a b : Nat)
    (frame : ∀ x, x ≠ a → x ≠ b → g x = f x) (ne : a ≠ b) (n : Nat) :
    prefixBalance g n + (if a < n then f a else 0) + (if b < n then f b else 0) =
    prefixBalance f n + (if a < n then g a else 0) + (if b < n then g b else 0) := by
  induction n with
  | zero => simp [prefixBalance]
  | succ n ih =>
    simp only [prefixBalance]
    by_cases ha : n = a
    · subst n
      have lt : b < a + 1 ↔ b < a := by omega
      simp only [lt, Nat.lt_succ_self, Nat.lt_irrefl, ite_false, ite_true] at ih ⊢
      omega
    by_cases hb : n = b
    · subst n
      have lt : a < b + 1 ↔ a < b := by omega
      simp only [lt, Nat.lt_succ_self, Nat.lt_irrefl, ite_false, ite_true] at ih ⊢
      omega
    have la : a < n + 1 ↔ a < n := by omega
    have lb : b < n + 1 ↔ b < n := by omega
    simp only [la, lb, frame n ha hb]
    omega

theorem supply_move {s r : Ledger} {t u a b amount total : Nat}
    (supply : Supply s u total) (h : move s t a b amount = .ok r) :
    Supply r u total := by
  obtain ⟨balanced, _, frame, _⟩ := conservation h
  by_cases token : u = t
  · subst u
    by_cases alias : a = b
    · subst b
      have same : r.balance t = s.balance t := by
        funext x
        by_cases eq : x = a
        · subst x; omega
        exact frame _ _ (.inr ⟨eq,eq⟩)
      simpa only [Supply, same] using supply
    obtain ⟨k,hk⟩ := supply
    refine ⟨max k (max a b + 1), fun n hn => ?_⟩
    have hsum := pair_sum (s.balance t) (r.balance t) a b
      (fun x ha hb => frame _ _ (.inr ⟨ha,hb⟩)) alias n
    simp only [ite_eq_left (show a < n by omega), ite_eq_left (show b < n by omega)] at hsum
    have := hk n (by omega)
    omega
  have same : r.balance u = s.balance u := funext fun _ => frame _ _ (.inl token)
  simpa only [Supply, same] using supply

theorem supply_step {s r : Ledger} {t total : Nat} (a : Action)
    (supply : Supply s t total) (h : step s a = .ok r) : Supply r t total := by
  cases a with
  | transfer => exact supply_move supply h
  | approve =>
    simp only [step] at h
    split at h <;> try contradiction
    cases h
    exact supply
  | delegated =>
    simp only [step] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    apply supply_move _ h
    split <;> exact supply

private theorem supply_run {s prior : Ledger} {t total : Nat}
    (p : List (Nat × Action)) (gas : Nat) (initial : Supply prior t total)
    (current : Supply s t total) : Supply (batch step prior p s gas).world t total := by
  induction p generalizing gas s with
  | nil => exact current
  | cons a rest ih =>
    simp only [batch]
    split
    · split
      · exact initial
      · rename_i next success
        exact ih _ (supply_step _ current success)
    · exact initial

/-- For every asset, any batch preserves its supply, even after cancellation
or exhaustion. Assets and holders may alias across different calls. -/
theorem supply_compiled {s : Ledger} {t total : Nat} (v : s.Valid) (supply : Supply s t total)
    (p : List (Nat × Action)) (gas : Nat) :
    Supply (batch exec s (compile p) s gas).world t total := by
  rw [batch_correct p s s v]
  exact supply_run p gas supply supply

theorem supply_wallet {s : Ledger} {t total : Nat} (v : s.Valid) (supply : Supply s t total)
    (w : Wallet) (votes : List Nat) (calls : List (Nat × Request)) (gas : Nat) :
    Supply (invoke w votes calls s gas).world t total := by
  unfold invoke
  split
  · exact supply_compiled v supply _ _
  · exact supply


/-- Logical post-constructor state, starting the event history after issuance. -/
def funded (t owner : Nat) (amount : Amount) : Ledger :=
  ⟨fun u x => if u = t ∧ x = owner then amount.val else 0, fun _ _ _ => 0, []⟩

theorem funded_valid (t owner : Nat) (amount : Amount) : (funded t owner amount).Valid := by
  have := amount.isLt
  simp only [Ledger.Valid, funded]
  constructor
  · intro u x; split <;> omega
  · intros; decide

private theorem funded_prefix (t owner : Nat) (amount : Amount) (n : Nat) :
    prefixBalance ((funded t owner amount).balance t) n =
      if owner < n then amount.val else 0 := by
  induction n with
  | zero => simp [prefixBalance]
  | succ n ih =>
    rw [prefixBalance, ih]
    by_cases eq : n = owner
    · simp [funded, eq]
    · have lt : owner < n + 1 ↔ owner < n := by omega
      simp [funded, eq, lt]

theorem funded_supply (t owner : Nat) (amount : Amount) :
    Supply (funded t owner amount) t amount.val := by
  refine ⟨owner + 1, fun n hn => ?_⟩
  rw [funded_prefix, ite_eq_left (show owner < n by omega)]

/-- No premise on the result, chosen addresses, number of calls or available gas. -/
theorem fixed_supply (t owner : Nat) (amount : Amount) (p : List (Nat × Action)) (gas : Nat) :
    let s := funded t owner amount
    Supply (batch exec s (compile p) s gas).world t amount.val :=
  supply_compiled (funded_valid ..) (funded_supply ..) p gas

/-- ABI order is low limb first. Reject noncanonical inputs before reconstruction. -/
def fromLimbs (lo hi : Nat) : Except String Amount := do
  unless lo < 2^128 && hi < 2^128 do throw "noncanonical u256"
  let n := lo + hi * 2^128
  if h : n < 2^256 then return ⟨n,h⟩ else throw "oversized amount"

/-- Public return data of a u256 view. -/
def limbs (n : Nat) := [n % 2^128, n / 2^128]

theorem decode_limbs (a : Amount) :
    fromLimbs (a.val % 2^128) (a.val / 2^128) = .ok a := by
  have := a.isLt
  have lo : a.val % 2^128 < 2^128 := by omega
  have hi : a.val / 2^128 < 2^128 := by omega
  have reconstruct : a.val % 2^128 + a.val / 2^128 * 2^128 = a.val := by omega
  simp [fromLimbs, lo, hi, reconstruct, this]
  <;> rfl

theorem canonical_limbs {lo hi : Nat} {a : Amount} (h : fromLimbs lo hi = .ok a) :
    limbs a.val = [lo,hi] := by
  by_cases good : lo < 2^128 ∧ hi < 2^128
  · have bound : lo + hi * 2^128 < 2^256 := by omega
    simp [fromLimbs, good, bound, pure, Except.pure] at h
    cases h
    simp only [limbs, List.cons.injEq]
    exact ⟨by omega, by omega, trivial⟩
  · simp [fromLimbs, good, bind, Except.bind, throw, throwThe] at h

end HairyCairoSpec.Host.Token
