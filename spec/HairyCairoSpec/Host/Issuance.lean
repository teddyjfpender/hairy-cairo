import HairyCairoSpec.Host.Contract
import HairyCairoSpec.Host.Supply

/-! # Issuing and burning a token

Application laws for a logical u256 ledger. Transfers and delegated
spending use the existing ordered instruction interpreter. Issuance is
modelled separately with an issuer and a burn by the owner.
-/
namespace HairyCairoSpec.Host.Token.Issuance
open HairyCairoSpec.Host.Contract

/-- An application state tracks one asset's supply and all ledger accounts. -/
structure Book where
  /-- All assets and logs. -/
  accounts : Ledger
  /-- Current circulating supply of the selected asset. -/
  total : Nat

/-- Failures leave the entire book unchanged. -/
abbrev Answer := Except Fault Book

/-- The asset and its issuer are fixed for the life of a policy. -/
structure Policy where
  /-- Selected asset. -/
  token : Nat
  /-- Authorised issuer. -/
  issuer : Nat

/-- A single operation with its caller. Nested execution requires a separate host law. -/
inductive Op where
  /-- Transfer, approve, or delegated transfer. -/
  | use (a : Action)
  /-- Only the configured issuer may mint. -/
  | mint (caller who : Nat) (n : Amount)
  /-- Only a caller's own holdings can be burned. -/
  | burn (caller : Nat) (n : Amount)

/-- Keep the prior book in the observation to specify atomic rejection. -/
structure Reply where
  /-- Resulting state. -/
  book : Book
  /-- Reason for rejection, when present. -/
  fault : Option Fault

private def change (s : Ledger) (t a v : Nat) (e : Event) : Ledger :=
  {s with balance := fun u x => if t = u ∧ a = x then v else s.balance u x,
          events := s.events ++ [e]}

/-- Explicit supply changes, with bounded balances and supply. -/
def attempt (p : Policy) (b : Book) : Op → Answer
  | .use a => match exec b.accounts (lower a) with
    | .error f => .error f
    | .ok l => .ok ⟨l,b.total⟩
  | .mint c a n =>
    let v := b.accounts.balance p.token a + n.val
    if c = 0 ∨ a = 0 then .error .zero
    else if c ≠ p.issuer then .error .denied
    else if 2^256 ≤ b.total+n.val ∨ 2^256 ≤ v then .error .overflow
    else .ok ⟨change b.accounts p.token a v (.transfer p.token 0 a n.val), b.total+n.val⟩
  | .burn a n =>
    let v := b.accounts.balance p.token a
    if a = 0 then .error .zero
    else if v < n.val ∨ b.total < n.val then .error .funds
    else .ok ⟨change b.accounts p.token a (v-n.val) (.transfer p.token a 0 n.val), b.total-n.val⟩

/-- Commit only a successful result. -/
def dispatch (p : Policy) (b : Book) (op : Op) : Reply :=
  match attempt p b op with
  | .ok t => ⟨t,none⟩
  | .error f => ⟨b,some f⟩

/-- An independent arithmetic condition on an unbounded set of holders. -/
def Valid (p : Policy) (b : Book) :=
  b.accounts.Valid ∧ b.total < 2^256 ∧ Supply b.accounts p.token b.total

private theorem one (f g : Nat → Nat) (a : Nat) (frame : ∀ x, a ≠ x → g x = f x)
    (n : Nat) (included : a < n) :
    prefixBalance g n + f a = prefixBalance f n + g a := by
  have same : ∀ k ≤ a, prefixBalance g k = prefixBalance f k := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h
      rw [prefixBalance, prefixBalance, frame k (by omega), ih (by omega)]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefixBalance, prefixBalance]
    by_cases h : a = n
    · subst n; rw [same a (Nat.le_refl _)]; omega
    rw [frame n h]
    have := ih (by omega)
    omega

private theorem update (p : Policy) (b : Book) (ok : Valid p b) (a v total : Nat)
    (e : Event) (bound : v < 2^256) (cap : total < 2^256)
    (balance : total + b.accounts.balance p.token a = b.total + v) :
    Valid p ⟨change b.accounts p.token a v e, total⟩ := by
  refine ⟨⟨?_,ok.1.2⟩,cap,?_⟩
  · intro u x
    simp only [change]
    split
    · exact bound
    · exact ok.1.1 u x
  · obtain ⟨k,h⟩ := ok.2.2
    refine ⟨max k (a+1),fun n hn => ?_⟩
    have eq := one (b.accounts.balance p.token) ((change b.accounts p.token a v e).balance p.token)
      a (fun x ne => by simp [change,ne]) n (by omega)
    rw [h n (by omega)] at eq
    have atA : (change b.accounts p.token a v e).balance p.token a = v := by simp [change]
    rw [atA] at eq
    change prefixBalance ((change b.accounts p.token a v e).balance p.token) n = total
    omega

/-- Success preserves representability and supply with both issuance operations. -/
theorem preserves (p : Policy) (b : Book) (ok : Valid p b) (op : Op) (r : Book)
    (h : attempt p b op = .ok r) : Valid p r := by
  cases op with
  | use a =>
    simp only [attempt,lower_correct _ ok.1] at h
    cases he : step b.accounts a with
    | error => simp [he] at h
    | ok s =>
      simp [he] at h
      subst r
      exact ⟨valid_step ok.1 a he, ok.2.1, supply_step a ok.2.2 he⟩
  | mint c a n =>
    simp only [attempt] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    apply update p b ok <;> omega
  | burn a n =>
    simp only [attempt] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    have := ok.2.1
    have := ok.1.1 p.token a
    apply update p b ok <;> omega

/-- A transition must conserve supply except for an explicitly authorised
mint or a burn by the holder. Short allowance cannot be bypassed. -/
def post (p : Policy) (b : Book) (op : Op) (r : Reply) : Prop :=
  (r.fault ≠ none → r.book = b) ∧
  (r.fault = none → match op with
    | .mint c _ n => c = p.issuer ∧ r.book.total = b.total + n.val
    | .burn _ n => r.book.total + n.val = b.total
    | .use a => r.book.total = b.total ∧
      match a with
      | .delegated t c owner _ n => n.val ≤ b.accounts.allowance t owner c
      | _ => True)

private theorem successful (p : Policy) (b : Book) (op : Op) (r : Book)
    (ok : Valid p b) (h : attempt p b op = .ok r) : post p b op ⟨r,none⟩ := by
  refine ⟨fun bad => (bad rfl).elim, fun _ => ?_⟩
  cases op with
  | use a =>
    simp only [attempt,lower_correct _ ok.1] at h
    cases he : step b.accounts a with
    | error => simp [he] at h
    | ok s =>
      simp [he] at h
      subst r
      refine ⟨rfl, ?_⟩
      cases a with
      | approve | transfer => trivial
      | delegated =>
        simp only [step] at he
        split at he <;> try contradiction
        split at he <;> try contradiction
        simp only
        omega
  | mint c a n =>
    simp only [attempt] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨by omega,rfl⟩
  | burn a n =>
    simp only [attempt] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    simp only
    omega

/-- Constructor, invariant and specification are fixed before choosing code. -/
def law (p : Policy) : Law Book Op Reply where
  name := "supply-and-allowance"
  initial b := b = ⟨funded p.token p.issuer 0,0⟩
  invariant := Valid p
  requires _ _ := True
  ensures := post p
  commit := Reply.book

/-- Apply Verified.history to obtain all finite call histories. -/
theorem verified (p : Policy) : Verified (law p) (executable dispatch) p := by
  let initial : Book := ⟨funded p.token p.issuer 0,0⟩
  let q := Op.burn p.issuer 0
  refine ⟨⟨⟨(initial,q)⟩, trivial, fun _ => ⟨_,rfl⟩, fun _ h => ?_⟩,
    ⟨initial,q,rfl,trivial⟩, ?_, ?_⟩
  · cases h
  · intro s hs
    change s = initial at hs
    subst s
    exact ⟨funded_valid ..,by change 0 < 2^256; decide,funded_supply _ _ 0⟩
  · intro b op r inv h
    change dispatch p b op = r at h
    subst r
    unfold dispatch
    split
    · rename_i s ok
      exact ⟨preserves p b inv op s ok, fun _ => successful p b op s inv ok⟩
    · exact ⟨inv,fun _ => ⟨fun _ => rfl, fun h => by cases h⟩⟩

end HairyCairoSpec.Host.Token.Issuance
