import MeteredPaymentTranscript

/-! The delegated-payment theorem for every accepted VM witness. The class
reader runs before supplying a request or receipt. Economic policy follows
from the CPU, range check and ordered journal, including on arbitrary sparse
storage. No application monitor or favorable hint execution is assumed. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment

namespace MeteredPayment

/-- The host model uses the same most-recent-first cells and publication order. -/
def host (s : World) : CallJournal.World := ⟨s.cells,s.events⟩

def result (r : Receipt) : CallABI.Outcome := ⟨r.outcome.panic,r.outcome.words⟩

variable {q : Request} {r : Receipt} {w : Witness} {m : Store} {a : Felt}
  {table : List (Entry × MeteredABI.Signature)}

private theorem callerBound (c : Certified q transfer r w m) : q.ctx.caller < 2^251 := by
  have valid := c.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact valid.1.1.1.1.1.1.1.1

/-- Interpret each read at the point where it occurs. In particular the
recipient is read after the payer was debited, at a different key. -/
private theorem accounting {ctx : Context} {s t : World} {n : Nat} {u : Amounts} {g : Counters}
    (caller : ctx.caller < 2^251) (arith : Arithmetic m n u)
    (ok : replay s (requests ctx n u g) = some t) :
    decision (host s) ctx.caller n = some (host t) := by
  have separate : (layout.recipient == layout.payer) = false := by decide
  have afterDebit :
      World.get {s with cells := (layout.payer,u.debit.val)::s.cells} layout.recipient =
        s.get layout.recipient := by simp [World.get,List.lookup,separate]
  simp only [requests,replay,afterDebit] at ok
  split at ok <;> try contradiction
  rename_i spender
  split at ok <;> try contradiction
  rename_i grant
  split at ok <;> try contradiction
  rename_i payer
  split at ok <;> try contradiction
  rename_i recipient
  obtain rfl := Option.some.inj ok
  have balance := arith.enough
  have credit := arith.added
  have grantEq := arith.charged
  have sub : s.get layout.payer - n = u.debit.val := by omega
  have add : s.get layout.recipient + n = u.credit.val := by omega
  have rem : s.get layout.grant - n = u.remaining.val := by omega
  apply decision_iff.mpr
  refine ⟨⟨caller,spender.symm,?_,?_,?_,?_,?_⟩,?_⟩
  · change s.get layout.payer < 2^128
    exact payer.symm ▸ u.payer.isLt
  · change s.get layout.grant < 2^128
    exact grant.symm ▸ u.grant.isLt
  · change n ≤ s.get layout.grant
    omega
  · change n ≤ s.get layout.payer
    omega
  · change s.get layout.recipient + n < 2^128
    exact add.symm ▸ u.credit.isLt
  · change (⟨_,_⟩ : CallJournal.World) = ⟨(layout.grant,s.get layout.grant - n) ::
      (layout.recipient,s.get layout.recipient + n) :: (layout.payer,s.get layout.payer - n) ::
      s.cells, s.events ++ [([layout.topic],[n])]⟩
    rw [sub,add,rem]

/-- The accepted successful receipt has exactly the unique permitted poststate,
the ordered attempted operations and an empty result span. -/
theorem success (recognizedClass : recognized q.cls) (args : q.args = #[a])
    (cert : Certified q transfer r w m) (ok : r.outcome.panic = false) :
    a.val < 2^128 ∧ r.outcome.words = [] ∧
    decision (host q.before) q.ctx.caller a.val = some (host r.after) ∧
    ∃ u g, Arithmetic m a.val u ∧ r.ops = requests q.ctx a.val u g := by
  obtain ⟨typed,empty,_,u,g,math,ops⟩ := issued cert args recognizedClass ok
  have replayed := (cert.onSuccess ok).1
  rw [ops] at replayed
  exact ⟨typed,empty,accounting (callerBound cert) math replayed,u,g,math,ops⟩

/-- The monitor is a theorem of class recognition and accepted execution.
The public argument is the single actual calldata word. -/
theorem monitor (target : recognized q.cls) (args : q.args = #[a])
    (cert : Certified q transfer r w m) :
    Spending.check layout (host q.before) (host r.after) q.ctx.caller a.val (result r) = true := by
  cases ok : r.outcome.panic with
  | true =>
    have same := (cert.onPanic ok).1
    simp [Spending.check,result,ok,same]
  | false =>
    obtain ⟨_,empty,paid,_⟩ := success target args cert ok
    rw [show result r = ⟨false,[]⟩ by simp [result,ok,empty]]
    exact Payment.monitor paid

/-- A disallowed attempt must have an actual panic tag in the verified store
and roll back even tentative effects. A panicking attempt is not required to
reach its economic check, since it may run out of gas earlier. -/
theorem denied (target : recognized q.cls) (args : q.args = #[a])
    (ok : MeteredABI.accepts table q transfer r w)
    (no : decision (host q.before) q.ctx.caller a.val = none) :
    r.outcome.panic = true ∧ r.after = q.before ∧
    ∃ m, Certified q transfer r w m ∧
      m.read ⟨1,w.fixture.final.ap-3⟩ = some (word 1) := by
  obtain ⟨m,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp ok).2
  cases h : r.outcome.panic with
  | true =>
    have tag := cert.tag
    rw [h] at tag
    exact ⟨rfl,(cert.onPanic h).1,m,cert,tag⟩
  | false =>
    have actual := (success target args cert h).2.2.1
    rw [no] at actual
    contradiction

/-- Quantifies over arbitrary caller, amount, prestate, budget, step limit,
private memory and trace. Only the public program and entry type are checked
beforehand. No existence or honest execution premise. -/
theorem all_witnesses (target : recognized q.cls) (args : q.args = #[a])
    (ok : MeteredABI.accepts table q transfer r w) :
    Spending.check layout (host q.before) (host r.after) q.ctx.caller a.val (result r) = true ∧
    (∀ k, k ≠ layout.payer → k ≠ layout.recipient → k ≠ layout.grant →
      r.after.get k = q.before.get k) ∧
    ((q.ctx.caller ≠ q.before.get layout.spender ∨ q.before.get layout.grant < a.val) →
      r.outcome.panic = true ∧ r.after = q.before) ∧
    ((r.outcome.panic = true ∧ r.after = q.before ∧ ∃ s, replay q.before r.ops = some s) ∨
     (r.outcome.panic = false ∧ a.val < 2^128 ∧
      decision (host q.before) q.ctx.caller a.val = some (host r.after) ∧
      q.ctx.caller = q.before.get layout.spender ∧ a.val ≤ q.before.get layout.grant ∧
      r.after.get layout.grant + a.val = q.before.get layout.grant ∧
      r.after.get layout.payer + r.after.get layout.recipient =
        q.before.get layout.payer + q.before.get layout.recipient ∧
      r.after.events = q.before.events ++ [([layout.topic],[a.val])] ∧ r.outcome.words = [])) := by
  obtain ⟨m,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp ok).2
  have law := monitor target args cert
  refine ⟨law,Spending.frame law,?_,?_⟩
  · intro bad
    obtain ⟨panic,_⟩ := Spending.denied law bad
    exact ⟨panic,(cert.onPanic panic).1⟩
  · cases tag : r.outcome.panic with
    | true => exact .inl ⟨rfl,cert.onPanic tag⟩
    | false =>
      obtain ⟨typed,_,paid,_⟩ := success target args cert tag
      exact .inr ⟨rfl,typed,paid,Spending.settled law tag⟩

/-- The payment is made by the actual immediate parent. Caught child
failures and later parent panics both leave the old payment world visible. -/
theorem paired {parent child : Evidence} {published : World}
    (target : recognized child.request.cls) (entry : child.entry = transfer)
    (args : child.request.args = #[a]) (ok : pair parent child published) :
    parent.request.ctx.address = child.request.ctx.caller ∧
    ((child.result.outcome.panic = true ∨ parent.result.outcome.panic = true) →
      published = child.request.before) ∧
    (decision (host child.request.before) parent.request.ctx.address a.val = none →
      child.result.outcome.panic = true ∧ published = child.request.before) ∧
    (child.result.outcome.panic = false → parent.result.outcome.panic = false →
      decision (host child.request.before) parent.request.ctx.address a.val =
        some (host published)) := by
  obtain ⟨_,⟨m,cert⟩,_,_,_,caller,_,_,settled,reverted,_⟩ := pair_sound ok
  rw [entry] at cert
  refine ⟨caller.symm,fun h => reverted h.symm,?_,?_⟩
  · intro no
    cases tag : child.result.outcome.panic with
    | true => exact ⟨rfl,reverted (.inr tag)⟩
    | false =>
      have paid := (success target args cert tag).2.2.1
      rw [caller,no] at paid
      contradiction
  · intro inner outer
    rw [settled,settle,outer,← caller]
    exact (success target args cert inner).2.2.1

/-- Two successful requests to the same payment account, with the actual
first poststate as the second prestate, share one allowance and append two
events even if the two requested amounts are equal. -/
theorem successive {b : Felt} {q' : Request} {r' : Receipt} {w' : Witness}
    (target : recognized q.cls) (same : q'.cls = q.cls)
    (address : q'.ctx.address = q.ctx.address) (state : q'.before = r.after)
    (args : q.args = #[a]) (args' : q'.args = #[b])
    (first : MeteredABI.accepts table q transfer r w)
    (second : MeteredABI.accepts table q' transfer r' w')
    (paid : r.outcome.panic = false) (paid' : r'.outcome.panic = false) :
    q'.ctx.address = q.ctx.address ∧ q'.ctx.caller = q.ctx.caller ∧
    r'.after.get layout.grant + (a.val+b.val) = q.before.get layout.grant ∧
    r'.after.get layout.payer + r'.after.get layout.recipient =
      q.before.get layout.payer + q.before.get layout.recipient ∧
    r'.after.events = q.before.events ++ [([layout.topic],[a.val]),([layout.topic],[b.val])] := by
  obtain ⟨_,c⟩ := frame_sound (Bool.and_eq_true_iff.mp first).2
  obtain ⟨_,c'⟩ := frame_sound (Bool.and_eq_true_iff.mp second).2
  have one := (success target args c paid).2.2.1
  have two := (success (show recognized q'.cls from same.symm ▸ target) args' c' paid').2.2.1
  rw [state] at two
  exact ⟨address,Payment.successive one two⟩

#print axioms success
#print axioms monitor
#print axioms denied
#print axioms all_witnesses
#print axioms paired
#print axioms successive

end MeteredPayment
