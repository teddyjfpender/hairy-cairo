import MeteredOZSpendBounds
import MeteredHistory

/-! Bind a typed spending instruction to one original metered request.
The theorem is about every accepted trace, including private branches
and memory supplied by an untrusted producer. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredHistory

namespace MeteredOZ.Spend

abbrev Account := Fin (2^251)

inductive Command where
  | transfer (recipient : Account) (amount : Amount)
  | approve (spender : Account) (amount : Amount)
  | transferFrom (payer recipient : Account) (amount : Amount)

def Command.entry : Command → Entry
  | .transfer .. => sendEntry
  | .approve .. => approveEntry
  | .transferFrom .. => spendEntry

def Command.args : Command → Array Felt
  | .transfer b n | .approve b n => data b.val n
  | .transferFrom a b n => dataFrom a.val b.val n

def Command.decision (s : World) (caller : Nat) : Command → Option World
  | .transfer b n => sendDecision s caller b.val n
  | .approve b n => grantDecision s caller b.val n.value
  | .transferFrom a b n => spendDecision s a.val b.val caller n

def pairKeys (k : Nat) := [k,k+1]

def Command.keys (caller : Nat) : Command → List Nat
  | .transfer b _ => pairKeys (balance caller) ++ pairKeys (balance b.val)
  | .approve b _ => pairKeys (grant caller b.val)
  | .transferFrom a b _ =>
    pairKeys (grant a.val caller) ++ pairKeys (balance a.val) ++ pairKeys (balance b.val)

variable {table : Table} {cls : Class} {q : Request} {r : Receipt} {w : Witness}
  {c : Command} {a b k caller : Nat} {s t : World} {n : Amount}

private theorem outside_transfer (paid : sendDecision s a b n = some t)
    (untouched : k ∉ pairKeys (balance a) ++ pairKeys (balance b)) :
    t.get k = s.get k := by
  simp only [pairKeys,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at untouched
  obtain ⟨_,_,_,_,_,_,rfl⟩ := send_ok paid
  obtain ⟨⟨al,ah⟩,bl,bh⟩ := untouched
  exact (set_frame _ _ _ bl bh).trans (set_frame s _ _ al ah)

private theorem outside_approval {v : Nat} (granted : grantDecision s a b v = some t)
    (untouched : k ∉ pairKeys (grant a b)) : t.get k = s.get k := by
  simp only [pairKeys,List.mem_cons,List.not_mem_nil,or_false,not_or] at untouched
  rw [(grant_ok granted).2.2.2]
  exact set_frame s _ _ untouched.1 untouched.2

theorem decision_frame (paid : c.decision s caller = some t) (away : k ∉ c.keys caller) :
    t.get k = s.get k := by
  cases c with
  | transfer => exact outside_transfer paid away
  | approve => exact outside_approval paid away
  | transferFrom a b n =>
    change spendDecision s a.val b.val caller n = some t at paid
    obtain ⟨u,charged,transferred⟩ := Option.bind_eq_some_iff.mp paid
    rw [Command.keys,List.append_assoc,List.mem_append,not_or] at away
    rw [outside_transfer transferred away.2]
    rcases (charge_ok charged).2.2 with ⟨_,rfl⟩ | ⟨_,granted⟩
    · rfl
    exact outside_approval granted away.1

/-- The static obligations are evaluated on exactly the same class and
table as the accepted frame. No check of the business rule is an input. -/
theorem successful (image : target table q.cls) (args : q.args = c.args)
    (receipt : MeteredABI.accepts table q c.entry r w) (ok : r.outcome.panic = false) :
    r.outcome.words = [1] ∧ c.decision q.before q.ctx.caller = some r.after := by
  obtain ⟨_,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp receipt).2
  have applied := (cert.onSuccess ok).1
  simp only [target,Bool.and_eq_true] at image
  obtain ⟨⟨⟨_,single⟩,approval⟩,delegated⟩ := image
  cases c with
  | transfer b n =>
    obtain ⟨ha,hb,out,gas,update,ops⟩ := transfer_journal single args b.isLt receipt ok
    rw [ops] at applied
    exact ⟨out,replay_send (gas := gas) (p := 5) ha hb update applied⟩
  | approve b n =>
    obtain ⟨ha,hb,out,gas,ops⟩ := approve_journal approval args b.isLt receipt ok
    rw [ops] at applied
    obtain ⟨u,granted,last⟩ := replay_grant (s := q.before) (rest := []) (x := n)
      (gas := gas) (p := 5) (t := r.after) ha hb (by rw [List.append_nil]; exact applied)
    exact ⟨out,granted.trans last⟩
  | transferFrom a b n =>
    obtain ⟨ha,hb,out,gas,charged,update,ops⟩ :=
      transfer_from_journal delegated args a.isLt b.isLt receipt ok
    rw [ops] at applied
    exact ⟨out,replay_spend (gas := gas) ha hb charged update applied⟩

/-- A failed frame must have an actual panic bit in immutable memory.
Its attempted journal has to replay even though none of it is committed. -/
def RolledBack (q : Request) (c : Command) (r : Receipt) (w : Witness) : Prop :=
  r.outcome.panic = true ∧ r.after = q.before ∧ (∃ u, replay q.before r.ops = some u) ∧
  ∃ m, Certified q c.entry r w m ∧
    m.read ⟨1,w.fixture.final.ap-3⟩ = some (word 1)

theorem all_witnesses (image : target table q.cls) (args : q.args = c.args)
    (receipt : MeteredABI.accepts table q c.entry r w) :
    RolledBack q c r w ∨
      (r.outcome.panic = false ∧ r.outcome.words = [1] ∧
        c.decision q.before q.ctx.caller = some r.after) := by
  cases h : r.outcome.panic with
  | false => exact .inr ⟨rfl,successful image args receipt h⟩
  | true =>
    obtain ⟨m,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp receipt).2
    obtain ⟨prior,replayed⟩ := cert.onPanic h
    have tag := cert.tag
    rw [h] at tag
    exact .inl ⟨h,prior,replayed,m,cert,tag⟩

theorem denied (image : target table q.cls) (args : q.args = c.args)
    (receipt : MeteredABI.accepts table q c.entry r w)
    (no : c.decision q.before q.ctx.caller = none) : RolledBack q c r w := by
  rcases all_witnesses image args receipt with failed | ⟨_,_,paid⟩
  · exact failed
  rw [no] at paid
  contradiction

theorem isolated (image : target table q.cls) (args : q.args = c.args)
    (receipt : MeteredABI.accepts table q c.entry r w)
    (away : k ∉ c.keys q.ctx.caller) : r.after.get k = q.before.get k := by
  rcases all_witnesses image args receipt with failed | ⟨_,_,paid⟩
  · rw [failed.2.1]
  exact decision_frame paid away

/-- Two successful receipts agree on the complete world and outcome, even
if they were produced with different memory assignments and CPU traces. -/
theorem agreement {r' : Receipt} {w' : Witness}
    (image : target table q.cls) (args : q.args = c.args)
    (one : MeteredABI.accepts table q c.entry r w) (two : MeteredABI.accepts table q c.entry r' w')
    (first : r.outcome.panic = false) (second : r'.outcome.panic = false) :
    r.after = r'.after ∧ r.outcome = r'.outcome := by
  obtain ⟨left,x⟩ := successful image args one first
  obtain ⟨right,y⟩ := successful image args two second
  refine ⟨Option.some.inj (x.symm.trans y),?_⟩
  rw [← show Outcome.mk r.outcome.panic r.outcome.words = r.outcome from rfl,
    ← show Outcome.mk r'.outcome.panic r'.outcome.words = r'.outcome from rfl,first,second,left,right]

#print axioms decision_frame
#print axioms successful
#print axioms all_witnesses
#print axioms denied
#print axioms isolated
#print axioms agreement
end MeteredOZ.Spend
