import MeteredOZPayPackets

/-! Read consistency without assuming a witness. The static schedule
must read each marked balance or grant at its declared coordinate and
before any write to that word, even for the tentative failure journal. -/
open CairoVM CairoVM.Contracts.Metered MeteredPayment.Progress

namespace MeteredOZ.Pay

def declared (a : Actors) (b : Branch) (k : Nat) : Part → Bool
  | .payer => k == a.source
  | .recipient => k == a.sink
  | .grant => b.route.finite && k == a.authority
  | .zero => k == a.source+1 || k == a.sink+1 || (b.route.finite && k == a.authority+1)
  | .last => !b.route.direct && !b.route.finite && (k == a.authority || k == a.authority+1)
  | _ => false

def scheduled (a : Actors) (b : Branch) : List Nat → List Packet → Bool
  | _,[] => true
  | seen,.access false _ k d :: tail =>
    decide (k ∉ seen) && declared a b k d && scheduled a b seen tail
  | seen,.access true _ k _ :: tail => scheduled a b (k::seen) tail
  | seen,.info .. :: tail | seen,.log .. :: tail => scheduled a b seen tail

variable {a : Actors} {b : Branch} {x : Data} {s w : World} {k : Nat} {d : Part}

theorem initial_read (given : Opening a b s x) (ok : declared a b k d) :
    s.get k = d.value x := by
  cases d <;> simp only [declared,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      Bool.not_eq_true',Bool.false_eq_true] at ok <;> try contradiction
  case payer => exact ok.symm ▸ given.payer.1
  case recipient => exact ok.symm ▸ given.recipient.1
  case grant => exact ok.2.symm ▸ (given.finite ok.1).1
  case zero =>
    rcases ok with (rfl|rfl) | ⟨h,rfl⟩
    · exact given.payer.2
    · exact given.recipient.2
    · exact (given.finite h).2
  case last =>
    obtain ⟨⟨delegated,free⟩,keys⟩ := ok
    have h := given.unlimited (by simp [delegated]) (by simp [free])
    rcases keys with rfl|rfl
    · exact h.1
    · exact h.2

theorem available {seen : List Nat} {ws : List Packet} (ctx : Context)
    (given : Opening a b s x) (ok : scheduled a b seen ws)
    (same : ∀ i ∉ seen, w.get i = s.get i) :
    (replay w (ws.map (Packet.eval ctx x))).isSome := by
  induction ws generalizing seen w with
  | nil => rfl
  | cons j ws ih =>
    cases j with
    | info => exact ih ok same
    | log seg gas topic u v lo hi =>
      exact ih (w := {w with events := w.events ++ [([topic,u,v],[lo.value x,hi.value x])]}) ok same
    | access write gas key part =>
      cases write with
      | false =>
        simp only [scheduled,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨fresh,match_⟩,tail⟩ := ok
        have h := (same key fresh).trans (initial_read given match_)
        simp only [List.map_cons,Packet.eval,Bool.false_eq_true,↓reduceIte,replay,h]
        exact ih tail same
      | true =>
        apply ih (seen := key::seen) (w := {w with cells := (key,part.value x)::w.cells}) ok
        intro i unseen
        simp only [List.mem_cons,not_or] at unseen
        have ne : (i == key) = false := by simpa using unseen.1
        simpa [World.get,List.lookup,ne] using same i unseen.2

namespace Plan

def answer (p : Plan) : Outcome := ⟨p.b.route.panic,[p.b.route.answer]⟩

def committed (p : Plan) (s : World) (x : Data) : World :=
  (close s (p.ops x) p.answer).getD s

theorem settlement_ok {p : Plan} (given : Opening p.a p.b s x)
    (ok : scheduled p.a p.b [] p.packets) :
    close s (p.ops x) p.answer = some (p.committed s x) := by
  have h := available (p.b.route.context p.a) given ok (w := s) (fun _ _ => rfl)
  change (replay s (p.ops x)).isSome = true at h
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
  simp [committed,close,ht]

theorem closed (p : Plan) (x : Data) : ((p.ops x).filter Op.edge).isEmpty = true := by
  suffices (p.ops x).filter Op.edge = [] by simp [this]
  rw [List.filter_eq_nil_iff]
  intro v hv
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  cases w with
  | access w _ _ _ => cases w <;> simp [Packet.eval,Op.edge]
  | _ => simp [Packet.eval,Op.edge]

#print axioms initial_read
#print axioms available
#print axioms settlement_ok
#print axioms closed
end Plan
end MeteredOZ.Pay
