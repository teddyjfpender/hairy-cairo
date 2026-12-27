import MeteredOZWideTape

/-! Read consistency without assuming a witness. The static schedule
must read each marked balance or grant at its declared coordinate and
before any write to that word, even for the tentative failure journal. -/
open CairoVM CairoVM.Contracts.Metered
open MeteredPayment.Progress (base)
open MeteredOZ.Pay (Actors pieces)

namespace MeteredOZ.Wide

def points (i j : Nat) (v : Part) (pair : Twins) :=
  decide ((i = j ∧ v.expression = pair.lo) ∨ (i = j+1 ∧ v.expression = pair.hi))

def declared (a : Actors) (b : Branch) (i : Nat) (v : Part) :=
  (!b.gate.denied && points i a.source v (debit b)) ||
  (!b.debit.denied && points i a.sink v (credit b)) ||
  (!b.gate.directCall && points i a.authority v (grantWords b))

def scheduled (a : Actors) (b : Branch) : List Nat → List Packet → Bool
  | _,[] => true
  | seen,.access false _ k d :: tail =>
    decide (k ∉ seen) && declared a b k d && scheduled a b seen tail
  | seen,.access true _ k _ :: tail => scheduled a b (k::seen) tail
  | seen,.info .. :: tail | seen,.log .. :: tail => scheduled a b seen tail

variable {a : Actors} {b : Branch} {x : Data} {s w : World} {k : Nat} {d : Part}

private theorem prior {v : Twins} {z : Pair} {j : Nat} (same : Pair.get s j = z)
    (small : z.small) (uses : v.evaluates x z) (atKey : points k j d v) :
    s.get k = d.value x := by
  unfold points at atKey
  rcases of_decide_eq_true atKey with (⟨slot,lo⟩|⟨slot,hi⟩)
  · have l : s.get j = z.lo := congrArg Pair.lo same
    rw [slot,l,Part.value,lo,uses.1]
    exact (Nat.mod_eq_of_lt (small.1.trans (by decide : MeteredPayment.B < feltModulus))).symm
  · have h : s.get (j+1) = z.hi := congrArg Pair.hi same
    rw [slot,h,Part.value,hi,uses.2]
    exact (Nat.mod_eq_of_lt (small.2.trans (by decide : MeteredPayment.B < feltModulus))).symm

theorem initial_read (fit : Fits b x) (given : Opening a b s x) (ok : declared a b k d) :
    s.get k = d.value x := by
  simp only [declared,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rcases ok with (⟨used,p⟩|⟨used,p⟩)|⟨used,p⟩
  · exact prior given.payer fit.payer (debit_eval fit (by simp [used])) p
  · exact prior given.recipient fit.recipient (credit_eval fit (by simp [used])) p
  · have need : ¬b.gate.directCall := by simp [used]
    exact prior (given.grant need) fit.grant (grant_eval fit need) p

theorem available {seen : List Nat} {ws : List Packet} (ctx : Context)
    (fit : Fits b x) (given : Opening a b s x) (ok : scheduled a b seen ws)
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
        have h := (same key fresh).trans (initial_read fit given match_)
        simp only [List.map_cons,Packet.eval,Bool.false_eq_true,↓reduceIte,replay,h]
        exact ih tail same
      | true =>
        apply ih (seen := key::seen) (w := {w with cells := (key,part.value x)::w.cells}) ok
        intro i unseen
        simp only [List.mem_cons,not_or] at unseen
        have ne : (i == key) = false := by simpa using unseen.1
        simpa [World.get,List.lookup,ne] using same i unseen.2

namespace Plan

def answer (p : Plan) : Outcome := ⟨p.b.panic,[p.b.answer]⟩

def committed (p : Plan) (s : World) (x : Data) : World :=
  (close s (p.ops x) p.answer).getD s

theorem settlement_ok {p : Plan} (fit : Fits p.b x) (given : Opening p.a p.b s x)
    (ok : scheduled p.a p.b [] p.packets) :
    close s (p.ops x) p.answer = some (p.committed s x) := by
  have h := available (p.b.context p.a) fit given ok (w := s) (fun _ _ => rfl)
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
end MeteredOZ.Wide
