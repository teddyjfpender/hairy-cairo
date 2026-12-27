import MeteredPaymentEntryFacts
import MeteredPaymentReply

/-! A successful balances getter returns exactly the three latest storage
values, in order and in range. Even if a different witness panics, the
entire state is unchanged. A getter's result is tied to its output span. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace HairyCairoSpec.Host.Payment

namespace MeteredPayment.Entries
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {q : Request} {r : Receipt} {w : Witness} {m : Store}

private theorem slots (c : Certified q getter r w m) (top : w.fixture.final.ap = 62)
    (facts : All m readSlots) : slot m 12 = ptr 3 0 ∧ r.stop = 21 ∧
    ∃ a b d : Small, slot m 19 = word a.val ∧ slot m 26 = word b.val ∧ slot m 33 = word d.val := by
  have rc := slot_eq (inputFor c rfl 0 _ rfl)
  have sys := slot_eq (inputFor c rfl 2 _ rfl)
  have response := slot_eq c.system
  rw [top] at response
  simp only [readSlots,head,Fact.Holds] at facts
  obtain ⟨base,cursor,payer,recipient,grant,stop,ret,_⟩ := facts
  rw [rc] at base
  rw [sys] at cursor
  rw [cursor,← ret,response] at stop
  rw [plusOne base] at payer recipient grant
  have range := narrowFor c rfl
  obtain ⟨a,ha⟩ := range 1 _ payer
  obtain ⟨b,hb⟩ := range 2 _ recipient
  obtain ⟨d,hd⟩ := range 3 _ grant
  exact ⟨cursor,stop21 (r := r) stop,a,b,d,ha,hb,hd⟩

private theorem three {a b : Address}
    (sum : ValueSum (.relocatable a) (word 3) (.relocatable b)) : b.offset = a.offset+3 := by
  obtain ⟨z,h,hz⟩ := sum
  have bound : a.offset < 2^64 := h.1.2.2
  have sm : a.offset+3 < feltModulus := by
    have : 2^64+3 < feltModulus := by decide
    omega
  rw [Value.relocatable.inj hz,← h.2.2]
  simp [Felt.ofNat,Fin.val_add,Fin.ofNat,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt
    (show a.offset < feltModulus by omega)]

private theorem payload {a b d : Small} (c : Certified q getter r w m)
    (top : w.fixture.final.ap = 62) (facts : All m output)
    (ha : slot m 19 = word a.val) (hb : slot m 26 = word b.val) (hd : slot m 33 = word d.val) :
    r.outcome.words = [a.val,b.val,d.val] := by
  have start := slot_eq c.start
  have finish := slot_eq c.finish
  rw [top] at start finish
  simp only [output,head,Fact.Holds] at facts
  obtain ⟨u,v,z,x,y,t,lo,hi,_⟩ := facts
  rw [← lo,start] at x y t hi
  rw [u,ha] at x
  rw [v,hb] at y
  rw [z,hd] at t
  rw [finish] at hi
  have span := c.span.2
  rw [three hi] at span
  have len : r.outcome.words.length = 3 := Nat.add_left_cancel span
  apply List.ext_getElem len
  intro i inside _
  have h := c.payload ⟨i,inside⟩
  have index : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases index with rfl | rfl | rfl
  · exact Option.some.inj (h.symm.trans (Progress.numeric x (small a)))
  · exact Option.some.inj (h.symm.trans (Progress.numeric y (small b)))
  · exact Option.some.inj (h.symm.trans (Progress.numeric t (small d)))

private theorem readback (ok : covered q.cls) (c : Certified q getter r w m)
    (success : r.outcome.panic = false) :
    let a := q.before.get layout.payer
    let b := q.before.get layout.recipient
    let d := q.before.get layout.grant
    r.after = q.before ∧ a < B ∧ b < B ∧ d < B ∧ r.outcome.words = [a,b,d] ∧
    ∃ g h i, r.ops = [.read g layout.payer a,.read h layout.recipient b,.read i layout.grant d] := by
  have target := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨top,common,_⟩ := path (g := getGoal) c rfl target success
  simp only [getGoal,append] at common
  obtain ⟨body,returned,first,second,third⟩ := common
  obtain ⟨sys,stop,a,b,d,ha,hb,hd⟩ := slots c top body
  have words := payload c top returned ha hb hd
  have journal := c.journal
  rw [stop] at journal
  obtain ⟨x,xs,_,eq,h,t⟩ := pop journal (by decide)
  obtain ⟨g,rfl⟩ := readAt sys first (by decide) (small a) ha h
  obtain ⟨y,ys,_,eq',h',t'⟩ := pop (i := 7) t (by decide)
  obtain ⟨h,rfl⟩ := readAt sys second (by decide) (small b) hb h'
  obtain ⟨z,zs,_,eq'',h'',t''⟩ := pop (i := 14) t' (by decide)
  obtain ⟨i,rfl⟩ := readAt sys third (by decide) (small d) hd h''
  rw [eq',eq'',done t''] at eq
  have state := (c.onSuccess success).1
  rw [eq] at state
  simp only [replay] at state
  split at state <;> try contradiction
  rename_i payer
  split at state <;> try contradiction
  rename_i recipient
  split at state <;> try contradiction
  rename_i grant
  dsimp only
  rw [payer,recipient,grant]
  exact ⟨(Option.some.inj state).symm,a.isLt,b.isLt,d.isLt,words,g,h,i,eq⟩

/-- Read-only behavior and exact successful output for every accepted getter.
No hypothesis supplies a type-correct prestate or a known result. -/
theorem balances_all {table : List (Entry × MeteredABI.Signature)} (ok : covered q.cls)
    (accepted : MeteredABI.accepts table q getter r w) :
    let a := q.before.get layout.payer
    let b := q.before.get layout.recipient
    let d := q.before.get layout.grant
    r.after = q.before ∧ (r.outcome.panic = false →
      a < B ∧ b < B ∧ d < B ∧ r.outcome.words = [a,b,d] ∧
      ∃ g h i, r.ops = [.read g layout.payer a,.read h layout.recipient b,.read i layout.grant d]) := by
  obtain ⟨m,c⟩ := frame_sound (Bool.and_eq_true_iff.mp accepted).2
  cases success : r.outcome.panic with
  | false =>
    have law := readback ok c success
    exact ⟨law.1,fun _ => law.2⟩
  | true => exact ⟨(c.onPanic success).1,by intro h; contradiction⟩

#print axioms balances_all
end MeteredPayment.Entries
