import MeteredOZGoals

/-! Exact owner read for ERC20Upgradeable. The address split and its
range-check cells come from the executed instructions, including the
fixed multiplier and low-part bias. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPrice MeteredPayment MeteredPayment.Progress MeteredPayment.Entries

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open CairoVM.Execution.Base

variable {q : Request} {r : Receipt} {w : Witness} {m : Store} {table : List (Entry × MeteredABI.Signature)}

theorem lengthSum {a b : Address} {n : Nat} (short : n ≤ 14)
    (sum : ValueSum (.relocatable a) (word n) (.relocatable b)) : b.offset = a.offset+n := by
  obtain ⟨z,h,hz⟩ := sum
  have bound : a.offset < 2^64 := h.1.2.2
  have sm : a.offset+n < feltModulus := by
    have : 2^64+14 < feltModulus := by decide
    omega
  rw [Value.relocatable.inj hz,← h.2.2]
  simp [Felt.ofNat,Fin.val_add,Fin.ofNat,Nat.mod_eq_of_lt sm,
    Nat.mod_eq_of_lt (show n < feltModulus by omega),
    Nat.mod_eq_of_lt (show a.offset < feltModulus by omega)]

private theorem address (c : Certified q View.owner.entry r w m)
    (facts : All m addressFacts) : ∃ a, a < 2^251 ∧ slot m 14 = word a := by
  have rc := slot_eq (inputFor c rfl 0 _ rfl)
  have range := narrowFor c rfl
  simp only [addressFacts,head,Fact.Holds] at facts
  obtain ⟨⟨coefficient,source,scaled⟩,sum,hi,lo,biased,bump,_⟩ := facts
  rw [rc] at hi lo bump
  obtain ⟨upper,hu⟩ := range 1 _ hi
  obtain ⟨lower,hl⟩ := range 2 _ lo
  obtain ⟨shift,hs⟩ := range 3 _ bump
  have fits : lower.val + bias < feltModulus := by
    have bound : lower.val < B := lower.isLt
    have : B + bias < feltModulus := by decide
    omega
  rw [hl,hs] at biased
  have narrowLow : lower.val < limb := by
    have := val (small shift) fits (appendWord fits biased)
    have eq : bias + limb = B := by decide
    have lt : shift.val < B := shift.isLt
    omega
  have bound : upper.val * limb + lower.val < 2^251 := by
    have := upper.isLt
    unfold limb at *
    omega
  have same : coefficient = Felt.ofNat upper.val := Value.felt.inj (source.symm.trans hu)
  rw [same] at scaled
  have product : slot m 17 = word (upper.val * limb) := by
    rw [scaled]
    apply congrArg Value.felt
    apply Fin.ext
    simp only [Felt.ofNat,Fin.val_mul]
    exact (Nat.mul_mod ..).symm
  rw [product,hl] at sum
  exact ⟨_,bound,appendWord (bound.trans (by decide)) sum⟩

private theorem readback (ok : recognizes q.cls .owner)
    (c : Certified q View.owner.entry r w m) (success : r.outcome.panic = false) :
    let a := q.before.get ownerKey
    r.after = q.before ∧ a < 2^251 ∧ r.outcome.words = [a] ∧
    ∃ g, r.ops = [.read g ownerKey a] := by
  obtain ⟨top,common,_⟩ := enforced ok c success
  change w.fixture.final.ap = 28 at top
  simp only [View.goal,ownerGoal,append] at common
  obtain ⟨split,span,first⟩ := common
  obtain ⟨a,bound,eq⟩ := address c split
  have range : a < feltModulus := bound.trans (by decide)
  have sys := slot_eq (inputFor c rfl 2 _ rfl)
  have response := slot_eq c.system
  have start := slot_eq c.start
  have finish := slot_eq c.finish
  rw [top] at response start finish
  simp only [ownerSpan,head,Fact.Holds] at span
  obtain ⟨value,beginning,step,limit,_⟩ := span
  rw [← beginning,start] at value step
  rw [finish] at step
  rw [eq] at value
  rw [sys,response] at limit
  have stop : r.stop = 7 := lengthSum (by decide) limit
  have length := c.span.2
  rw [lengthSum (by decide) step] at length
  have words : r.outcome.words = [a] := by
    have len : r.outcome.words.length = 1 := Nat.add_left_cancel length
    apply List.ext_getElem len
    intro i inside _
    have zero : i = 0 := by omega
    subst i
    exact Option.some.inj ((c.payload ⟨0,inside⟩).symm.trans (Progress.numeric value range))
  have journal := c.journal
  rw [stop] at journal
  obtain ⟨x,xs,_,record,h,t⟩ := pop journal (by decide)
  obtain ⟨g,rfl⟩ := readAt sys first (by decide) range eq h
  rw [done t] at record
  have state := (c.onSuccess success).1
  rw [record] at state
  simp only [replay] at state
  split at state <;> try contradiction
  rename_i live
  dsimp only
  rw [live]
  exact ⟨(Option.some.inj state).symm,bound,words,g,record⟩

/-- For any accepted witness, storage and events are unchanged. A success
returns the one live 251-bit owner and reads exactly its designated slot. -/
theorem owner_all (ok : recognizes q.cls .owner)
    (accepted : MeteredABI.accepts table q View.owner.entry r w) :
    let a := q.before.get ownerKey
    r.after = q.before ∧ (r.outcome.panic = false →
      a < 2^251 ∧ r.outcome.words = [a] ∧ ∃ g, r.ops = [.read g ownerKey a]) := by
  obtain ⟨m,c⟩ := frame_sound (Bool.and_eq_true_iff.mp accepted).2
  cases success : r.outcome.panic with
  | false =>
    have law := readback ok c success
    exact ⟨law.1,fun _ => law.2⟩
  | true => exact ⟨(c.onPanic success).1,by intro h; contradiction⟩

#print axioms lengthSum
#print axioms owner_all
end MeteredOZ
