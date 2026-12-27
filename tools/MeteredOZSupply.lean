import MeteredOZOwner

/-! The two ERC20Upgradeable supply aliases call the same routine.
Recover the upper storage key from the checked addition and prove both
limbs and their order even if the private memory was supplied by a third party. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPrice MeteredPayment MeteredPayment.Progress MeteredPayment.Entries

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open CairoVM.Execution.Base

variable {q : Request} {r : Receipt} {w : Witness} {m : Store} {table : List (Entry × MeteredABI.Signature)}

variable {v : View}

private theorem upper (lower : All m (storageAt 12 false 0 17 13 18 19 supplyKey))
    (facts : All m upperKey) : All m (storageAt 12 false 7 24 23 25 26 (supplyKey+1)) := by
  simp only [storageAt,head,Fact.Holds] at lower
  have key : slot m 13 = word supplyKey := lower.2.2.1
  simp only [upperKey,head,Fact.Holds] at facts
  obtain ⟨kind,sys,add,high,flag,reply,value,_⟩ := facts
  rw [key] at add
  have location := appendWord (by decide) add
  simp only [storageAt,head,Fact.Holds]
  exact ⟨kind,sys,location,high,flag,reply,value,by simp [All]⟩

private theorem slots (c : Certified q v.entry r w m) (top : w.fixture.final.ap = 58)
    (facts : All m supplyFacts) : slot m 12 = ptr 3 0 ∧ r.stop = 14 ∧
    ∃ a b : Small, slot m 19 = word a.val ∧ slot m 26 = word b.val := by
  have rc := slot_eq (inputFor c (port v) 0 _ rfl)
  have sys := slot_eq (inputFor c (port v) 2 _ rfl)
  have response := slot_eq c.system
  rw [top] at response
  simp only [supplyFacts,head,Fact.Holds] at facts
  obtain ⟨base,cursor,lo,hi,stop,ret,_⟩ := facts
  rw [rc] at base
  rw [sys] at cursor
  rw [cursor,← ret,response] at stop
  rw [plusOne base] at lo hi
  have range := narrowFor c (port v)
  obtain ⟨a,ha⟩ := range 1 _ lo
  obtain ⟨b,hb⟩ := range 2 _ hi
  exact ⟨cursor,lengthSum (by decide) stop,a,b,ha,hb⟩

private theorem payload {a b : Small} (c : Certified q v.entry r w m)
    (top : w.fixture.final.ap = 58) (facts : All m supplySpan)
    (ha : slot m 19 = word a.val) (hb : slot m 26 = word b.val) :
    r.outcome.words = [a.val,b.val] := by
  have start := slot_eq c.start
  have finish := slot_eq c.finish
  rw [top] at start finish
  simp only [supplySpan,head,Fact.Holds] at facts
  obtain ⟨u,z,x,y,lo,hi,_⟩ := facts
  rw [← lo,start] at x y hi
  rw [u,ha] at x
  rw [z,hb] at y
  rw [finish] at hi
  have span := c.span.2
  rw [lengthSum (by decide) hi] at span
  have len : r.outcome.words.length = 2 := Nat.add_left_cancel span
  apply List.ext_getElem len
  intro i inside _
  have h := c.payload ⟨i,inside⟩
  have index : i = 0 ∨ i = 1 := by omega
  rcases index with rfl | rfl
  · exact Option.some.inj (h.symm.trans (Progress.numeric x (small a)))
  · exact Option.some.inj (h.symm.trans (Progress.numeric y (small b)))

def readings (s : World) (r : Receipt) :=
  let lo := s.get supplyKey
  let hi := s.get (supplyKey+1)
  lo < B ∧ hi < B ∧ r.outcome.words = [lo,hi] ∧
    ∃ g h, r.ops = [.read g supplyKey lo,.read h (supplyKey+1) hi]

private theorem readback (ok : recognizes q.cls v) (kind : v ≠ .owner)
    (c : Certified q v.entry r w m) (success : r.outcome.panic = false) :
    r.after = q.before ∧ readings q.before r := by
  have goal : v.goal = supplyGoal := by cases v <;> first | contradiction | rfl
  have walk := enforced ok c success
  rw [goal] at walk
  obtain ⟨top,common,_⟩ := walk
  simp only [supplyGoal,append] at common
  obtain ⟨body,returned,first,second⟩ := common
  obtain ⟨sys,stop,a,b,ha,hb⟩ := slots c top body
  have words := payload c top returned ha hb
  have journal := c.journal
  rw [stop] at journal
  obtain ⟨x,xs,_,eq,h,t⟩ := pop journal (by decide)
  obtain ⟨g,rfl⟩ := readAt sys first (by decide) (small a) ha h
  obtain ⟨y,ys,_,eq',h',t'⟩ := pop (i := 7) t (by decide)
  obtain ⟨h,rfl⟩ := readAt sys (upper first second) (by decide) (small b) hb h'
  rw [eq',done t'] at eq
  have state := (c.onSuccess success).1
  rw [eq] at state
  simp only [replay] at state
  split at state <;> try contradiction
  rename_i low
  split at state <;> try contradiction
  rename_i high
  unfold readings
  rw [low,high]
  exact ⟨(Option.some.inj state).symm,a.isLt,b.isLt,words,g,h,eq⟩

/-- Both total_supply and totalSupply preserve storage and events. A
success reads exactly the two consecutive live u128 cells and returns
them in low, high order. Rollback holds on any panic. -/
theorem supply_all (ok : recognizes q.cls v) (kind : v ≠ .owner)
    (accepted : MeteredABI.accepts table q v.entry r w) :
    r.after = q.before ∧ (r.outcome.panic = false → readings q.before r) := by
  obtain ⟨m,c⟩ := frame_sound (Bool.and_eq_true_iff.mp accepted).2
  cases success : r.outcome.panic with
  | false =>
    have law := readback ok kind c success
    exact ⟨law.1,fun _ => law.2⟩
  | true => exact ⟨(c.onPanic success).1,by intro h; contradiction⟩

#print axioms supply_all
end MeteredOZ
