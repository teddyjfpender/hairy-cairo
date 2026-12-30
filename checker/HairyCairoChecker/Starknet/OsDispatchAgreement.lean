import HairyCairoChecker.Starknet.OsDispatchUnique

/-! # Agreement on every observed range and builtin handoff

Two schedules for one memory and CPU trace can use different cuts. Once
the dispatch and chain checks succeed, all in-bounds endpoints, count
addresses and OS gap counts agree. This needs no builtin function model.
It does not identify intermediate OS operations inside a gap.
-/

namespace HairyCairoChecker.V1.OsDispatch

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust
open HairyCairoChecker.V1.OsObserved HairyCairoChecker.V1.OsDispatchChain

/-- The range split and all used fields, including the final handoff.
Values of the schedule functions outside these bounds are irrelevant. -/
def SameRange (k : Nat) (a b : OsRange) : Prop :=
  a.base = b.base ∧ a.stop = b.stop ∧ a.received = b.received ∧
  a.returned = b.returned ∧ a.split = b.split ∧
  (∀ i, i ≤ k → a.before i = b.before i) ∧
  ∀ i, i < k → a.after i = b.after i ∧ a.cell i = b.cell i

/-- The other segments have no split. Their OS usage includes a gap
before the first call and another after the last. With zero calls there
is a single gap. -/
def SameSegment (k : Nat) (a b : OsSegment) : Prop :=
  a.base = b.base ∧ a.stop = b.stop ∧ a.received = b.received ∧
  a.returned = b.returned ∧
  (∀ i, i ≤ k → a.before i = b.before i ∧ a.own i = b.own i) ∧
  ∀ i, i < k → a.after i = b.after i ∧ a.cell i = b.cell i

/-- Uniqueness of all finite schedule data used by the chain predicates. -/
structure Agreement (t u : Schedule) : Prop where
  /-- Same number of contract windows. -/
  count : t.visits.size = u.visits.size
  /-- The ordered frames agree after field normalization. -/
  visits : t.visits.toList.map normalized = u.visits.toList.map normalized
  /-- The count addresses also agree as natural numbers. -/
  cursor : ∀ i, ∀ a : i < t.visits.size, ∀ b : i < u.visits.size, t.visits[i].rc = u.visits[i].rc
  /-- The common allocation, split and range handoffs. -/
  range : SameRange t.visits.size t.range u.range
  /-- Every tracked segment, including both modular kinds. -/
  segments : ∀ K, SameSegment t.visits.size (t.segment K) (u.segment K)

variable {m : Memory} {tr : Nat → Registers} {n : Nat} {t u : Schedule}
  {c c' : Cuts} {K : Trust.Kind}

private theorem ranges (a : Executed m tr n c t.range) (b : Executed m tr n c' u.range)
    (same : t.visits.toList.map normalized = u.visits.toList.map normalized)
    (l : OsDispatchChain.rangeCheck m tr t = true) (r : OsDispatchChain.rangeCheck m tr u = true) :
    SameRange t.visits.size t.range u.range := by
  have size := unique_count same
  simp only [OsDispatchChain.rangeCheck,Bool.and_eq_true,decide_eq_true_eq] at l r
  obtain ⟨⟨⟨oa,inp,out,_,finish⟩,left⟩,_⟩ := l
  obtain ⟨⟨⟨ob,inp',out',_,finish'⟩,right⟩,_⟩ := r
  have received := Option.some.inj (a.input.symm.trans b.input)
  have returned := Option.some.inj (a.output.symm.trans b.output)
  have split := Option.some.inj (a.split.symm.trans b.split)
  have step (i : Nat) (lt : i < t.visits.size) :
      t.range.before i = u.range.before i ∧ t.range.after i = u.range.after i ∧
      t.range.cell i = u.range.cell i := by
    have rt : i < u.visits.size := by omega
    obtain ⟨_,_,_,rc,p,q⟩ := unique_at same oa ob lt rt
    have x := List.all_eq_true.mp left i (List.mem_range.mpr lt)
    have y := List.all_eq_true.mp right i (List.mem_range.mpr rt)
    simp only [handoff,dite_eq_left lt,decide_eq_true_eq] at x
    simp only [handoff,dite_eq_left rt,decide_eq_true_eq] at y
    rw [rc,p,q] at x
    exact ⟨Option.some.inj (x.2.1.symm.trans y.2.1),
      Option.some.inj (x.2.2.1.symm.trans y.2.2.1), x.1.trans y.1.symm⟩
  refine ⟨inp.symm.trans (received.trans inp'),out.symm.trans (returned.trans out'),
    received,returned,split,?_,fun i lt => (step i lt).2⟩
  intro i le
  by_cases lt : i < t.visits.size
  · exact (step i lt).1
  rw [show i = t.visits.size by omega]
  rw [← size] at finish'
  exact Option.some.inj (finish.symm.trans finish')

private theorem gapCount {x y : Felt} {j k : Nat}
    (l : gap K x y j = true) (r : gap K x y k = true) : j = k := by
  have a := (of_decide_eq_true l).1
  have b := (of_decide_eq_true r).1
  exact Nat.eq_of_mul_eq_mul_right (show 0 < K.width by cases K <;> decide)
    (Nat.add_left_cancel (a.trans b.symm))

private theorem segment (a : Executed m tr n c t.range) (b : Executed m tr n c' u.range)
    (same : t.visits.toList.map normalized = u.visits.toList.map normalized)
    (oa : order t = true) (ob : order u = true)
    (l : segmentCheck m tr n c t K = true) (r : segmentCheck m tr n c' u K = true) :
    SameSegment t.visits.size (t.segment K) (u.segment K) := by
  have size := unique_count same
  simp only [segmentCheck,Bool.and_eq_true,decide_eq_true_eq] at l r
  obtain ⟨⟨⟨_,inp,out,arg,slot,source⟩,first⟩,left⟩ := l
  obtain ⟨⟨⟨_,inp',out',arg',slot',source'⟩,first'⟩,right⟩ := r
  have received := Option.some.inj (arg.symm.trans arg')
  have returned := Option.some.inj (slot.symm.trans slot')
  have step (i : Nat) (lt : i < t.visits.size) :
      (t.segment K).before i = (u.segment K).before i ∧
      (t.segment K).after i = (u.segment K).after i ∧
      (t.segment K).cell i = (u.segment K).cell i ∧
      gap K ((t.segment K).after i) ((t.segment K).before (i+1)) ((t.segment K).own (i+1)) = true ∧
      gap K ((u.segment K).after i) ((u.segment K).before (i+1)) ((u.segment K).own (i+1)) = true := by
    have rt : i < u.visits.size := by omega
    obtain ⟨_,_,_,rc,p,q⟩ := unique_at same oa ob lt rt
    have x := List.all_eq_true.mp left i (List.mem_range.mpr lt)
    have y := List.all_eq_true.mp right i (List.mem_range.mpr rt)
    simp only [vector,dite_eq_left lt,Bool.and_eq_true,decide_eq_true_eq] at x
    simp only [vector,dite_eq_left rt,Bool.and_eq_true,decide_eq_true_eq] at y
    rw [rc,p,q] at x
    exact ⟨Option.some.inj (x.1.2.1.symm.trans y.1.2.1),
      Option.some.inj (x.1.2.2.symm.trans y.1.2.2),x.1.1.trans y.1.1.symm,x.2,y.2⟩
  have handoff (i : Nat) (le : i ≤ t.visits.size) :
      (t.segment K).before i = (u.segment K).before i := by
    by_cases lt : i < t.visits.size
    · exact (step i lt).1
    rw [show i = t.visits.size by omega]
    rw [← size] at source'
    have x := (delivered a K).trans source
    have y := (delivered b K).trans source'
    exact Option.some.inj (x.symm.trans y)
  refine ⟨inp.symm.trans (received.trans inp'),out.symm.trans (returned.trans out'),
    received,returned,?_,fun i lt => ⟨(step i lt).2.1,(step i lt).2.2.1⟩⟩
  intro i le
  refine ⟨handoff i le,?_⟩
  cases i with
  | zero =>
    rw [received,handoff 0 le] at first
    exact gapCount first first'
  | succ j =>
    obtain ⟨_,after,_,x,y⟩ := step j le
    rw [after,handoff _ le] at x
    exact gapCount x y

/-- For fixed registers and memory the dispatch and chain checks fix
the whole finite schedule. This proof uses neither whole-instance AIR
contracts nor information about the class that produced the calls. -/
theorem schedule_unique (cpu : Trace m n tr)
    (setupA : setup m tr n c t.range = true)
    (windowsA : OsWindows.check tr 16377 n 0 t.windows = true)
    (callsA : validCalls m tr c t = true) (linkA : OsDispatchChain.check m tr n c t = true)
    (setupB : setup m tr n c' u.range = true)
    (windowsB : OsWindows.check tr 16377 n 0 u.windows = true)
    (callsB : validCalls m tr c' u = true) (linkB : OsDispatchChain.check m tr n c' u = true) :
    Agreement t u := by
  have same := unique_visits cpu setupA windowsA callsA setupB windowsB callsB
  have a := executed cpu setupA
  have b := executed cpu setupB
  simp only [OsDispatchChain.check,Bool.and_eq_true] at linkA linkB
  have range := ranges a b same linkA.1 linkB.1
  obtain ⟨l,x⟩ := linkA
  obtain ⟨r,y⟩ := linkB
  simp only [OsDispatchChain.rangeCheck,Bool.and_eq_true] at l r
  have oa := l.1.1.1
  have ob := r.1.1.1
  refine ⟨unique_count same,same,fun _ lt rt => (unique_at same oa ob lt rt).2.2.2.1,range,?_⟩
  intro K
  have mem : K ∈ kinds := by cases K <;> decide
  exact segment a b same oa ob (List.all_eq_true.mp x K mem) (List.all_eq_true.mp y K mem)

end HairyCairoChecker.V1.OsDispatch
