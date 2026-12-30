import HairyCairoChecker.Starknet.OsDispatchCalls

/-! # Range and builtin chains from the executed December calls

The residual check reads the two vectors, the main-frame and segment
endpoints, and the pointer at each handoff. It does not test any selected
port equality, validation equation, O6 assertion or individual reservation
bound. Those follow from the CPU and dispatch proofs and from the order of
the ten-cell reservations. Missing outputs still require a completion for
any builtin rule that needs them.
-/

namespace HairyCairoChecker.V1.OsDispatchChain

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Refine
open HairyCairoSpec.Casm (Memory Registers)
open HairyCairoChecker.V1.OsObserved

variable {m : Memory} {tr : Nat → Registers} {n i j : Nat}
  {t : Schedule} {c : OsDispatch.Cuts} {v : Frame} {w : Felt}

/-- At the end of the schedule use the relocated split as the next cursor. -/
def cursor (t : Schedule) (i : Nat) : Nat :=
  if h : i < t.visits.size then t.visits[i].rc else t.range.split.val

/-- Leave the length word free. Every later start must follow the preceding
ten comparisons, including when either call selects no builtin. -/
def order (t : Schedule) : Bool :=
  decide (t.range.received.val < cursor t 0 ∧ t.range.split.val ≤ t.range.returned.val ∧
    t.range.returned.val < 2^64) &&
  (List.range t.visits.size).all fun i => decide (cursor t i + 10 ≤ cursor t (i+1))

/-- Count cells of different calls cannot coincide, even with OS work in
between. This also covers an empty schedule and its final gap. -/
theorem spacing (h : order t = true) (le : i ≤ j) (hi : j ≤ t.visits.size) :
    cursor t i + 10 * (j-i) ≤ cursor t j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      exact Nat.le_refl _
    have prev := ih (by omega) (by omega)
    simp only [order,Bool.and_eq_true] at h
    have step := of_decide_eq_true (List.all_eq_true.mp h.2 j
      (List.mem_range.mpr hi))
    omega

private theorem lastCursor (t : Schedule) :
    cursor t t.visits.size = t.range.split.val := by simp [cursor]

/-- A bound on the returned address bounds the schedule and the distance to
the split. The movement is natural-number movement before field reduction. -/
theorem bounds (h : order t = true) :
    t.visits.size ≤ 2^64 ∧ t.range.received.val < t.range.split.val ∧
    t.range.split.val ≤ t.range.returned.val ∧ t.range.returned.val < 2^64 := by
  have firstCheck := h
  simp only [order,Bool.and_eq_true] at firstCheck
  obtain ⟨first,split,last⟩ := of_decide_eq_true firstCheck.1
  have fit := spacing h (Nat.zero_le _) (Nat.le_refl _)
  rw [lastCursor] at fit
  exact ⟨by omega,by omega,split,last⟩

/-- Turn an ordered natural-number handoff into the exact field equation. -/
theorem advance {a b : Felt} {d : Nat} (eq : a.val + d = b.val) :
    b = a + Felt.ofNat' d := by
  have lt := b.isLt
  apply Fin.ext
  rw [Felt.val_add,Felt.val_ofNat',Nat.mod_eq_of_lt (show d < PRIME by omega),eq,
    Nat.mod_eq_of_lt lt]

/-- All ten cells lie strictly after the length word and before the split. -/
theorem reservation (h : order t = true) (lt : i < t.visits.size) :
    OsValidate.Reserved t.range (Felt.ofNat' t.visits[i].rc) ∧
    (Felt.ofNat' t.visits[i].rc).val = t.visits[i].rc ∧
    t.range.received.val < t.visits[i].rc := by
  have firstCheck := h
  simp only [order,Bool.and_eq_true] at firstCheck
  obtain ⟨first,split,last⟩ := of_decide_eq_true firstCheck.1
  have lo := spacing h (Nat.zero_le i) (Nat.le_of_lt lt)
  have hi := spacing h (Nat.le_of_lt lt) (Nat.le_refl _)
  rw [lastCursor] at hi
  have id : cursor t i = t.visits[i].rc := by simp only [cursor,dite_eq_left lt]
  rw [id] at lo hi
  have big := two_pow_251_lt_PRIME
  have small : t.visits[i].rc < PRIME := by omega
  have addr : (Felt.ofNat' t.visits[i].rc).val = t.visits[i].rc := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt small]
  refine ⟨?_,addr,by omega⟩
  rw [OsValidate.Reserved,addr]
  constructor <;> omega

private theorem widths (h : OsComposition.Initialized m 1 w) : OsValidate.Widths m w := by
  obtain ⟨a,f,k,u,code,room,run,out,rfl⟩ := h
  exact OsValidate.width_table code room (fun j hj => ⟨by omega,by omega⟩) run out

private theorem rows (im : OsDispatch.Image m) (h : OsDispatch.Bound m w v) :
    OsValidate.Rows m (Felt.ofNat' v.rc) (Felt.ofNat' v.p) (Felt.ofNat' v.q) w 10 := by
  obtain ⟨a,f,k,u,params,old,ret,ap,fp,start,table,before,candidate,sizes,save,resume,run,out⟩ :=
    h.update
  exact (OsValidate.update im.invoke.validate im.invoke.suffix (fun j hj => ⟨by omega,by omega⟩)
    (fun j lo hi => ⟨by omega,by omega⟩) (by decide) ap fp start table before candidate sizes
    save resume run out).1

private theorem call (lt : i < t.visits.size) : t.call i = t.visits[i].call := by
  simp only [Schedule.call,Array.getElem?_eq_getElem lt]

/-- Read only the handoff cells and bind the count address. -/
def handoff (m : Memory) (t : Schedule) (i : Nat) : Bool :=
  if h : i < t.visits.size then
    let v := t.visits[i]
    decide (t.range.cell i = v.rc + 1 ∧
      m (Felt.ofNat' v.p + 1).val = some (t.range.before i) ∧
      m (Felt.ofNat' v.q + 1).val = some (t.range.after i) ∧
      t.range.before (i+1) = t.range.after i)
  else false

/-- Check only the supplied values of the assigned range. -/
def values (m : Memory) (r : OsRange) : Bool :=
  (List.range (r.stop.val-r.base.val)).all fun k =>
    (m (r.base.val+k)).all fun v => v.val < 2^128

private theorem values_sound {r : OsRange} (ok : values m r = true)
    (a : Nat) (lo : r.base.val ≤ a) (hi : a < r.stop.val)
    (v : Felt) (observed : m a = some v) : v.val < 2^128 := by
  have h := List.all_eq_true.mp ok (a-r.base.val) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' lo,observed] at h
  simpa using h

/-- Remaining observations for the range chain. The proof works for either
a sparse image or a memory extended with builtin outputs. -/
def rangeCheck (m : Memory) (tr : Nat → Registers) (t : Schedule) : Bool :=
  order t &&
  decide (t.range.received = t.range.base ∧ t.range.returned = t.range.stop ∧
    t.range.before 0 = t.range.split ∧ m ((tr 0).fp+8) = some (t.range.before t.visits.size)) &&
  (List.range t.visits.size).all (handoff m t) &&
  values m t.range

/-- Derive every range-chain rule for exactly the partition checked by the CPU. -/
theorem rangeChain (cpu : Casm.Trace m n tr)
    (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (init : OsDispatch.setup m tr n c t.range = true)
    (dispatch : OsDispatch.validCalls m tr c t = true) (link : rangeCheck m tr t = true) :
    OsChain m t.visits.size t.call t.range := by
  have context := OsDispatch.executed cpu init
  have calls (i : Nat) (lt : i < t.visits.size) := OsDispatch.checked_bound cpu context
    (OsWindows.valid partition (Schedule.contains lt)) (OsDispatch.valid_at dispatch lt)
  simp only [rangeCheck,Bool.and_eq_true,decide_eq_true_eq] at link
  obtain ⟨⟨⟨ordered,input,output,first,last⟩,links⟩,whole⟩ := link
  obtain ⟨count,growth,split,small⟩ := bounds ordered
  have linkAt (i : Nat) (lt : i < t.visits.size) := by
    have h := List.all_eq_true.mp links i (List.mem_range.mpr lt)
    simp only [handoff,dite_eq_left lt,decide_eq_true_eq] at h
    exact h
  have result (i : Nat) (lt : i < t.visits.size) := by
    obtain ⟨cell,before,after,_⟩ := linkAt i lt
    obtain ⟨reserved,addr,_⟩ := reservation ordered lt
    have eq := OsValidate.range_at (rows context.program (calls i lt))
      (widths context.widths) reserved before after
    rw [addr,← cell] at eq
    exact eq
  refine ⟨output ▸ small,values_sound whole,input,output,by omega,?_,
    fun i lt => (result i lt).1,first,fun i lt => (linkAt i lt).2.2.2,
    Option.some.inj (context.last.symm.trans last),?_,fun i lt => (result i lt).2,
    context.moved,context.first,count⟩
  · intro i lt
    rw [call lt]
    intro p port
    obtain ⟨a,b⟩ := (calls i lt).range p port
    obtain ⟨_,before,after,_⟩ := linkAt i lt
    exact ⟨a.trans before,b.trans after⟩
  · exact ⟨t.range.split.val-t.range.received.val,by omega,advance (by omega)⟩

/-- One address source for each tracked final pointer. -/
theorem delivered (context : OsDispatch.Executed m tr n c t.range) (K : Trust.Kind) :
    m ((tr n).ap - (11 - OsTaskRange.index K)) =
      m (OsComposition.source (tr c.close).ap (tr 0).fp K) := by
  cases K with
  | pedersen => exact context.outputs.pedersen
  | bitwise => exact context.outputs.bitwise
  | ecOp => exact context.outputs.ecOp
  | poseidon => exact context.outputs.poseidon
  | rc96 => exact context.outputs.rc96
  | addMod => exact context.outputs.addMod
  | mulMod => exact context.outputs.mulMod

/-- Endpoints of an OS gap, compared as addresses rather than residues. -/
def gap (K : Trust.Kind) (a b : Felt) (d : Nat) : Bool :=
  decide (a.val + d * K.width = b.val ∧ b.val < 2^64)

/-- Whole, forward OS steps imply both the field handoff and the size bound. -/
theorem gap_sound {K : Trust.Kind} {a b : Felt} {d : Nat} (h : gap K a b d = true) :
    b = a + Felt.ofNat' (d * K.width) ∧ d < 2^64 := by
  obtain ⟨eq,small⟩ := of_decide_eq_true h
  refine ⟨advance eq,?_⟩
  have step : 1 ≤ K.width := by cases K <;> decide
  have le := Nat.mul_le_mul_left d step
  rw [Nat.mul_one] at le
  omega

/-- Handoff to the following call, including the last use by the OS. -/
def vector (m : Memory) (t : Schedule) (K : Trust.Kind) (i : Nat) : Bool :=
  if h : i < t.visits.size then
    let v := t.visits[i]
    let s := t.segment K
    let j := OsValidate.index K
    decide (s.cell i = v.rc + j ∧
      m (Felt.ofNat' v.p + Felt.ofNat' j).val = some (s.before i) ∧
      m (Felt.ofNat' v.q + Felt.ofNat' j).val = some (s.after i)) &&
      gap K (s.after i) (s.before (i+1)) (s.own (i+1))
  else false

/-- Read both main slots and the actual source copied by the closing code.
Do not assume that the last carried pointer is the one that main returns. -/
def segmentCheck (m : Memory) (tr : Nat → Registers) (n : Nat)
    (c : OsDispatch.Cuts) (t : Schedule) (K : Trust.Kind) : Bool :=
  let s := t.segment K
  decide (s.base.val < 2^64 ∧ s.received = s.base ∧ s.returned = s.stop ∧
    m (OsComposition.argument (tr 0).fp K) = some s.received ∧
    m ((tr n).ap - (11 - OsTaskRange.index K)) = some s.returned ∧
    m (OsComposition.source (tr c.close).ap (tr 0).fp K) = some (s.before t.visits.size)) &&
  gap K s.received (s.before 0) (s.own 0) &&
  (List.range t.visits.size).all (vector m t K)

/-- The seven non-range chains derive their cells and advances from the
same table, updates and reservations. Whole instances remain independent. -/
theorem segmentChain (cpu : Casm.Trace m n tr)
    (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (init : OsDispatch.setup m tr n c t.range = true)
    (dispatch : OsDispatch.validCalls m tr c t = true) (ordered : order t = true)
    {K : Trust.Kind} {F : AirFns} (link : segmentCheck m tr n c t K = true)
    (whole : ∀ j, (t.segment K).base.val + j * K.width ≤ (t.segment K).stop.val →
        AirContract F K m (t.segment K).base j) :
    OsSegmentChain F K m t.visits.size t.call t.range (t.segment K) := by
  have context := OsDispatch.executed cpu init
  have calls (i : Nat) (lt : i < t.visits.size) := OsDispatch.checked_bound cpu context
    (OsWindows.valid partition (Schedule.contains lt)) (OsDispatch.valid_at dispatch lt)
  simp only [segmentCheck,Bool.and_eq_true,decide_eq_true_eq] at link
  obtain ⟨⟨⟨base,input,output,_,slot,source⟩,first⟩,links⟩ := link
  have linkAt (i : Nat) (lt : i < t.visits.size) := by
    have h := List.all_eq_true.mp links i (List.mem_range.mpr lt)
    simp only [vector,dite_eq_left lt,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h
  have result (i : Nat) (lt : i < t.visits.size) := by
    obtain ⟨⟨cell,before,after⟩,_⟩ := linkAt i lt
    obtain ⟨reserved,addr,_⟩ := reservation ordered lt
    have eq := OsValidate.other_at K (rows context.program (calls i lt))
      (widths context.widths) reserved before after
    rw [addr,← cell] at eq
    exact eq
  have last := Option.some.inj (slot.symm.trans ((delivered context K).trans source))
  refine ⟨base,whole,input,output,?_,fun i lt => (result i lt).1,(gap_sound first).1,
    fun i lt => (gap_sound (linkAt i lt).2).1,last,?_,fun i lt => (result i lt).2⟩
  · intro i lt
    rw [call lt]
    intro p port
    obtain ⟨a,b⟩ := (calls i lt).others K p port
    obtain ⟨⟨_,before,after⟩,_⟩ := linkAt i lt
    exact ⟨a.trans before,b.trans after⟩
  · intro i le
    cases i with
    | zero => exact (gap_sound first).2
    | succ j => exact (gap_sound (linkAt j le).2).2

/-- The common executable check omits all previously derived rules. -/
def check (m : Memory) (tr : Nat → Registers) (n : Nat) (c : OsDispatch.Cuts) (t : Schedule) :
    Bool :=
  rangeCheck m tr t && kinds.all (segmentCheck m tr n c t)

/-- Instantiate both chains in one memory. Neither the older field-by-field
check nor any per-call identity or count equation is a premise. -/
theorem chains (cpu : Casm.Trace m n tr)
    (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (init : OsDispatch.setup m tr n c t.range = true)
    (dispatch : OsDispatch.validCalls m tr c t = true) (h : check m tr n c t = true) :
    OsChain m t.visits.size t.call t.range ∧
      ∀ (K : Trust.Kind) (F : AirFns),
        (∀ j, (t.segment K).base.val + j * K.width ≤ (t.segment K).stop.val →
        AirContract F K m (t.segment K).base j) →
          OsSegmentChain F K m t.visits.size t.call t.range (t.segment K) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨rc,segments⟩ := h
  refine ⟨rangeChain cpu partition init dispatch rc,?_⟩
  simp only [rangeCheck,Bool.and_eq_true] at rc
  have ordered := rc.1.1.1
  intro K F whole
  exact segmentChain cpu partition init dispatch ordered
    (List.all_eq_true.mp segments K (by cases K <;> decide)) whole

end HairyCairoChecker.V1.OsDispatchChain
