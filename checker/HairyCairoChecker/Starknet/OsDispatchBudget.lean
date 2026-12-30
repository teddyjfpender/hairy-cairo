import HairyCairoChecker.Starknet.OsDispatchCalls

/-! # Ordered time budget of the replayed OS calls

For each excursion, derive the update header, the ten validation rows
and the returning frame from adjacent subtraces. Charge the selector, the
contract transitions, the exact return and update costs, and one step at
the continuation. Prove that a later call cannot start its input selector
during this interval. The ordered sum must fit before the end of main.
This measures the supplied CPU trace. Gas accounting and extraction from
a deployed proof are separate obligations.
-/

namespace HairyCairoChecker.V1.OsDispatch

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

/-- Positions, registers and validated vector of one observed call. The
two endpoints of the internal interval are included in the exclusion. -/
structure Timed (m : Memory) (tr : Nat → Registers) (n returned header s sp pc fp : Nat)
    (rc p q w : Felt) : Prop where
  /-- Update starts after the return. -/
  later : returned < header
  /-- The caller resumes before trace termination. -/
  fits : header + (347+s) < n
  /-- First instruction of the shared update. -/
  entry : tr header = ⟨1502,sp+8,sp+8⟩
  /-- Actual continuation frame. -/
  resumed : tr (header + (347+s)) = ⟨pc,sp+288,fp⟩
  /-- Rows refer to these exact pointers, cursor and widths. -/
  rows : OsValidate.Rows m rc p q w 10
  /-- The two outputs are present on the stack. -/
  outputs : m (sp+286) = some (rc+10) ∧ m (sp+287) = some q
  /-- No overlapping contract window or end-of-main cut. -/
  internal : ∀ j, returned ≤ j → j ≤ header + (347+s) →
    region (tr j).pc ∧ (tr j).pc ≠ 16149
  /-- The shared update does not enter either input selector. -/
  distinct : ∀ j, header ≤ j → j ≤ header + (347+s) →
    (tr j).pc ≠ 6906 ∧ (tr j).pc ≠ 8890

variable {m : Memory} {tr : Nat → Registers} {n i j s sp pc fp z : Nat}
  {rc params p d e w q cls : Felt}

private def before (dest x : Nat) : Prop :=
  region x ∧ x ≠ 16149 ∧ (dest ≠ 1502 → x ≠ 6906 ∧ x ≠ 8890) ∧ x ≠ dest

private theorem firstCut (cpu : Trace m n tr) (outside : ¬region (tr n).pc)
    (dest : Nat) (le : i ≤ n) :
    ∃ k, i+k ≤ n ∧
      (∀ j, i ≤ j → j < i+k → before dest (tr j).pc) ∧
      RunIn m (before dest) k (tr i) (tr (i+k)) ∧ ¬before dest (tr (i+k)).pc := by
  generalize eq : n-i = room
  induction room generalizing i with
  | zero =>
    have same : i = n := by omega
    subst i
    exact ⟨0,le,fun _ _ _ => by omega,.done _,fun h => outside h.1⟩
  | succ room ih =>
    by_cases here : before dest (tr i).pc
    · obtain ⟨k,fit,earlier,run,ext⟩ := ih (i := i+1) (by omega) (by omega)
      refine ⟨k+1,by omega,?_,?_⟩
      · intro j lo hi
        by_cases eq : j = i
        · subst j; exact here
        exact earlier _ (by omega) (by omega)
      · rw [show i+(k+1) = i+1+k by omega]
        exact ⟨.step here (cpu i (by omega)) run,ext⟩
    · exact ⟨0,le,fun _ _ _ => by omega,.done _,here⟩

private theorem timeUpdate (cpu : Trace m n tr) (outside : ¬region (tr n).pc)
    (im : OsInvocation.Image m 1) (later : i < j) (fit : j ≤ n)
    (prior : ∀ t, i ≤ t → t < j → before 1502 (tr t).pc)
    (arrive : tr j = ⟨1502,sp+8,sp+8⟩)
    (high : 1530 < pc) (target : region pc ∧ pc ≠ 16149 ∧ pc ≠ 6906 ∧ pc ≠ 8890) (frame : fp < PRIME)
    (room : sp+282 < PRIME) (size : s < PRIME)
    (sub : OsValidateFrame.Subset m sp rc params p s d z)
    (labels : m params.val = some e) (widths : m (params.val+1) = some w)
    (save : m (sp+6) = some (Felt.ofNat' fp)) (back : m (sp+7) = some (Felt.ofNat' pc))
    (result : m (sp+287) = some q) :
    Timed m tr n i j s sp pc fp rc p q w := by
  obtain ⟨k,finish,earlier,run,ext⟩ := firstCut cpu outside pc fit
  rw [arrive] at run
  have body : Loaded m (1+1501) (OsSelect.prefixWords ++ OsValidate.updateWords) :=
    Loaded.append.mpr ⟨im.prefixCode, im.suffix⟩
  obtain ⟨y,l,_,rows,next,vec,cost,last⟩ := OsSelect.update (b := 1) im.select im.validate body
    (fun a lo hi => ⟨⟨by omega,by omega⟩,by omega,fun _ => ⟨by omega,by omega⟩,by omega⟩)
    (by decide) room size sub labels widths save back run ext
  cases result.symm.trans vec
  have big := two_pow_251_lt_PRIME
  have upper := target.1.2
  rw [Felt.val_ofNat',Felt.val_ofNat',Nat.mod_eq_of_lt (show pc < PRIME by omega),
    Nat.mod_eq_of_lt frame] at last
  obtain ⟨rfl,resume⟩ := last.stop (fun h => h.2.2.2 rfl)
  rw [Nat.add_zero] at cost
  subst k
  have lt : j+(347+s) < n := by
    have ne : j+(347+s) ≠ n := by
      intro eq
      rw [← eq,resume] at outside
      exact outside target.1
    omega
  refine ⟨later,lt,arrive,resume,rows,⟨next,result⟩,?_,?_⟩
  · intro t lo hi
    by_cases eq : t = j+(347+s)
    · rw [eq,resume]
      exact ⟨target.1,target.2.1⟩
    by_cases left : t < j
    · have h := prior t lo left
      exact ⟨h.1,h.2.1⟩
    have h := earlier t (by omega) (by omega)
    exact ⟨h.1,h.2.1⟩
  · intro t lo hi
    by_cases eq : t = j+(347+s)
    · rw [eq,resume]
      exact target.2.2
    exact (earlier t lo (by omega)).2.2.1 (by omega)

/-- The modern return takes sixteen transitions to reach the update.
The range cursor has moved by two when the first validation starts. -/
theorem timeModern (cpu : Trace m n tr) (outside : ¬region (tr n).pc)
    (im : Image m) (le : i ≤ n)
    (returned : tr i = ⟨6920,z+s+5,fp⟩)
    (room : z+s+298 < PRIME) (frame : fp < PRIME)
    (cursorSlot : m (fp+8) = some rc) (previous : m (fp+9) = some p)
    (table : m (fp+10) = some params) (num : m (fp+14) = some (Felt.ofNat' s))
    (chosen : m (fp+15) = some d) (labels : m params.val = some e)
    (widths : m (params.val+1) = some w) (result : m (z+s+297) = some q) :
    Timed m tr n i (i+16) s (z+s+10) 6936 fp (rc+2) p q w := by
  obtain ⟨k,fit,prior,run,out⟩ := firstCut cpu outside 1502 le
  rw [returned] at run
  obtain ⟨sub,_,save,back,l,cost,tail⟩ :=
    OsValidateFrame.returned (b := 1) im.invoke.frame im.invoke.helper
      (fun j hj => ⟨⟨by omega,by omega⟩,by omega,fun h => absurd rfl h,by omega⟩)
      (by decide) (by omega)
      frame cursorSlot previous table num chosen run out
  obtain ⟨rfl,arrive⟩ := tail.stop (fun h => h.2.2.2 rfl)
  subst k
  exact timeUpdate cpu outside im.invoke (by omega) fit prior arrive (by decide)
    ⟨by decide,by decide,by decide,by decide⟩ frame (by omega) (by omega) sub labels widths save back result

/-- The legacy return takes seventeen transitions to reach the update.
Its context is separate from the argument stack and its cursor is passed
unchanged. -/
theorem timeLegacy (cpu : Trace m n tr) (outside : ¬region (tr n).pc)
    (im : Image m) (le : i ≤ n)
    (returned : tr i = ⟨8908,z+s+2,fp+9⟩)
    (room : z+s+297 < PRIME) (frame : fp+9 < PRIME)
    (cursorSlot : m (fp+10) = some rc) (previous : m fp = some p)
    (classPtr : m (fp+9) = some cls) (table : m (fp+14) = some params)
    (num : m (cls.val+7) = some (Felt.ofNat' s)) (chosen : m (cls.val+8) = some d)
    (labels : m params.val = some e) (widths : m (params.val+1) = some w)
    (result : m (z+s+296) = some q) :
    Timed m tr n i (i+17) s (z+s+9) 8924 (fp+9) rc p q w := by
  obtain ⟨k,fit,prior,run,out⟩ := firstCut cpu outside 1502 le
  rw [returned] at run
  obtain ⟨sub,_,save,back,l,cost,tail⟩ :=
    OsValidateFrame.legacy_returned (b := 1) im.legacy im.invoke.helper
      (fun j hj => ⟨⟨by omega,by omega⟩,by omega,fun h => absurd rfl h,by omega⟩)
      (by decide) (by omega)
      frame previous classPtr cursorSlot table num chosen run out
  obtain ⟨rfl,arrive⟩ := tail.stop (fun h => h.2.2.2 rfl)
  subst k
  exact timeUpdate cpu outside im.invoke (by omega) fit prior arrive (by decide)
    ⟨by decide,by decide,by decide,by decide⟩ frame (by omega) (by omega) sub labels widths save back result

end HairyCairoChecker.V1.OsDispatch

namespace HairyCairoChecker.V1.OsDispatch

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust HairyCairoChecker.V1.OsObserved

/-- Transitions from the contract return to the update routine. -/
def delay (v : Frame) : Nat := if v.call.stop.pc = 6920 then 16 else 17

/-- Number of selected input and output slots in the observed frame. -/
def selected (m : Memory) (v : Frame) : Nat :=
  if v.call.stop.pc = 6920 then (atCell m (v.call.stop.fp+14)).val
  else (atCell m ((atCell m (v.call.stop.fp-9+9)).val+7)).val

/-- The modern selector takes one more step than the legacy selector. -/
def preparation (m : Memory) (v : Frame) : Nat :=
  (if v.call.stop.pc = 6920 then 167 else 166) + selected m v

/-- Index of the first selector instruction in the replay. -/
def startAt (m : Memory) (v : Frame) : Nat := v.first - preparation m v

/-- The two dispatch paths have equal total cost. Each selected word
costs a step on entry and another during the update. -/
def charge (m : Memory) (v : Frame) : Nat :=
  v.count + 531 + 2 * selected m v

/-- The timed update shares all three addresses with the frame and
the widths with the initialization. The call returned before closing. -/
def Located (m : Memory) (tr : Nat → Registers) (n : Nat) (c : Cuts) (v : Frame) : Prop :=
  selected m v ≤ 10 ∧ c.init < startAt m v ∧
  ((tr (startAt m v)).pc = 6906 ∨ (tr (startAt m v)).pc = 8890) ∧
  v.window.last < c.close ∧ ∃ sp pc fp,
    Timed m tr n v.window.last (v.window.last + delay v) (selected m v) sp pc fp
      (Felt.ofNat' v.rc) (Felt.ofNat' v.p) (Felt.ofNat' v.q) (Felt.ofNat' ((tr c.init).fp+11))

variable {m : Memory} {tr : Nat → Registers} {n : Nat} {c : Cuts} {r : OsRange}
  {v : Frame} {t : Schedule}

/-- From the checked return frame recover the validation and the exact
return to the caller. Neither index is supplied by the parser. -/
theorem located (cpu : Trace m n tr) (context : Executed m tr n c r)
    (window : OsWindows.Valid tr 16377 n 0 v.window) (h : checked m tr c v = true) :
    Located m tr n c v := by
  have returned : tr v.window.last = v.call.stop := window.back
  have fit := Nat.le_of_lt window.fits
  by_cases branch : v.call.stop.pc = 6920
  · simp only [checked,ite_eq_left branch,modern,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨len,lo,order,start,resume,_,room,frame,_,_,cursor,addr,previous,table,num,chosen,
      labels,widths,recorded⟩,_⟩,_⟩ := h
    have cut := timeModern cpu context.outside context.program fit (returned.trans resume) room
      frame cursor previous table num chosen labels widths recorded
    rw [addr] at cut
    simp only [Located,startAt,preparation,delay,selected,ite_eq_left branch]
    exact ⟨len,lo,.inl (congrArg Registers.pc start),order,_,_,_,cut⟩
  · simp only [checked,ite_eq_right branch,legacy,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨_,len,lo,order,start,resume,_,room,frame,_,_,_,cursor,previous,cls,_,
      table,num,chosen,labels,widths,recorded⟩,_⟩,_⟩ := h
    have cut := timeLegacy cpu context.outside context.program fit (returned.trans resume) room
      frame cursor previous cls table num chosen labels widths recorded
    simp only [Located,startAt,preparation,delay,selected,ite_eq_right branch]
    exact ⟨len,lo,.inr (congrArg Registers.pc start),order,_,_,_,cut⟩

private theorem costs (m : Memory) (v : Frame) :
    16 ≤ delay v ∧ preparation m v + delay v = 183 + selected m v := by
  unfold delay preparation
  split <;> constructor <;> omega

private theorem endAt (h : Located m tr n c v) :
    startAt m v + charge m v = v.window.last + delay v + (347 + selected m v) + 1 := by
  have lo := h.2.1
  have lengths := costs m v
  change _ = v.first + v.count + delay v + (347 + selected m v) + 1
  unfold startAt at lo ⊢
  unfold charge
  omega

/-- A later selector cannot be hidden inside the preceding return. Its
entry is at most 177 steps before the later contract. The preceding
update takes at least 347, and never visits either selector entry PC. -/
private theorem separate {w : Frame} (here : Located m tr n c v) (next : Located m tr n c w)
    (ordered : v.window.last < w.first) (outside : ¬region (tr w.first).pc) :
    startAt m v + charge m v ≤ startAt m w := by
  rw [endAt here]
  obtain ⟨_,_,_,_,_,_,_,timing⟩ := here
  have finish : v.window.last + delay v + (347 + selected m v) < w.first := by
    apply Nat.lt_of_not_ge
    intro fail
    exact outside (timing.internal _ (Nat.le_of_lt ordered) fail).1
  have lo : v.window.last + delay v ≤ startAt m w := by
    have size := next.1
    have lengths := costs m w
    unfold startAt
    omega
  apply Nat.le_of_not_lt
  intro fail
  have heads := timing.distinct _ lo (by omega)
  exact next.2.2.1.elim heads.1 heads.2

private theorem totalCharge {vs : List Frame} {start : Nat}
    (ordered : vs.Pairwise fun v w => v.window.last < w.first)
    (located : ∀ v ∈ vs, Located m tr n c v)
    (outside : ∀ v ∈ vs, ¬region (tr v.first).pc)
    (closing : (tr c.close).pc = 16149)
    (fit : start ≤ c.close) (earlier : ∀ v ∈ vs, start ≤ startAt m v) :
    start + (vs.map (charge m)).sum ≤ c.close := by
  induction vs generalizing start with
  | nil => exact fit
  | cons v vs ih =>
    obtain ⟨order,rest⟩ := List.pairwise_cons.mp ordered
    have here := located v List.mem_cons_self
    have room : startAt m v + charge m v ≤ c.close := by
      rw [endAt here]
      obtain ⟨_,_,_,less,_,_,_,timing⟩ := here
      apply Nat.le_of_not_lt
      intro fail
      exact (timing.internal _ (Nat.le_of_lt less) (by omega)).2 closing
    have next (w : Frame) (hw : w ∈ vs) : startAt m v + charge m v ≤ startAt m w :=
      separate here (located w (List.mem_cons_of_mem _ hw)) (order w hw)
        (outside w (List.mem_cons_of_mem _ hw))
    have tail := ih rest (fun w hw => located w (List.mem_cons_of_mem _ hw))
      (fun w hw => outside w (List.mem_cons_of_mem _ hw)) room next
    have beginAt := earlier v List.mem_cons_self
    rw [List.map_cons,List.sum_cons]
    omega

/-- All selector, contract, validation and continuation intervals fit
between initialization and exit. Reverted calls are charged as well. -/
theorem budget (cpu : Trace m n tr) (setupOK : setup m tr n c r = true)
    (windows : OsWindows.check tr 16377 n 0 t.windows = true)
    (calls : validCalls m tr c t = true) :
    c.init + 1 + (t.visits.toList.map (charge m)).sum ≤ c.close := by
  have context := executed cpu setupOK
  have order := OsWindows.ordered windows
  rw [Schedule.windows,List.pairwise_map] at order
  have frames (v : Frame) (h : v ∈ t.visits.toList) :
      OsWindows.Valid tr 16377 n 0 v.window :=
    OsWindows.valid windows (List.mem_map.mpr ⟨v,h,rfl⟩)
  have marked (v : Frame) (h : v ∈ t.visits.toList) : Located m tr n c v :=
    located cpu context (frames v h) (List.all_eq_true.mp calls v h)
  have away (v : Frame) (h : v ∈ t.visits.toList) : ¬region (tr v.first).pc := by
    have frame := frames v h
    have pos : 0 < v.count := frame.positive
    have ht := frame.outside v.first ⟨Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
    exact fun head => Nat.not_lt_of_ge ht head.2
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq] at setupOK
  obtain ⟨⟨_,_,_,_,_,_,_,_,close,_⟩,_⟩ := setupOK
  exact totalCharge order marked away close context.order.1
    fun v h => (marked v h).2.1

private theorem minimum {vs : List Frame} (positive : ∀ v ∈ vs, 0 < v.count) :
    532 * vs.length + 2 * (vs.map (selected m)).sum ≤ (vs.map (charge m)).sum := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    have pos := positive v List.mem_cons_self
    have tail := ih fun w hw => positive w (List.mem_cons_of_mem _ hw)
    rw [List.length_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,charge]
    omega

/-- Every excursion executes at least one contract instruction and takes
at least 531 further steps. Each selected slot adds two steps. -/
theorem call_limit (cpu : Trace m n tr) (setupOK : setup m tr n c r = true)
    (windows : OsWindows.check tr 16377 n 0 t.windows = true)
    (calls : validCalls m tr c t = true) :
    c.init + 532 * t.visits.size + 2 * (t.visits.toList.map (selected m)).sum < c.close := by
  have bound := budget cpu setupOK windows calls
  have pos (v : Frame) (h : v ∈ t.visits.toList) : 0 < v.count :=
    (OsWindows.valid windows (w := v.window) (List.mem_map.mpr ⟨v,h,rfl⟩)).positive
  have lower := minimum (m := m) pos
  rw [Array.length_toList] at lower
  omega

end HairyCairoChecker.V1.OsDispatch
