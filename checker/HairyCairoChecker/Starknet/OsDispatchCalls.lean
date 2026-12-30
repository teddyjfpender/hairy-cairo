import HairyCairoChecker.Starknet.OsDispatch
import HairyCairoSpec.Trust.OsLegacyDispatch
import HairyCairoChecker.Starknet.OsObserved

/-! # A trace check for the two December call paths

Bind the selected names and frame slots to the table initialized in this
trace. On both branches the update must consume the returned subset, use
the initialized widths and validate the recorded vectors. No success flag
is inspected. Only port locations and labels are tested here. The compiled
instruction proofs establish the pointer equalities.
-/

namespace HairyCairoChecker.V1.OsDispatch

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust HairyCairoSpec.Refine
open HairyCairoChecker.V1.OsObserved

/-- Frame-relative offsets for each selected slot. -/
structure Offsets where
  /-- Relative to the initial FP. -/
  given : Nat → Int
  /-- Relative to the returning AP. -/
  back : Nat → Int

/-- Modern arguments and results both live on the stack. -/
def modernOffsets (s : Nat) : Offsets :=
  ⟨fun j => (j : Int)-s-6,fun j => (j : Int)-s-5⟩

/-- Legacy inputs follow a context cell. Results precede two data cells. -/
def legacyOffsets (s fp : Nat) (ctx : Felt) : Offsets :=
  ⟨fun j => (ctx.val : Int)+1+j-fp,fun j => (j : Int)-s-2⟩

/-- An omitted port is allowed exactly when the label is absent. -/
def slot (m : Memory) (d : Felt) (s : Nat) (o : Offsets) (port : Option Ports) (i : Nat) : Bool :=
  let named (j : Nat) := decide (m (d + Felt.ofNat' j).val = some (OsNames.nameAt i))
  match port with
  | none => !((List.range s).any named)
  | some t => (List.range s).any fun j =>
      named j && decide (t.given = ⟨.fp,o.given j⟩ ∧ t.back = ⟨.ap,o.back j⟩)

/-- Cover the range pointer and all tracked header kinds, including modular ones. -/
def slots (m : Memory) (d : Felt) (s : Nat) (o : Offsets) (call : OsCall) : Bool :=
  slot m d s o call.range 1 &&
  kinds.all fun K => slot m d s o (call.segment K) (OsValidate.index K)

variable {m : Memory} {tr : Nat → Registers} {n s i : Nat} {c : Cuts} {r : OsRange}
  {d : Felt} {o : Offsets} {port : Option Ports} {v : Frame}

/-- A successful test identifies the exact label and both offsets. -/
theorem slot_present (h : slot m d s o port i = true) {t : Ports} (present : port = some t) :
    ∃ j, j < s ∧ m (d + Felt.ofNat' j).val = some (OsNames.nameAt i) ∧
      t.given = ⟨.fp,o.given j⟩ ∧ t.back = ⟨.ap,o.back j⟩ := by
  subst port
  simpa only [slot,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] using h

/-- Conversely no tracked label can silently disappear from the frame. -/
theorem slot_required (h : slot m d s o port i = true) {j : Nat} (lt : j < s)
    (label : m (d + Felt.ofNat' j).val = some (OsNames.nameAt i)) : port ≠ none := by
  intro eq
  subst port
  have at_ : (List.range s).any (fun k =>
      decide (m (d + Felt.ofNat' k).val = some (OsNames.nameAt i))) = true :=
    List.any_eq_true.mpr ⟨j,List.mem_range.mpr lt,decide_eq_true label⟩
  simp only [slot,at_,Bool.not_true,Bool.false_eq_true] at h

/-- The real update and port equalities, using the frame's own recorded
addresses. The final conjunct applies to every tracked kind. -/
structure Bound (m : Memory) (w : Felt) (v : Frame) : Prop where
  /-- A compiled ten-row validation for these exact addresses. -/
  update : OsComposition.Checked m 1 (Felt.ofNat' v.rc) (Felt.ofNat' v.p) (Felt.ofNat' v.q) w
  /-- The range port refers to row one of each vector. -/
  range : OsComposition.PortsAgree m v.call v.call.range (Felt.ofNat' v.p+1) (Felt.ofNat' v.q+1)
  /-- Every tracked segment port refers to the corresponding vector row. -/
  others : ∀ K, OsComposition.PortsAgree m v.call (v.call.segment K)
    (Felt.ofNat' v.p + Felt.ofNat' (OsValidate.index K))
    (Felt.ofNat' v.q + Felt.ofNat' (OsValidate.index K))

private theorem bindSlots {w : Felt}
    (update : OsComposition.Checked m 1 (Felt.ofNat' v.rc) (Felt.ofNat' v.p) (Felt.ofNat' v.q) w)
    (checked : slots m d s o v.call = true)
    (agree : ∀ p j, j < 10 → slot m d s o p j = true →
      OsComposition.PortsAgree m v.call p (Felt.ofNat' v.p + Felt.ofNat' j)
        (Felt.ofNat' v.q + Felt.ofNat' j)) : Bound m w v := by
  simp only [slots,Bool.and_eq_true] at checked
  exact ⟨update,agree _ 1 (by decide) checked.1,fun K =>
    agree _ _ (by cases K <;> decide) (List.all_eq_true.mp checked.2 K (by cases K <;> decide))⟩

private theorem beginRun (cpu : Trace m n tr) (window : OsWindows.Valid tr 16377 n 0 v.window)
    (inside : within tr i v.first = true) :
    RunIn m region (v.first-i) (tr i) v.call.start ∧ ¬region v.call.start.pc := by
  have pos : 0 < v.count := window.positive
  have lt : v.first+v.count < n := window.fits
  have entry : tr v.first = v.call.start := window.entry
  have out : 16377 ≤ (tr v.first).pc := window.outside v.first ⟨Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
  rw [← entry]
  exact ⟨cut cpu (by omega) inside,fun h => Nat.not_lt_of_ge out h.2⟩

private theorem afterRun (cpu : Trace m n tr) (window : OsWindows.Valid tr 16377 n 0 v.window)
    (out : ¬region (tr n).pc) :
    ∃ k u, RunIn m region k v.call.stop u ∧ ¬region u.pc := by
  obtain ⟨k,_,run,ext⟩ := untilOutside cpu out (Nat.le_of_lt window.fits)
  rw [window.back] at run
  exact ⟨k,_,run,ext⟩

/-- Read fields provisionally. Each used field must separately pass a
positive memory assertion. A hole never supplies a zero-valued field. -/
def atCell (m : Memory) (a : Nat) := (m a).getD 0

/-- Bind the selection entry, modern frame, initialized tables and update
output location. No pointer-equality tests between slots and vectors. -/
def modern (m : Memory) (tr : Nat → Registers) (c : Cuts) (v : Frame) : Bool :=
  let f := v.call.stop.fp
  let params := atCell m (f+10)
  let s := (atCell m (f+14)).val
  let d := atCell m (f+15)
  let rc := atCell m (f+8)
  let i := v.first - (167+s)
  let a := (tr i).ap
  let z := v.call.stop.ap - (s+5)
  decide (s ≤ 10 ∧ c.init < i ∧ v.first+v.count < c.close ∧
    tr i = ⟨6906,a,f⟩ ∧ v.call.stop = ⟨6920,z+s+5,f⟩ ∧
    a+129 < PRIME ∧ z+s+298 < PRIME ∧ f < PRIME ∧ v.call.start.pc < PRIME ∧
    m (f+4) = some (Felt.ofNat' v.call.start.pc) ∧ m (f+8) = some rc ∧
    rc+2 = Felt.ofNat' v.rc ∧ m (f+9) = some (Felt.ofNat' v.p) ∧
    m (f+10) = some params ∧ m (f+14) = some (Felt.ofNat' s) ∧ m (f+15) = some d ∧
    m params.val = some (Felt.ofNat' ((tr c.init).fp+1)) ∧
    m (params.val+1) = some (Felt.ofNat' ((tr c.init).fp+11)) ∧
    m (z+s+297) = some (Felt.ofNat' v.q)) &&
  within tr i v.first && slots m d s (modernOffsets s) v.call

/-- Every modern invocation has the checked update and port agreement.
Both runs are subtraces. The first ends at this very contract entry. -/
theorem modern_bound (cpu : Trace m n tr) (context : Executed m tr n c r)
    (window : OsWindows.Valid tr 16377 n 0 v.window) (h : modern m tr c v = true) :
    Bound m (Felt.ofNat' ((tr c.init).fp+11)) v := by
  simp only [modern,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,_,_,start,resume,stack,room,frame,small,dest,cursor,addr,previous,table,num,chosen,
    labels,widths,recorded⟩,inside⟩,ports⟩ := h
  obtain ⟨enter,external⟩ := beginRun cpu window inside
  rw [start] at enter
  obtain ⟨k,u,run,out⟩ := afterRun cpu window context.outside
  have target : ¬region (Felt.ofNat' v.call.start.pc).val := by
    rwa [Felt.val_ofNat',Nat.mod_eq_of_lt small]
  obtain ⟨_,_,q,update,_,result,agree⟩ := OsInvocation.dispatch context.program.invoke
    (by decide) stack room frame dest target cursor previous table num chosen labels widths
    context.names enter external resume run out
  cases result.symm.trans recorded
  rw [addr] at update
  exact bindSlots update ports fun p j lt checked =>
    agree p j lt (fun _ present => slot_present checked present)


/-- The Cairo 0 context contains the caller's selected inputs, starting
one cell after the syscall pointer. Read the count from the same class
record that supplies the list of names. -/
def legacy (m : Memory) (tr : Nat → Registers) (c : Cuts) (v : Frame) : Bool :=
  let f := v.call.stop.fp - 9
  let cls := atCell m (f+9)
  let ctx := atCell m (f+12)
  let params := atCell m (f+14)
  let s := (atCell m (cls.val+7)).val
  let d := atCell m (cls.val+8)
  let i := v.first - (166+s)
  let a := (tr i).ap
  let z := v.call.stop.ap - (s+2)
  loaded m 8890 OsLegacy.contextWords &&
  decide (s ≤ 10 ∧ c.init < i ∧ v.first+v.count < c.close ∧
    tr i = ⟨8890,a,f+9⟩ ∧ v.call.stop = ⟨8908,z+s+2,f+9⟩ ∧
    a+115 < PRIME ∧ z+s+297 < PRIME ∧ f+9 < PRIME ∧ ctx.val+1+s < PRIME ∧
    v.call.start.pc < PRIME ∧ m (f+11) = some (Felt.ofNat' v.call.start.pc) ∧
    m (f+10) = some (Felt.ofNat' v.rc) ∧ m f = some (Felt.ofNat' v.p) ∧
    m (f+9) = some cls ∧ m (f+12) = some ctx ∧ m (f+14) = some params ∧
    m (cls.val+7) = some (Felt.ofNat' s) ∧ m (cls.val+8) = some d ∧
    m params.val = some (Felt.ofNat' ((tr c.init).fp+1)) ∧
    m (params.val+1) = some (Felt.ofNat' ((tr c.init).fp+11)) ∧
    m (z+s+296) = some (Felt.ofNat' v.q)) &&
  within tr i v.first && slots m d s (legacyOffsets s v.call.start.fp ctx) v.call

/-- The compiled legacy context, return and update bind all the recorded
slots to the same initialized table used for Cairo 1. -/
theorem legacy_bound (cpu : Trace m n tr) (context : Executed m tr n c r)
    (window : OsWindows.Valid tr 16377 n 0 v.window) (h : legacy m tr c v = true) :
    Bound m (Felt.ofNat' ((tr c.init).fp+11)) v := by
  simp only [legacy,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨code,_,_,_,start,resume,stack,room,frame,space,small,dest,cursor,previous,cls,ctx,
    table,num,chosen,labels,widths,recorded⟩,inside⟩,ports⟩ := h
  obtain ⟨enter,external⟩ := beginRun cpu window inside
  rw [start] at enter
  obtain ⟨k,u,run,out⟩ := afterRun cpu window context.outside
  have target : ¬region (Felt.ofNat' v.call.start.pc).val := by
    rwa [Felt.val_ofNat',Nat.mod_eq_of_lt small]
  obtain ⟨_,_,q,update,_,result,agree⟩ := OsLegacy.dispatch context.program.invoke
    (loaded_sound code) context.program.legacy (by decide) stack room frame space
    dest target cursor previous cls ctx table num chosen labels widths context.names
    enter external resume run out
  cases result.symm.trans recorded
  exact bindSlots update ports fun p j lt check =>
    agree p j lt (fun _ present => slot_present check present)

/-- Dispatch on the actual relocated return PC. Both paths check their
own call and return sites, including the restored FP and stack offsets. -/
def checked (m : Memory) (tr : Nat → Registers) (c : Cuts) (v : Frame) : Bool :=
  if v.call.stop.pc = 6920 then modern m tr c v else legacy m tr c v

/-- Check every excursion, including calls with no selected builtins. -/
def validCalls (m : Memory) (tr : Nat → Registers) (c : Cuts) (t : Schedule) : Bool :=
  t.visits.toList.all (checked m tr c)

variable {t : Schedule}

/-- Extract the individual check for any index in the supplied schedule. -/
theorem valid_at (h : validCalls m tr c t = true) (lt : i < t.visits.size) :
    checked m tr c t.visits[i] = true :=
  List.all_eq_true.mp h _ (Array.mem_toList_iff.mpr (Array.getElem_mem lt))

/-- A frame with a verified body has its own concrete invocation and update. -/
theorem checked_bound (cpu : Trace m n tr) (context : Executed m tr n c r)
    (window : OsWindows.Valid tr 16377 n 0 v.window) (h : checked m tr c v = true) :
    Bound m (Felt.ofNat' ((tr c.init).fp+11)) v := by
  unfold checked at h
  split at h
  · exact modern_bound cpu context window h
  · exact legacy_bound cpu context window h

/-- The partition and dispatch checks refer to exactly the same trace, heap
and initialization. Every step outside the OS belongs to a bound call. -/
theorem coverage (cpu : OsTrace.mismatch m tr 0 n = none)
    (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (beginning : setup m tr n c t.range = true) (checkedAll : validCalls m tr c t = true) :
    Executed m tr n c t.range ∧
    (∀ j, ∀ lt : j < t.visits.size, Bound m (Felt.ofNat' ((tr c.init).fp+11)) t.visits[j]) ∧
    (∀ k, k < n → (16377 ≤ (tr k).pc ↔
      ∃ v ∈ t.visits.toList, v.window.contains k ∧ Bound m (Felt.ofNat' ((tr c.init).fp+11)) v)) := by
  have trace := OsTrace.trace cpu
  have init := executed trace beginning
  refine ⟨init,fun _ lt => checked_bound trace init (OsWindows.valid partition (Schedule.contains lt))
    (valid_at checkedAll lt),?_⟩
  intro k hi
  rw [OsWindows.coverage partition (Nat.zero_le k) hi]
  constructor
  · rintro ⟨w,mem,inside⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact ⟨v,hv,inside,checked_bound trace init (OsWindows.valid partition mem)
      (List.all_eq_true.mp checkedAll v hv)⟩
  · rintro ⟨v,hv,inside,_⟩
    exact ⟨v.window,List.mem_map.mpr ⟨v,hv,rfl⟩,inside⟩

end HairyCairoChecker.V1.OsDispatch
