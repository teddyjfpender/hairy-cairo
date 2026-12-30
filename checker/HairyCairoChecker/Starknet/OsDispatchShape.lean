import HairyCairoChecker.Starknet.OsDispatchCalls

/-! # Recovered slots match the list selected by the compiled OS

The presence of a port is equivalent to its label occurring in the list
used at dispatch. Each such occurrence has a unique position. This binds
the tracked frame offsets to the memory used by the selector. Whether
the supplied class implements the expected Sierra ABI is a separate claim.
ECDSA and segment arena participate in the name ordering but are outside
the port type.
-/

namespace HairyCairoChecker.V1.OsDispatch

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoChecker.V1.OsObserved

/-- A subset is ordered by the initialized table, not lexicographically. -/
def Ordered (m : Memory) (d : Felt) (s : Nat) (idx : Nat → Nat) : Prop :=
  ∀ j, j < s → idx j < 10 ∧ m (d + Felt.ofNat' j).val = some (OsNames.nameAt (idx j)) ∧
    ∀ k, k < j → idx k < idx j

/-- A row is absent exactly when there is no corresponding slot. When
present, its two offsets identify the unique position in the subset. -/
def ExactPort (s : Nat) (idx : Nat → Nat) (o : Offsets) (port : Option Ports) (i : Nat) : Prop :=
  (port = none ↔ ∀ j, j < s → idx j ≠ i) ∧
  ∀ t, port = some t ↔ ∃ j, j < s ∧ idx j = i ∧
    t = ⟨⟨.fp,o.given j⟩,⟨.ap,o.back j⟩⟩ ∧ ∀ k, k < s → idx k = i → k = j

/-- All tracked ports use the same ordered injection into the ten rows. -/
def ExactSlots (m : Memory) (d : Felt) (s : Nat) (o : Offsets) (call : OsCall) : Prop :=
  s ≤ 10 ∧ ∃ idx, Ordered m d s idx ∧ ExactPort s idx o call.range 1 ∧
    ∀ K, ExactPort s idx o (call.segment K) (OsValidate.index K)

variable {m : Memory} {d e p q : Felt} {s i j k : Nat} {idx : Nat → Nat}
    {o : Offsets} {port : Option Ports} {call : OsCall}

/-- Equal labels in the selected list come from one and the same position. -/
theorem Ordered.unique (ord : Ordered m d s idx) (x : j < s) (y : k < s)
    (eq : idx j = idx k) : j = k := by
  by_cases lower : j < k
  · exact absurd eq (Nat.ne_of_lt ((ord k y).2.2 j lower))
  by_cases higher : k < j
  · exact absurd eq.symm (Nat.ne_of_lt ((ord j x).2.2 k higher))
  omega

private theorem exactPort (ord : Ordered m d s idx) (row : i < 10)
    (ok : slot m d s o port i = true) : ExactPort s idx o port i := by
  have label (j : Nat) (lt : j < s) :
      m (d + Felt.ofNat' j).val = some (OsNames.nameAt i) ↔ idx j = i := by
    obtain ⟨small,read,_⟩ := ord j lt
    rw [read,Option.some.injEq]
    exact ⟨OsNames.unique ⟨idx j,small⟩ ⟨i,row⟩,congrArg OsNames.nameAt⟩
  have required (j : Nat) (lt : j < s) (eq : idx j = i) : port ≠ none :=
    slot_required ok lt ((label j lt).mpr eq)
  have position (t : Ports) (present : port = some t) :
      ∃ j, j < s ∧ idx j = i ∧ t = ⟨⟨.fp,o.given j⟩,⟨.ap,o.back j⟩⟩ := by
    obtain ⟨j,lt,read,g,b⟩ := slot_present ok present
    exact ⟨j,lt,(label j lt).mp read,by rw [← g,← b]⟩
  constructor
  · constructor
    · exact fun absent j lt eq => required j lt eq absent
    · intro missing
      cases h : port with
      | none => rfl
      | some t =>
        obtain ⟨j,lt,eq,_⟩ := position t h
        exact absurd eq (missing j lt)
  · intro t
    constructor
    · intro present
      obtain ⟨j,lt,eq,same⟩ := position t present
      exact ⟨j,lt,eq,same,fun k hk he => ord.unique hk lt (he.trans eq.symm)⟩
    · rintro ⟨j,lt,eq,rfl,only⟩
      cases h : port with
      | none => exact absurd h (required j lt eq)
      | some u =>
        obtain ⟨k,hk,he,hu⟩ := position u h
        rw [hu,only k hk he]

/-- The selector's injection supplies the order, while the comparison of
offsets forces exactly the indicated call ports to be present. -/
theorem exact_slots (names : OsNames.Names m e) (sel : OsSelect.Selection m e p d q 10 s)
    (tested : slots m d s o call = true) : ExactSlots m d s o call := by
  obtain ⟨size,ι,rows⟩ := sel
  have order : Ordered m d s ι := by
    intro j lt
    obtain ⟨small,⟨x,a,b⟩,_,prior⟩ := rows j lt
    exact ⟨small,b.trans (a.symm.trans (names _ small)),prior⟩
  simp only [slots,Bool.and_eq_true] at tested
  exact ⟨size,ι,order,exactPort order (by decide) tested.1,fun K =>
    exactPort order (by cases K <;> decide)
      (List.all_eq_true.mp tested.2 K (by cases K <;> decide))⟩

/-- Read the list and its length from the branch's actual frame, including
the legacy class and context pointers, with no external ABI columns. -/
def Shape (m : Memory) (v : Frame) : Prop :=
  if v.call.stop.pc = 6920 then
    let f := v.call.stop.fp
    let n := (atCell m (f+14)).val
    ExactSlots m (atCell m (f+15)) n (modernOffsets n) v.call
  else
    let f := v.call.stop.fp-9
    let cls := atCell m (f+9)
    let n := (atCell m (cls.val+7)).val
    ExactSlots m (atCell m (cls.val+8)) n
      (legacyOffsets n v.call.start.fp (atCell m (f+12))) v.call

variable {tr : Nat → Registers} {n : Nat} {v : Frame} {t : Schedule} {c : Cuts} {r : OsRange}

private theorem entryCut (cpu : Trace m n tr) (window : OsWindows.Valid tr 16377 n 0 v.window)
    (inside : within tr i v.first = true) :
    RunIn m region (v.first-i) (tr i) v.call.start ∧ ¬region v.call.start.pc := by
  have pos : 0 < v.count := window.positive
  have lt : v.first+v.count < n := window.fits
  have entry : tr v.first = v.call.start := window.entry
  have out : 16377 ≤ (tr v.first).pc := window.outside v.first ⟨Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
  rw [← entry]
  exact ⟨cut cpu (by omega) inside,fun h => Nat.not_lt_of_ge out h.2⟩

/-- Each path uses its own entry code but the very same name table. -/
theorem shape (cpu : Trace m n tr) (context : Executed m tr n c r)
    (window : OsWindows.Valid tr 16377 n 0 v.window) (h : checked m tr c v = true) :
    Shape m v := by
  by_cases branch : v.call.stop.pc = 6920
  · simp only [checked,ite_eq_left branch,modern,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨len,_,_,start,_,stack,_,frame,_,_,_,_,prev,table,num,chosen,labels,_,_⟩,inside⟩,ports⟩ := h
    obtain ⟨enter,external⟩ := entryCut cpu window inside
    rw [start] at enter
    have big := two_pow_251_lt_PRIME
    have im := context.program.invoke
    have sel := OsSelect.input_site im.select im.input im.helper im.site
      (fun j hj => ⟨by omega,by omega⟩) (by decide) stack frame (by omega)
      prev table labels num chosen enter external
    simp only [Shape,ite_eq_left branch]
    exact exact_slots context.names sel.1 ports
  · simp only [checked,ite_eq_right branch,legacy,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨code,len,_,_,start,_,stack,_,frame,_,small,dest,_,prev,cls,ctx,table,num,
      chosen,labels,_,_⟩,inside⟩,ports⟩ := h
    obtain ⟨enter,external⟩ := entryCut cpu window inside
    rw [start] at enter
    have target : ¬region (Felt.ofNat' v.call.start.pc).val := by
      rwa [Felt.val_ofNat',Nat.mod_eq_of_lt small]
    have big := two_pow_251_lt_PRIME
    have sel := OsLegacy.entry (loaded_sound code) context.program.invoke.select
      context.program.legacy (by decide) (by omega) stack frame (by omega) cls ctx table labels
      (by rw [Nat.add_sub_cancel]; exact prev) num chosen dest target enter external
    simp only [Shape,ite_eq_right branch]
    exact exact_slots context.names sel.2.1 ports

/-- No successful replay can omit a selected tracked port at any visit. -/
theorem all_shapes (cpu : Trace m n tr) (context : Executed m tr n c r)
    (windows : OsWindows.check tr 16377 n 0 t.windows = true)
    (calls : validCalls m tr c t = true) (lt : i < t.visits.size) : Shape m t.visits[i] :=
  shape cpu context (OsWindows.valid windows (Schedule.contains lt)) (valid_at calls lt)

end HairyCairoChecker.V1.OsDispatch
