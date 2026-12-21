import HairyCairoChecker.SierraCasm.Payload
import HairyCairoSpec.Refine.Ownership

/-! # Executable certificate for a whole-execution ownership ledger

`Own.check` decides, for a concrete memory and a concrete list of states,
that the states form a trace, that each claimed cell is read at its claimed
step and by no earlier step, that every reservation is above the floor and
below `2^64`, and that no step claims two cells. `Own.check_sound` turns a
positive answer into `Ledger.Valid`, so the generic ownership theorems of
`HairyCairoSpec.Refine.Ownership` apply to the certified trace.

The payload certificate is the one-cell instance: its `mask` is `hide` of
the single payload address (`Payload.mask_eq_hide`), and a clean payload path
is an untouched trace (`Payload.Path.untouched`).

`demo_owned` is the non-vacuity witness: a real three-step trace with two
reservations, one written through `ap` and one through a pointer read from
the frame, is certified and both reservations are owned. `demo_alias` is the
negative control: claiming the frame cell that holds the pointer fails,
because an earlier step reads it.
-/

namespace HairyCairoChecker.V1.Own

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Math.Array
open HairyCairoSpec.Refine.Ownership

/-- One certified VM step. -/
def stepB (m : Memory) (s t : Registers) : Bool :=
  match Automatic.hop m s with
  | some ⟨u, _⟩ => u == t
  | none => false

theorem stepB_sound {m : Memory} {s t : Registers} (h : stepB m s t = true) : Step m s t := by
  unfold stepB at h
  split at h
  · next u hu _ =>
    have : u = t := by simpa using h
    exact this ▸ hu
  · contradiction

/-- The cells read by the instruction at `s.pc`. -/
def accessesB (m : Memory) (s : Registers) (c : Nat) : Bool :=
  c == s.pc ||
    match m s.pc with
    | none => false
    | some w =>
      match decode w.val with
      | none => false
      | some i =>
        addr (s.base i.dstRegister) i.off0.val == some c ||
          match addr (s.base i.op0Register) i.off1.val with
          | none => false
          | some a => a == c ||
            match m a with
            | none => false
            | some y => op1Address i s y == some c

theorem accessesB_sound {m : Memory} {s : Registers} {c : Nat} (h : accessesB m s c = true) :
    Accesses m s c := by
  unfold accessesB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact .fetch
  split at h
  · contradiction
  next w hw =>
  split at h
  · contradiction
  next i hi =>
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hd | h
  · exact .dst hw hi hd
  split at h
  · contradiction
  next a ha =>
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact .op0 hw hi ha
  split at h
  · contradiction
  next y hy =>
  simp only [beq_iff_eq] at h
  exact .op1 hw hi ha hy h

/-- A trace given as a list of states. -/
def traceOf (states : List Registers) (j : Nat) : Registers := states.getD j ⟨0, 0, 0⟩

/-- Every step of the first `k` runs with `S` hidden. -/
def untouchedB (m : Memory) (S : Nat → Bool) (tr : Nat → Registers) (k : Nat) : Bool :=
  (List.range k).all fun j => stepB (m.hide S) (tr j) (tr (j+1))

theorem untouchedB_sound {m : Memory} {S : Nat → Bool} {tr : Nat → Registers} {k : Nat}
    (h : untouchedB m S tr k = true) : Untouched m S tr k := by
  intro j hj
  exact stepB_sound (List.all_eq_true.mp h j (List.mem_range.mpr hj))

/-- One reservation. -/
def reservationB (m : Memory) (tr : Nat → Registers) (n floor : Nat) (r : Reservation) : Bool :=
  r.steps.length == r.values.length && decide (floor ≤ r.start) &&
    decide (r.start + r.values.length < 2^64) &&
    ((List.range r.values.length).all fun j => m (r.start + j) == r.values[j]?) &&
    (List.range r.steps.length).all fun j =>
      match r.steps[j]? with
      | none => false
      | some k => decide (k < n) && accessesB m (tr k) (r.start + j) &&
          untouchedB m (only (r.start + j)) tr k

theorem reservationB_sound {m : Memory} {tr : Nat → Registers} {n floor : Nat} {r : Reservation}
    (h : reservationB m tr n floor r = true) : r.Valid m tr n floor := by
  simp only [reservationB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨len, above⟩, bound⟩, cells⟩, first⟩ := h
  refine ⟨len, above, bound, fun j hj => ?_, fun j hj => ?_⟩
  · have := cells j hj
    rwa [List.getElem?_eq_getElem hj] at this
  · have := first j hj
    rw [List.getElem?_eq_getElem hj] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, accessesB_sound this.1.2, untouchedB_sound this.2⟩

/-- No step is listed twice, within or across reservations. -/
def distinctB (L : Ledger) : Bool :=
  (List.range L.length).all fun i => (List.range L.length).all fun i' =>
    match L[i]?, L[i']? with
    | some r, some r' =>
      (List.range r.steps.length).all fun j => (List.range r'.steps.length).all fun j' =>
        r.steps[j]? != r'.steps[j']? || (i == i' && j == j')
    | _, _ => false

theorem distinctB_sound {L : Ledger} (h : distinctB L = true) {i j c k i' j' c' : Nat}
    (a : L.Claims i j c k) (b : L.Claims i' j' c' k) : i = i' ∧ j = j' := by
  obtain ⟨hi, hj, _, ek⟩ := a
  obtain ⟨hi', hj', _, ek'⟩ := b
  have row := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) i'
    (List.mem_range.mpr hi')
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at row
  have cell := List.all_eq_true.mp (List.all_eq_true.mp row j (List.mem_range.mpr hj)) j'
    (List.mem_range.mpr hj')
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', ek, ek'] at cell
  simpa using cell

/-- The whole ledger over a listed trace of `n` steps. -/
def check (m : Memory) (states : List Registers) (n floor : Nat) (L : Ledger) : Bool :=
  ((List.range n).all fun j => stepB m (traceOf states j) (traceOf states (j+1))) &&
    L.all (reservationB m (traceOf states) n floor) && distinctB L

theorem check_sound {m : Memory} {states : List Registers} {n floor : Nat} {L : Ledger}
    (h : check m states n floor L = true) : L.Valid m (traceOf states) n floor := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨steps, each⟩, distinct⟩ := h
  exact ⟨fun j hj => stepB_sound (steps j hj),
    fun i hi => reservationB_sound (each _ (List.getElem_mem hi)), distinctB_sound distinct⟩

/-! ## The payload certificate is the one-cell instance -/

theorem _root_.HairyCairoChecker.V1.Payload.mask_eq_hide (m : Memory) :
    Payload.mask m = m.hide (only Payload.address) := by
  funext j
  simp [Payload.mask, Memory.hide, only]

/-- A clean payload path leaves the payload cell untouched for its whole length. -/
theorem _root_.HairyCairoChecker.V1.Payload.Path.untouched {p : Sierra} {c : Casm} {t : Cert}
    {md : Meta} {m : Memory} {a : Felt} {n : Nat} {s z : Registers}
    (h : Payload.Path p c t md m a none n s z) :
    ∃ tr : Nat → Registers, tr 0 = s ∧ tr n = z ∧ Trace m n tr ∧
      Untouched m (only Payload.address) tr n := by
  have clean := h.clean
  rw [Payload.mask_eq_hide] at clean
  exact Run.untouched clean

/-! ## Non-vacuity and the negative control -/

/-- `[ap+0] = 5; ap++`. -/
def pushFive : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.imm 5), true⟩

/-- `[ap+0] = [[fp+0]+0]; ap++`: copy the cell the frame pointer points at. -/
def copyThrough : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.doubleDeref ⟨.fp, 0⟩ 0), true⟩

/-- Code at 0, a frame at 5 holding the pointer 100, a stack from 10 and a
heap cell at 100. -/
def demoMemory : Memory := fun j =>
  match j with
  | 0 => some (Felt.ofInt (pushFive.words[0]!))
  | 1 => some (Felt.ofInt (pushFive.words[1]!))
  | 2 => some (Felt.ofInt (copyThrough.words[0]!))
  | 4 => some 0
  | 5 => some 100
  | 10 => some 5
  | 11 => some 7
  | 100 => some 7
  | _ => none

/-- The computed trace: two steps. -/
def demoStates : List Registers := [⟨0, 10, 5⟩, ⟨2, 11, 5⟩, ⟨3, 12, 5⟩]

/-- The stack cell written by the first step and the heap cell read by the second. -/
def demoLedger : Ledger := [⟨10, [5], [0]⟩, ⟨100, [7], [1]⟩]

theorem demo_check : check demoMemory demoStates 2 10 demoLedger = true := by decide

/-- **Non-vacuity.** A real trace satisfies the ledger hypotheses, and both
reservations are owned against each other in the execution's heap. -/
theorem demo_owned :
    demoLedger.Valid demoMemory (traceOf demoStates) 2 10 ∧
      Owned (demoLedger.heap demoMemory) (demoLedger.others 0) 10 1 [5] ∧
      Owned (demoLedger.heap demoMemory) (demoLedger.others 1) 100 1 [7] := by
  have v := check_sound demo_check
  exact ⟨v, v.owned (i := 0) (by decide) (by decide), v.owned (i := 1) (by decide) (by decide)⟩

/-- **Negative control.** Cell 4 (`fp-1`) is the first operand of the first
step. A reservation that claims it at step 1, like an allocation hint that
returns a pointer into the activation record, is rejected by the theorem and
by the executable check. -/
theorem demo_alias :
    ¬Reservation.Valid demoMemory (traceOf demoStates) 2 10 ⟨4, [0], [1]⟩ ∧
      check demoMemory demoStates 2 4 [⟨4, [0], [1]⟩] = false := by
  refine ⟨Reservation.Valid.not_of_early_access (j := 0) (k := 0) (by decide) (by decide)
    (accessesB_sound (by decide)), by decide⟩

end HairyCairoChecker.V1.Own
