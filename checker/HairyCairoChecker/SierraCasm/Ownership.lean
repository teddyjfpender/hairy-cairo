import HairyCairoChecker.SierraCasm.Payload
import HairyCairoSpec.Refine.Ownership

/-! # Executable certificate for a whole-execution ownership ledger

`Own.check` decides, for a concrete memory, a concrete list of states and a
runner `Layout`, that the states form a trace, that each claimed cell is read
at its claimed step and by no earlier step, that every reservation is at or
above the layout's floor and below `2^64`, that no step claims two cells, and
that the layout describes the trace (`SegHyp`: runner segments below the
floor, loaded cells in the program or execution segment, and every cell a
step addresses from `pc`, `ap` or `fp` in the program or execution segment).
`Own.check_sound` turns a positive answer into `Ledger.Placed`, so the
generic ownership and separation theorems of
`HairyCairoSpec.Refine.Ownership` apply to the certified trace.

`ledgerB` is the check without the layout; it certifies only `Ledger.Valid`,
which does not separate the heap from runner memory. Whether a layout's
program segment and loaded cells are the ones the runner used is not decided
here: a consumer must build the layout from the artifact.

The payload certificate is the one-cell instance: its `mask` is `hide` of
the single payload address (`Payload.mask_eq_hide`), and a clean payload path
is an untouched trace (`Payload.Path.untouched`).

`demo_owned` is the non-vacuity witness: a real four-step trace with two
heap reservations, each first read through a pointer held in the frame, is
certified with its layout and both reservations are owned. The negative
controls (`demo_unplaced_valid`, `demo_rejected`, `demo_low_floor`) take a
code word, the frame cell holding the pointer, a stack cell written through
`ap` and a loaded constant read only through a pointer. `Ledger.Valid` alone
accepts each of them at floor 0; no layout of the trace places the first
three, no layout listing the constant as loaded places the fourth, and the
check rejects all four at the demo layout and rejects the floor-0 layout.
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

/-- The cells the instruction at `s.pc` addresses from a register: `Direct`
as a list. -/
def directCells (m : Memory) (s : Registers) : List Nat :=
  s.pc :: match m s.pc with
    | none => []
    | some w =>
      match decode w.val with
      | none => []
      | some i =>
        (addr (s.base i.dstRegister) i.off0.val).toList ++
          (addr (s.base i.op0Register) i.off1.val).toList ++
          (if i.op1Addr = .op0 then [] else (op1Address i s 0).toList)

theorem directCells_complete {m : Memory} {s : Registers} {c : Nat} (h : Direct m s c) :
    c ∈ directCells m s := by
  cases h with
  | fetch => exact List.mem_cons_self
  | dst hw hi hd => simp [directCells, hw, hi, hd]
  | op0 hw hi ha => simp [directCells, hw, hi, ha]
  | op1 hw hi ne hb => simp [directCells, hw, hi, ne, hb]

theorem directCells_sound {m : Memory} {s : Registers} {c : Nat} (h : c ∈ directCells m s) :
    Direct m s c := by
  unfold directCells at h
  rcases List.mem_cons.mp h with rfl | h
  · exact .fetch
  split at h
  · simp at h
  next w hw =>
  split at h
  · simp at h
  next i hi =>
  simp only [List.mem_append, Option.mem_toList] at h
  rcases h with (hd | ha) | hb
  · exact .dst hw hi hd
  · exact .op0 hw hi ha
  · split at hb
    · simp at hb
    · next ne => exact .op1 hw hi ne (by simpa using hb)

/-- The layout is ordered and its loaded cells are program or execution cells. -/
def layoutB (Lay : Layout) : Bool :=
  decide (Lay.program.stop ≤ Lay.floor) && decide (Lay.execution.stop ≤ Lay.floor) &&
    Lay.builtins.all (fun g => decide (g.stop ≤ Lay.floor)) && decide (Lay.floor < 2^64) &&
    Lay.loaded.all Lay.direct

/-- The layout describes the first `n` steps of the trace. -/
def segB (m : Memory) (tr : Nat → Registers) (n : Nat) (Lay : Layout) : Bool :=
  layoutB Lay && (List.range n).all fun k => (directCells m (tr k)).all Lay.direct

theorem segB_sound {m : Memory} {tr : Nat → Registers} {n : Nat} {Lay : Layout}
    (h : segB m tr n Lay = true) : SegHyp m tr n Lay := by
  simp only [segB, layoutB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨prog, exec⟩, bs⟩, bound⟩, loaded⟩, direct⟩ := h
  exact ⟨⟨prog, exec, bs, bound⟩, loaded,
    fun k hk c d => direct k hk c (directCells_complete d)⟩

/-- `Ledger.Valid` at a given floor, over a listed trace of `n` steps. This
alone does not separate the heap from runner memory. -/
def ledgerB (m : Memory) (states : List Registers) (n floor : Nat) (L : Ledger) : Bool :=
  ((List.range n).all fun j => stepB m (traceOf states j) (traceOf states (j+1))) &&
    L.all (reservationB m (traceOf states) n floor) && distinctB L

theorem ledgerB_sound {m : Memory} {states : List Registers} {n floor : Nat} {L : Ledger}
    (h : ledgerB m states n floor L = true) : L.Valid m (traceOf states) n floor := by
  simp only [ledgerB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨steps, each⟩, distinct⟩ := h
  exact ⟨fun j hj => stepB_sound (steps j hj),
    fun i hi => reservationB_sound (each _ (List.getElem_mem hi)), distinctB_sound distinct⟩

/-- The whole ledger over a listed trace of `n` steps, at the floor of a
layout that describes the same trace. -/
def check (m : Memory) (states : List Registers) (n : Nat) (Lay : Layout) (L : Ledger) : Bool :=
  ledgerB m states n Lay.floor L && segB m (traceOf states) n Lay

theorem check_sound {m : Memory} {states : List Registers} {n : Nat} {Lay : Layout} {L : Ledger}
    (h : check m states n Lay L = true) : L.Placed m (traceOf states) n Lay := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨ledgerB_sound h.1, segB_sound h.2⟩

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

/-! ## Non-vacuity and the negative controls -/

/-- `[ap+0] = 5; ap++`. Its unused first operand is `[fp-1]`. -/
def pushFive : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.imm 5), true⟩

/-- `[ap+0] = [[fp+f]+k]; ap++`: copy the `k`-th cell after the pointer held at `fp+f`. -/
def copyThrough (f k : Int) : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.doubleDeref ⟨.fp, f⟩ k), true⟩

/-- Program segment `[0, 6)`: four instructions in five words and the
constant 42 at 5. Execution segment from 6: the frame at `fp = 8` holds the
heap pointer 100 at 8 and the constant's address 5 at 9; the stack starts at
10. Heap cells 100 and 101. -/
def demoMemory : Memory := fun j =>
  match j with
  | 0 => some (Felt.ofInt (pushFive.words[0]!))
  | 1 => some (Felt.ofInt (pushFive.words[1]!))
  | 2 => some (Felt.ofInt ((copyThrough 0 0).words[0]!))
  | 3 => some (Felt.ofInt ((copyThrough 0 1).words[0]!))
  | 4 => some (Felt.ofInt ((copyThrough 1 0).words[0]!))
  | 5 => some 42
  | 7 => some 0
  | 8 => some 100
  | 9 => some 5
  | 10 => some 5
  | 11 => some 7
  | 12 => some 9
  | 13 => some 42
  | 100 => some 7
  | 101 => some 9
  | _ => none

/-- The computed trace: four steps, five states. -/
def demoStates : List Registers := [⟨0, 10, 8⟩, ⟨2, 11, 8⟩, ⟨3, 12, 8⟩, ⟨4, 13, 8⟩, ⟨5, 14, 8⟩]

/-- The runner layout of the demo: program `[0, 6)`, execution `[6, 20)`, an
empty builtin segment `[20, 24)`, the program image and the initial frame
loaded, heap from 64. -/
def demoLayout : Layout := ⟨⟨0, 6⟩, ⟨6, 20⟩, [⟨20, 24⟩], [0, 1, 2, 3, 4, 5, 7, 8, 9], 64⟩

/-- The two heap cells, each first read through the frame's pointer. -/
def demoLedger : Ledger := [⟨100, [7], [1]⟩, ⟨101, [9], [2]⟩]

theorem demo_check : check demoMemory demoStates 4 demoLayout demoLedger = true := by decide

/-- **Non-vacuity.** A real four-step trace and its layout satisfy the
placed-ledger hypotheses, and both heap reservations are owned against each
other and separated from every runner cell. -/
theorem demo_owned :
    demoLedger.Placed demoMemory (traceOf demoStates) 4 demoLayout ∧
      Owned (demoLedger.heap demoMemory) (demoLedger.others 0) 100 1 [7] ∧
      Owned (demoLedger.heap demoMemory) (demoLedger.others 1) 101 1 [9] := by
  have v := check_sound demo_check
  exact ⟨v, v.valid.owned (i := 0) (by decide) (by decide),
    v.valid.owned (i := 1) (by decide) (by decide)⟩

/-- A code word: cell 2 is first read when step 1 fetches it. -/
def codeWord : Reservation := ⟨2, [Felt.ofInt ((copyThrough 0 0).words[0]!)], [1]⟩

/-- The frame cell holding the heap pointer: first read by step 1 as its first operand. -/
def framePointer : Reservation := ⟨8, [100], [1]⟩

/-- A stack cell: first read by step 0 as its `ap` destination. -/
def stackCell : Reservation := ⟨10, [5], [0]⟩

/-- A loaded constant: first read by step 3, through the pointer at `fp+1`. -/
def loadedConstant : Reservation := ⟨5, [42], [3]⟩

/-- Each of the four is accepted by `Ledger.Valid` alone at a low floor:
every cell is first read at its listed step. This is the gap a layout closes. -/
theorem demo_unplaced_valid :
    ledgerB demoMemory demoStates 4 0 [codeWord] = true ∧
      ledgerB demoMemory demoStates 4 0 [framePointer] = true ∧
      ledgerB demoMemory demoStates 4 0 [stackCell] = true ∧
      ledgerB demoMemory demoStates 4 0 [loadedConstant] = true := by decide

/-- A cell the executable check lists as directly addressed by step `k`. -/
theorem demo_direct {k c : Nat} (h : c ∈ directCells demoMemory (traceOf demoStates k)) :
    Direct demoMemory (traceOf demoStates k) c := directCells_sound h

/-- **Negative controls.** No layout of the demo trace places the code word,
the frame cell holding the pointer, or the stack cell; no layout that lists
the constant among its loaded cells places it. The executable check rejects
all four at the demo layout. -/
theorem demo_rejected :
    (∀ Lay : Layout, ¬Ledger.Placed demoMemory (traceOf demoStates) 4 Lay [codeWord]) ∧
      (∀ Lay : Layout, ¬Ledger.Placed demoMemory (traceOf demoStates) 4 Lay [framePointer]) ∧
      (∀ Lay : Layout, ¬Ledger.Placed demoMemory (traceOf demoStates) 4 Lay [stackCell]) ∧
      (∀ Lay : Layout, 5 ∈ Lay.loaded → ¬Ledger.Placed demoMemory (traceOf demoStates) 4 Lay [loadedConstant]) ∧
      check demoMemory demoStates 4 demoLayout [codeWord] = false ∧
      check demoMemory demoStates 4 demoLayout [framePointer] = false ∧
      check demoMemory demoStates 4 demoLayout [stackCell] = false ∧
      check demoMemory demoStates 4 demoLayout [loadedConstant] = false := by
  refine ⟨fun _ => Ledger.Placed.not_of_direct (i := 0) (c := 2) (k := 1) (by decide) (by decide)
      (by decide) (demo_direct (by decide)),
    fun _ => Ledger.Placed.not_of_direct (i := 0) (c := 8) (k := 1) (by decide) (by decide)
      (by decide) (demo_direct (by decide)),
    fun _ => Ledger.Placed.not_of_direct (i := 0) (c := 10) (k := 0) (by decide) (by decide)
      (by decide) (demo_direct (by decide)),
    fun _ mem => Ledger.Placed.not_of_loaded (i := 0) (by decide) (by decide) mem,
    by decide, by decide, by decide, by decide⟩

/-- A layout whose floor sits below the code is rejected by the check, so a
caller cannot recover the four reservations by lowering the floor. -/
theorem demo_low_floor :
    check demoMemory demoStates 4 { demoLayout with floor := 0 } [codeWord] = false ∧
      segB demoMemory (traceOf demoStates) 4 { demoLayout with floor := 0 } = false := by decide

end HairyCairoChecker.V1.Own
