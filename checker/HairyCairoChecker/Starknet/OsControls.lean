import HairyCairoChecker.Starknet.OsCalls
import HairyCairoChecker.Starknet.ClassControls

/-! # Controls for the conditions on the Starknet operating system

`Trust.OsChain` and `Trust.OsSegmentChain` have one field for each condition. Here each field is a value of
`RangeRule` or `SegmentRule`, and `osChain_iff` and `osSegmentChain_iff` say that these are the fields.

* `range_needed`: for each condition on the range-check segment, a memory and a chain in which **only** this
  condition fails and some call has a bad segment.
* `segment_needed`: the same for the segments of Pedersen, Poseidon, bitwise, EC-op and RangeCheck96.
* `segment_misaligned`, `segment_needs_range`: a check of the advance that ignores the size of an instance is not
  enough, and neither is a segment without the conditions on the range checks.
* `block_chain`, `block_segments`: a chain of two calls of one function that meets **all** conditions, with six
  builtins at once. `block_rules` applies the theorems to it.

The memories are small and made by hand. They are not recorded runs of the operating system, and the calls in them are
only registers at both ends: no code runs. So they say nothing about the other premises of `Certified.sound_in_chain`.
`OsWitness` computes all of them together for real calls. -/

namespace HairyCairoChecker.V1.Starknet.OsControls

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Casm (Memory Registers CellRef)

/-! ## The conditions as values -/

/-- The fields of `OsChain`. -/
inductive RangeRule where
  /-- `whole_address`. -/
  | wholeAddress
  /-- `whole_values`. -/
  | wholeValues
  /-- `O1_received`. -/
  | o1Received
  /-- `O1_returned`. -/
  | o1Returned
  /-- `O1_order`. -/
  | o1Order
  /-- `O2_cells`. -/
  | o2Cells
  /-- `O3_checked`. -/
  | o3Checked
  /-- `O4_first`. -/
  | o4First
  /-- `O4_next`. -/
  | o4Next
  /-- `O4_last`. -/
  | o4Last
  /-- `O5_forward`. -/
  | o5Forward
  /-- `O5_cells`. -/
  | o5Cells
  /-- `O6_moved`. -/
  | o6Moved
  /-- `O6_first`. -/
  | o6First
  /-- `calls`. -/
  | calls
  deriving DecidableEq, Repr

/-- All fields. -/
def RangeRule.all : List RangeRule := [.wholeAddress, .wholeValues, .o1Received, .o1Returned, .o1Order, .o2Cells,
  .o3Checked, .o4First, .o4Next, .o4Last, .o5Forward, .o5Cells, .o6Moved, .o6First, .calls]

theorem RangeRule.mem_all (x : RangeRule) : x ∈ RangeRule.all := by cases x <;> decide

/-- What each field says. -/
def RangeRule.Holds (m : Memory) (n : Nat) (call : Nat → OsCall) (r : OsRange) : RangeRule → Prop
  | .wholeAddress => r.stop.val < 2 ^ 64
  | .wholeValues => ∀ a, r.base.val ≤ a → a < r.stop.val → ∀ v, m a = some v → v.val < 2 ^ 128
  | .o1Received => r.received = r.base
  | .o1Returned => r.returned = r.stop
  | .o1Order => r.received.val ≤ r.returned.val
  | .o2Cells => ∀ i, i < n → ∀ c, (call i).range = some c →
      c.given.read m (call i).start = some (r.before i) ∧ c.back.read m (call i).stop = some (r.after i)
  | .o3Checked => ∀ i, i < n → m (r.cell i) = some (r.after i - r.before i)
  | .o4First => r.before 0 = r.split
  | .o4Next => ∀ i, i < n → r.before (i + 1) = r.after i
  | .o4Last => r.returned = r.before n
  | .o5Forward => ∃ k, k < 2 ^ 64 ∧ r.split = r.received + Felt.ofNat' k
  | .o5Cells => ∀ i, i < n → r.received.val ≤ r.cell i ∧ r.cell i < r.split.val
  | .o6Moved => r.received ≠ r.returned
  | .o6First => m r.received.val = some (r.returned - r.split)
  | .calls => n ≤ 2 ^ 64

theorem osChain_iff {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange} :
    OsChain m n call r ↔ ∀ x, RangeRule.Holds m n call r x := by
  constructor
  · intro h x
    cases x
    · exact h.whole_address
    · exact h.whole_values
    · exact h.O1_received
    · exact h.O1_returned
    · exact h.O1_order
    · exact h.O2_cells
    · exact h.O3_checked
    · exact h.O4_first
    · exact h.O4_next
    · exact h.O4_last
    · exact h.O5_forward
    · exact h.O5_cells
    · exact h.O6_moved
    · exact h.O6_first
    · exact h.calls
  · intro h
    exact ⟨h .wholeAddress, h .wholeValues, h .o1Received, h .o1Returned, h .o1Order, h .o2Cells, h .o3Checked,
      h .o4First, h .o4Next, h .o4Last, h .o5Forward, h .o5Cells, h .o6Moved, h .o6First, h .calls⟩

/-- The fields of `OsSegmentChain`. -/
inductive SegmentRule where
  /-- `base_address`. -/
  | baseAddress
  /-- `whole`. -/
  | whole
  /-- `O1_received`. -/
  | o1Received
  /-- `O1_returned`. -/
  | o1Returned
  /-- `O2_cells`. -/
  | o2Cells
  /-- `O3_counted`. -/
  | o3Counted
  /-- `O4_first`. -/
  | o4First
  /-- `O4_next`. -/
  | o4Next
  /-- `O4_last`. -/
  | o4Last
  /-- `O4_short`. -/
  | o4Short
  /-- `O5_cells`. -/
  | o5Cells
  deriving DecidableEq, Repr

/-- All fields. -/
def SegmentRule.all : List SegmentRule := [.baseAddress, .whole, .o1Received, .o1Returned, .o2Cells, .o3Counted,
  .o4First, .o4Next, .o4Last, .o4Short, .o5Cells]

theorem SegmentRule.mem_all (x : SegmentRule) : x ∈ SegmentRule.all := by cases x <;> decide

/-- What each field says. -/
def SegmentRule.Holds (F : AirFns) (K : Trust.Kind) (m : Memory) (n : Nat) (call : Nat → OsCall) (r : OsRange)
    (s : OsSegment) : SegmentRule → Prop
  | .baseAddress => s.base.val < 2 ^ 64
  | .whole => ∀ c, s.base.val + c * K.width ≤ s.stop.val → AirContract F K m s.base c
  | .o1Received => s.received = s.base
  | .o1Returned => s.returned = s.stop
  | .o2Cells => ∀ i, i < n → ∀ c, (call i).segment K = some c →
      c.given.read m (call i).start = some (s.before i) ∧ c.back.read m (call i).stop = some (s.after i)
  | .o3Counted => ∀ i, i < n → ∃ c, m (s.cell i) = some c ∧ s.after i - s.before i = c * Felt.ofNat' K.width
  | .o4First => s.before 0 = s.received + Felt.ofNat' (s.own 0 * K.width)
  | .o4Next => ∀ i, i < n → s.before (i + 1) = s.after i + Felt.ofNat' (s.own (i + 1) * K.width)
  | .o4Last => s.returned = s.before n
  | .o4Short => ∀ i, i ≤ n → s.own i < 2 ^ 64
  | .o5Cells => ∀ i, i < n → r.received.val ≤ s.cell i ∧ s.cell i < r.split.val

theorem osSegmentChain_iff {F : AirFns} {K : Trust.Kind} {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange}
    {s : OsSegment} : OsSegmentChain F K m n call r s ↔ ∀ x, SegmentRule.Holds F K m n call r s x := by
  constructor
  · intro h x
    cases x
    · exact h.base_address
    · exact h.whole
    · exact h.O1_received
    · exact h.O1_returned
    · exact h.O2_cells
    · exact h.O3_counted
    · exact h.O4_first
    · exact h.O4_next
    · exact h.O4_last
    · exact h.O4_short
    · exact h.O5_cells
  · intro h
    exact ⟨h .baseAddress, h .whole, h .o1Received, h .o1Returned, h .o2Cells, h .o3Counted, h .o4First, h .o4Next,
      h .o4Last, h .o4Short, h .o5Cells⟩

/-! ## What must follow for each call -/

/-- Every call has a good range-check segment, on the cells of its entry convention. This is `RcAir`
(`rangeGood_rcAir`). -/
def RangeGood (m : Memory) (n : Nat) (call : Nat → OsCall) : Prop := ∀ i, i < n → ∀ c, (call i).range = some c →
  ∃ P : Felt, c.given.read m (call i).start = some P ∧ P.val < 2 ^ 64 ∧
    ∀ Q : Felt, c.back.read m (call i).stop = some Q → RcSegment m P.val Q.val

theorem rangeGood_rcAir {m : Memory} {p : Sierra} {f : SFunc} {s z : Registers} :
    RangeGood m 1 (fun _ => callOf p f s z) ↔ RcAir p f m s z := by
  constructor
  · intro h cell q abi
    exact h 0 Nat.one_pos ⟨cell, ⟨.ap, -(q : Int)⟩⟩ (by simp [callOf, rangePorts, abi])
  · intro h i _ c port
    simp only [callOf, rangePorts, Option.map_eq_some_iff] at port
    obtain ⟨⟨cell, q⟩, abi, rfl⟩ := port
    exact h cell q abi

/-- Every call has a good segment of the builtin `K`, on the cells of its entry convention. -/
def SegmentGood (F : AirFns) (K : Trust.Kind) (m : Memory) (n : Nat) (call : Nat → OsCall) : Prop :=
  ∀ i, i < n → ∀ c, (call i).segment K = some c → ∀ P Q, c.given.read m (call i).start = some P →
    c.back.read m (call i).stop = some Q → Served F K m P Q

theorem rangeGood {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange} (h : OsChain m n call r) :
    RangeGood m n call := fun _ lt _ port => h.call_cells lt port

theorem segmentGood {F : AirFns} {K : Trust.Kind} {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange}
    {s : OsSegment} (range : OsChain m n call r) (h : OsSegmentChain F K m n call r s) : SegmentGood F K m n call :=
  fun _ lt _ port _ _ given back => h.call_cells range lt port given back

/-! ## Memories -/

/-- A memory with these cells and zero elsewhere. Addresses are numbers of the field. -/
def paint (l : List (Nat × Felt)) : Memory := fun a => some ((l.lookup (a % PRIME)).getD 0)

theorem paint_field (l : List (Nat × Felt)) : FieldMemory (paint l) := fun a => by simp only [paint, Nat.mod_mod]

theorem paint_small {l : List (Nat × Felt)} {b : Nat} (pos : 0 < b) (h : ∀ x ∈ l, x.2.val < b) (a : Nat) {v : Felt}
    (at_ : paint l a = some v) : v.val < b := by
  simp only [paint, Option.some.injEq] at at_
  subst at_
  cases e : l.lookup (a % PRIME) with
  | none => exact pos
  | some v =>
    refine h (a % PRIME, v) ?_
    clear h
    induction l with
    | nil => cases e
    | cons x l ih =>
      rw [List.lookup_cons] at e
      split at e
      · rename_i same
        cases e
        rw [show a % PRIME = x.1 by simpa using same]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e)

/-- A list of pointers as a function. -/
def nth (l : List Felt) (i : Nat) : Felt := l.getD i 0

/-- Call `i` reads its pointers at `500 + 10 i` and returns them at `505 + 10 i`: first the range-check pointer,
then that of any other builtin. -/
def toyCall (i : Nat) : OsCall where
  start := ⟨0, 503 + 10 * i, 503 + 10 * i⟩
  stop := ⟨0, 507 + 10 * i, 503 + 10 * i⟩
  range := some ⟨⟨.fp, -3⟩, ⟨.ap, -2⟩⟩
  segment _ := some ⟨⟨.fp, -2⟩, ⟨.ap, -1⟩⟩

/-- The frames of the first two calls. -/
def frames (before after : Nat → Felt) (shift : Nat) : List (Nat × Felt) :=
  (List.range 2).flatMap fun i => [(500 + 10 * i + shift, before i), (505 + 10 * i + shift, after i)]

/-! ## The conditions, computed -/

/-- `RangeRule.Holds`, computed for a memory without holes. -/
def rangeB (m : Memory) (n : Nat) (call : Nat → OsCall) (r : OsRange) : RangeRule → Bool
  | .wholeAddress => r.stop.val < 2 ^ 64
  | .wholeValues => (List.range (r.stop.val - r.base.val)).all fun k => (m (r.base.val + k)).all fun v => v.val < 2 ^ 128
  | .o1Received => r.received = r.base
  | .o1Returned => r.returned = r.stop
  | .o1Order => r.received.val ≤ r.returned.val
  | .o2Cells => (List.range n).all fun i => (call i).range.all fun c =>
      c.given.read m (call i).start == some (r.before i) && c.back.read m (call i).stop == some (r.after i)
  | .o3Checked => (List.range n).all fun i => m (r.cell i) == some (r.after i - r.before i)
  | .o4First => r.before 0 = r.split
  | .o4Next => (List.range n).all fun i => r.before (i + 1) == r.after i
  | .o4Last => r.returned = r.before n
  | .o5Forward => (r.split - r.received).val < 2 ^ 64
  | .o5Cells => (List.range n).all fun i => r.received.val ≤ r.cell i && r.cell i < r.split.val
  | .o6Moved => r.received ≠ r.returned
  | .o6First => m r.received.val = some (r.returned - r.split)
  | .calls => n ≤ 2 ^ 64

private theorem forward_iff {a b : Felt} : (∃ k, k < 2 ^ 64 ∧ a = b + Felt.ofNat' k) ↔ (a - b).val < 2 ^ 64 := by
  have big := two_pow_251_lt_PRIME
  constructor
  · rintro ⟨k, lt, rfl⟩
    rw [show b + Felt.ofNat' k - b = Felt.ofNat' k by grind, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact lt
  · intro h
    refine ⟨_, h, ?_⟩
    rw [show Felt.ofNat' (a - b).val = a - b from Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (a - b).isLt])]
    grind

private theorem all_ports {o : Option Ports} {q : Ports → Bool} {R : Ports → Prop} (h : ∀ c, q c = true ↔ R c) :
    o.all q = true ↔ ∀ c, o = some c → R c := by
  cases o <;> simp [h]

theorem rangeB_iff {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange} (x : RangeRule) :
    rangeB m n call r x = true ↔ RangeRule.Holds m n call r x := by
  cases x <;> simp only [rangeB, RangeRule.Holds, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.and_eq_true, forward_iff, ne_eq]
  case wholeValues =>
    constructor
    · intro h a lo hi v at_
      have := h (a - r.base.val) (by omega)
      rw [Nat.add_sub_cancel' lo, at_] at this
      simpa using this
    · intro h k lt
      cases e : m (r.base.val + k) with
      | none => rfl
      | some v => simpa using h _ (Nat.le_add_right _ _) (by omega) v e
  case o2Cells =>
    exact forall_congr' fun i => imp_congr_right fun _ => all_ports fun c => by simp

/-- One segment, computed. -/
def goodB (m : Memory) (P Q : Felt) : Bool := P.val ≤ Q.val && Q.val < 2 ^ 64 &&
  (List.range (Q.val - P.val)).all fun k => (m (P.val + k)).all fun v => v.val < 2 ^ 128

theorem goodB_complete {m : Memory} {P Q : Felt} (h : RcSegment m P.val Q.val) : goodB m P Q = true := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨h.le, h.bound⟩, fun k lt => ?_⟩
  cases e : m (P.val + k) with
  | none => rfl
  | some v => simpa using h.valid _ (Nat.le_add_right _ _) (by omega) v e

/-- Call `i` shows a bad range-check segment. -/
def rangeBad (m : Memory) (call : Nat → OsCall) (i : Nat) : Bool := match (call i).range with
  | some c => match c.given.read m (call i).start, c.back.read m (call i).stop with
    | some P, some Q => !goodB m P Q
    | _, _ => false
  | none => false

theorem rangeBad_sound {m : Memory} {n i : Nat} {call : Nat → OsCall} (lt : i < n) (bad : rangeBad m call i = true) :
    ¬ RangeGood m n call := by
  intro h
  unfold rangeBad at bad
  split at bad
  · rename_i c port
    split at bad
    · rename_i P Q hP hQ
      obtain ⟨P', hP', _, good⟩ := h i lt c port
      cases hP.symm.trans hP'
      rw [goodB_complete (good Q hQ)] at bad
      cases bad
    · cases bad
  · cases bad

/-! ## Range checks: every condition is needed -/

/-- Only the condition `x` fails, and some call has a bad segment. -/
def RangeControl (x : RangeRule) (m : Memory) (n : Nat) (call : Nat → OsCall) (r : OsRange) : Prop :=
  (∀ y, RangeRule.Holds m n call r y ↔ y ≠ x) ∧ ¬ RangeGood m n call

theorem rangeControl {x : RangeRule} {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange} (i : Nat)
    (h : (RangeRule.all.all fun y => rangeB m n call r y == (y != x)) = true ∧ i < n ∧ rangeBad m call i = true) :
    RangeControl x m n call r := by
  refine ⟨fun y => ?_, rangeBad_sound h.2.1 h.2.2⟩
  have := List.all_eq_true.mp h.1 y y.mem_all
  rw [beq_iff_eq] at this
  rw [← rangeB_iff, this]
  simp

/-- Two calls in a segment from 10. The first cell is the length of the part of the contracts, and the cells 11
and 12 hold the advances. The part of the contracts starts at `split`. -/
structure Toy where
  /-- Base and stop pointer of the proof system. -/
  base : Felt := 10
  /-- The stop pointer. -/
  stop : Felt
  /-- What the OS returns. -/
  returned : Felt := stop
  /-- Start of the part of the contracts. -/
  split : Felt := 13
  /-- Pointers before the calls and at the end. -/
  before : List Felt
  /-- Pointers after the calls. -/
  after : List Felt
  /-- The address of the second advance. -/
  second : Nat := 12
  /-- Other cells, which win over the usual ones. -/
  cells : List (Nat × Felt) := []

/-- The pointers of a toy. -/
def Toy.range (t : Toy) : OsRange :=
  ⟨t.base, t.stop, 10, t.returned, t.split, nth t.before, nth t.after, fun i => if i = 0 then 11 else t.second⟩

/-- The memory of a toy: what the OS asserts, if `cells` does not say something else. -/
def Toy.memory (t : Toy) : Memory := paint (t.cells ++ [(10, t.returned - t.split),
  (11, nth t.after 0 - nth t.before 0), (t.second, nth t.after 1 - nth t.before 1)] ++
  frames (nth t.before) (nth t.after) 0)

/-- With the honest pointers all conditions hold. -/
def honest : Toy := { stop := 16, before := [13, 14, 16], after := [14, 16] }

theorem honest_chain : OsChain honest.memory 2 toyCall honest.range := by
  rw [osChain_iff]
  intro x
  rw [← rangeB_iff]
  revert x
  suffices h : (RangeRule.all.all fun x => rangeB honest.memory 2 toyCall honest.range x) = true from
    fun x => List.all_eq_true.mp h x x.mem_all
  decide +kernel

/-- The toys in which one condition fails, for the conditions that small numbers can break. -/
def broken : RangeRule → Toy
  -- A cell of the first call is not range-checked.
  | .wholeValues => { honest with cells := [(13, Felt.ofNat' (2 ^ 128))] }
  -- The checked segment starts one cell later, so the length in cell 10 is free: the pointer goes back to 12.
  | .o1Received => { base := 11, stop := 12, before := [13, 14, 12], after := [14, 12] }
  -- The checked segment ends before the pointer that the OS returns.
  | .o1Returned => { honest with stop := 13, returned := 16, cells := [(13, Felt.ofNat' (2 ^ 128))] }
  -- The OS returns a pointer below the base, and nothing is checked.
  | .o1Order => { stop := 9, before := [13, 14, 9], after := [14, 9] }
  -- The first callee returned 12 in its cell, and the OS looked at another one.
  | .o2Cells => { honest with cells := [(505, 12)] }
  -- The second call goes back by one, and the OS does not compare the advance with its cell.
  | .o3Checked => { stop := 14, before := [13, 15, 14], after := [15, 14], cells := [(12, 0)] }
  -- The first call starts outside the segment.
  | .o4First => { stop := 16, before := [5, 6, 16], after := [6, 16], cells := [(5, Felt.ofNat' (2 ^ 128))] }
  -- The second call starts outside the segment.
  | .o4Next => { stop := 16, before := [13, 2, 16], after := [14, 16], cells := [(2, Felt.ofNat' (2 ^ 128))] }
  -- The OS returns another pointer than that of the last call.
  | .o4Last => { stop := 13, before := [13, 14, 16], after := [14, 16], cells := [(13, Felt.ofNat' (2 ^ 128))] }
  -- The part of the contracts starts 100 cells before the address zero.
  | .o5Forward => { stop := 16, split := -100, before := [-100, -99, 16], after := [-99, 16] }
  -- The second advance, minus one, is in a cell that nobody checked.
  | .o5Cells => { stop := 14, before := [13, 15, 14], after := [15, 14], second := 400 }
  -- The OS returns the base, and nothing is checked.
  | .o6Moved => { stop := 10, before := [13, 14, 10], after := [14, 10] }
  -- The OS does not compare the first cell, and the pointer goes back over the cell of the second advance.
  | .o6First => { stop := 12, before := [13, 14, 12], after := [14, 12], cells := [(10, 0)] }
  | .wholeAddress | .calls => honest

/-- The call with the bad segment. -/
def victim : RangeRule → Nat
  | .o1Received | .o1Order | .o3Checked | .o4Next | .o5Cells | .o6Moved | .o6First => 1
  | _ => 0

theorem broken_control {x : RangeRule} (a : x ≠ .wholeAddress) (b : x ≠ .calls) :
    RangeControl x (broken x).memory 2 toyCall (broken x).range := by
  refine rangeControl (victim x) ?_
  cases x
  case wholeAddress => exact absurd rfl a
  case calls => exact absurd rfl b
  all_goals decide +kernel

/-- A segment that ends above `2^64`: one call uses `2^64` cells. All of them are small. -/
def long : Toy :=
  let far : Felt := Felt.ofNat' (13 + 2 ^ 64)
  { stop := far, before := [13, far, far], after := [far, far] }

theorem long_control : RangeControl .wholeAddress long.memory 1 toyCall long.range := by
  constructor
  · intro y
    by_cases same : y = .wholeValues
    · subst same
      refine ⟨fun _ => by decide, fun _ a _ _ v at_ => ?_⟩
      exact paint_small (by decide) (by decide +kernel) a at_
    · rw [← rangeB_iff]
      revert same
      cases y <;> intro same <;> first | exact absurd rfl same | decide +kernel
  · intro h
    obtain ⟨P, hP, _, good⟩ := h 0 Nat.one_pos _ rfl
    have := (good (Felt.ofNat' (13 + 2 ^ 64)) (by decide +kernel)).bound
    exact absurd this (by decide +kernel)

/-! ### More calls than a run can have -/

/-- So many advances of `2^127` go round the prime once, all but one cell. -/
def around : Nat := 2 ^ 124 + 17 * 2 ^ 65

/-- The pointer goes round the field, and the last call moves it to 16. -/
def roundRange : OsRange where
  base := 10
  stop := 16
  received := 10
  returned := 16
  split := 13
  before i := if i ≤ around then 13 + Felt.ofNat' (i * 2 ^ 127) else 16
  after i := if i < around then 13 + Felt.ofNat' ((i + 1) * 2 ^ 127) else 16
  cell i := if i < around then 11 else 12

/-- Only the first call has the builtin. The others are calls of classes without it. -/
def roundCall (i : Nat) : OsCall := if i = 0 then toyCall 0 else ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, none, fun _ => none⟩

/-- Its memory. Two cells hold all advances. -/
def roundMemory : Memory :=
  paint [(10, 3), (11, Felt.ofNat' (2 ^ 127)), (12, 4), (500, 13), (505, Felt.ofNat' (13 + 2 ^ 127))]

private theorem around_ne (i : Nat) : ¬ (i + 1 ≤ around ∧ ¬ i < around) := by omega

theorem round_control : RangeControl .calls roundMemory (around + 1) roundCall roundRange := by
  constructor
  · intro y
    cases y
    case o2Cells =>
      refine ⟨fun _ => by decide, fun _ i _ c port => ?_⟩
      by_cases zero : i = 0
      · subst zero
        cases port
        decide +kernel
      · simp [roundCall, zero] at port
    case o3Checked =>
      refine ⟨fun _ => by decide, fun _ i lt => ?_⟩
      by_cases more : i < around
      · have e : roundRange.after i - roundRange.before i = Felt.ofNat' (2 ^ 127) := by
          simp only [roundRange, more, ite_true, Nat.le_of_lt more, Nat.add_mul, Nat.one_mul]
          rw [show Felt.ofNat' (i * 2 ^ 127 + 2 ^ 127) = Felt.ofNat' (i * 2 ^ 127) + Felt.ofNat' (2 ^ 127) from
            Fin.ext (by simp only [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, Nat.mod_add_mod])]
          grind
        rw [e]
        simp only [roundRange, more, ite_true]
        decide +kernel
      · obtain rfl : i = around := by omega
        decide +kernel
    case o4Next =>
      refine ⟨fun _ => by decide, fun _ i lt => ?_⟩
      by_cases more : i < around
      · simp only [roundRange, more, ite_true, Nat.succ_le_of_lt more]
      · obtain rfl : i = around := by omega
        decide +kernel
    case o5Cells =>
      refine ⟨fun _ => by decide, fun _ i _ => ?_⟩
      by_cases more : i < around <;> simp only [roundRange, more, ite_true, ite_false] <;> decide +kernel
    all_goals
      rw [← rangeB_iff]
      decide +kernel
  · intro h
    obtain ⟨P, hP, _, good⟩ := h 0 (Nat.succ_pos _) _ rfl
    have := (good (Felt.ofNat' (13 + 2 ^ 127)) (by decide +kernel)).bound
    exact absurd this (by decide +kernel)

/-- **No condition on the range-check segment can be dropped.** For each one there is a memory and a chain in
which it is the only one that fails, and the claim about some call is false. -/
theorem range_needed (x : RangeRule) : ∃ m n call r, RangeControl x m n call r := by
  by_cases a : x = .wholeAddress
  · subst a; exact ⟨_, _, _, _, long_control⟩
  by_cases b : x = .calls
  · subst b; exact ⟨_, _, _, _, round_control⟩
  exact ⟨_, _, _, _, broken_control a b⟩

/-! ## The other builtins, computed -/

/-- The builtins whose results a contract can use: all but those of circuits. -/
def plain : List Trust.Kind := [.pedersen, .poseidon, .bitwise, .ecOp, .rc96]

private theorem cells_of_read {H : HairyCairoSpec.Sierra.Heap} : ∀ {n a : Nat} {xs : List Felt},
    (List.range n).mapM (fun k => H (a + k)) = some xs → xs.length = n ∧ H.Cells a xs
  | 0, _, _, h => by cases h; exact ⟨rfl, trivial⟩
  | n + 1, a, xs, h => by
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map] at h
    have index : ((fun k => H (a + k)) ∘ Nat.succ) = fun k => H (a + 1 + k) := by
      funext k
      exact congrArg H (by simp only [Nat.succ_eq_add_one]; omega)
    simp only [index, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    obtain ⟨len, rest⟩ := cells_of_read hys
    exact ⟨by simp [len], hx, rest⟩

private theorem plus_zero (p : Felt) : p = p + Felt.ofInt (0 : Nat) := by
  rw [Felt.ofInt_natCast]
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt p.isLt]

theorem instanceOk_complete {F : AirFns} {K : Trust.Kind} {H : HairyCairoSpec.Sierra.Heap} {p : Felt} (is : K ∈ plain)
    (h : K.Instance F H p) : instanceOk F K H p = true := by
  have go : ∀ (op : HairyCairoSpec.Sierra.Builtin) (f : List Felt → List Felt), op.Contract H p f →
      (match (List.range op.inputs).mapM (fun k => H (p.val + k)),
        (List.range op.outputs).mapM (fun k => H (p.val + op.inputs + k)) with
      | some xs, some ys => ys == f xs
      | _, _ => true) = true := by
    intro op f ok
    split
    · rename_i xs ys hx hy
      obtain ⟨lx, cx⟩ := cells_of_read hx
      obtain ⟨ly, cy⟩ := cells_of_read hy
      rw [beq_iff_eq]
      exact ok xs ys ⟨lx, ly, p, 0, by cases op <;> decide, plus_zero p, cx, cy⟩
    · rfl
  cases K
  case pedersen => exact go _ _ h
  case poseidon => exact go _ _ h
  case bitwise => exact go _ _ h
  case ecOp => exact go _ _ h
  case rc96 =>
    simp only [instanceOk]
    cases e : H p.val with
    | none => rfl
    | some x => simpa using h x ⟨p, 0, by decide, plus_zero p, e⟩
  all_goals exact absurd is (by decide)

theorem servedOk_complete {F : AirFns} {K : Trust.Kind} {H : HairyCairoSpec.Sierra.Heap} {start stop : Felt}
    (is : K ∈ plain) (h : Served F K H start stop) : servedOk F K H start stop = true := by
  unfold servedOk
  by_cases whole : (stop - start).val % K.width = 0
  · simp only [whole, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.mem_range]
    have e : (stop - start).val / K.width * K.width = (stop - start).val :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)
    intro j lt
    refine instanceOk_complete is (h _ (by rw [e]; exact (stop - start).isLt) ?_ j lt)
    rw [Chain, e, show Felt.ofNat' (stop - start).val = stop - start from
      Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (stop - start).isLt])]
    grind
  · simp [whole]

/-- `SegmentRule.Holds`, computed. -/
def segmentB (F : AirFns) (K : Trust.Kind) (m : Memory) (n : Nat) (call : Nat → OsCall) (r : OsRange) (s : OsSegment) :
    SegmentRule → Bool
  | .baseAddress => s.base.val < 2 ^ 64
  | .whole => (List.range ((s.stop.val - s.base.val) / K.width)).all fun j => instanceOk F K m (Chain K.width s.base j)
  | .o1Received => s.received = s.base
  | .o1Returned => s.returned = s.stop
  | .o2Cells => (List.range n).all fun i => ((call i).segment K).all fun c =>
      c.given.read m (call i).start == some (s.before i) && c.back.read m (call i).stop == some (s.after i)
  | .o3Counted => (List.range n).all fun i => match m (s.cell i) with
      | some c => s.after i - s.before i == c * Felt.ofNat' K.width
      | none => false
  | .o4First => s.before 0 = s.received + Felt.ofNat' (s.own 0 * K.width)
  | .o4Next => (List.range n).all fun i => s.before (i + 1) == s.after i + Felt.ofNat' (s.own (i + 1) * K.width)
  | .o4Last => s.returned = s.before n
  | .o4Short => (List.range (n + 1)).all fun i => s.own i < 2 ^ 64
  | .o5Cells => (List.range n).all fun i => r.received.val ≤ s.cell i && s.cell i < r.split.val

theorem segmentB_iff {F : AirFns} {K : Trust.Kind} {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange}
    {s : OsSegment} (is : K ∈ plain) (field : FieldMemory m) (x : SegmentRule) :
    segmentB F K m n call r s x = true ↔ SegmentRule.Holds F K m n call r s x := by
  cases x <;> simp only [segmentB, SegmentRule.Holds, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.and_eq_true, Nat.lt_succ_iff]
  case whole =>
    have wide := (OsSegmentChain.Kind.width_le K).1
    constructor
    · intro h c le j lt
      exact instanceOk_sound field (h j (Nat.lt_of_lt_of_le lt ((Nat.le_div_iff_mul_le wide).mpr (by omega))))
    · intro h j lt
      have := Nat.div_mul_le_self (s.stop.val - s.base.val) K.width
      by_cases le : s.base.val ≤ s.stop.val
      · exact instanceOk_complete is (h _ (by omega) j lt)
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div] at lt
        omega
  case o2Cells =>
    exact forall_congr' fun i => imp_congr_right fun _ => all_ports fun c => by simp
  case o3Counted =>
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    cases m (s.cell i) <;> simp

/-- Call `i` shows a bad segment. -/
def segmentBad (F : AirFns) (K : Trust.Kind) (m : Memory) (call : Nat → OsCall) (i : Nat) : Bool :=
  match (call i).segment K with
  | some c => match c.given.read m (call i).start, c.back.read m (call i).stop with
    | some P, some Q => !servedOk F K m P Q
    | _, _ => false
  | none => false

theorem segmentBad_sound {F : AirFns} {K : Trust.Kind} {m : Memory} {n i : Nat} {call : Nat → OsCall} (is : K ∈ plain)
    (lt : i < n) (bad : segmentBad F K m call i = true) : ¬ SegmentGood F K m n call := by
  intro h
  unfold segmentBad at bad
  split at bad
  · rename_i c port
    split at bad
    · rename_i P Q hP hQ
      rw [servedOk_complete is (h i lt c port P Q hP hQ)] at bad
      cases bad
    · cases bad
  · cases bad

/-! ## The other builtins: every condition is needed -/

/-- Functions that give zeros, so that cells with zeros are good instances. -/
def zeros : AirFns := ⟨fun _ => [0], fun _ => [0, 0, 0], fun _ => [0, 0]⟩

/-- The pointer of instance `j` of a segment from 1000. -/
def spot (K : Trust.Kind) (j : Nat) : Felt := Felt.ofNat' (1000 + j * K.width)

/-- One wrong cell: the last of the instance at `a`. It is no hash, no bit result and not below `2^96`. -/
def wrong (K : Trust.Kind) (a : Nat) : List (Nat × Felt) := [(a + K.width - 1, Felt.ofNat' (2 ^ 96))]

/-- The segment of one more builtin in two calls. The cells 13 and `second` hold the numbers of instances. -/
structure Side where
  /-- Base of the proof system. -/
  base : Felt := 1000
  /-- The stop pointer. -/
  stop : Felt
  /-- What the OS receives. -/
  received : Felt := base
  /-- What the OS returns. -/
  returned : Felt := stop
  /-- Pointers before the calls and at the end. -/
  before : List Felt
  /-- Pointers after the calls. -/
  after : List Felt
  /-- Instances that the OS uses itself. -/
  own : List Nat := [1, 1, 1]
  /-- The two numbers of instances. -/
  counts : Felt × Felt := (1, 1)
  /-- The address of the second number. -/
  second : Nat := 14
  /-- Other cells, which win over the usual ones. -/
  cells : List (Nat × Felt) := []

/-- The pointers of a side. -/
def Side.segment (d : Side) : OsSegment :=
  ⟨d.base, d.stop, d.received, d.returned, nth d.before, nth d.after, fun i => if i = 0 then 13 else d.second, fun i => d.own.getD i 0⟩

/-- Range checks next to it. The part of the contracts starts at 15. -/
def beside : Toy := { stop := 18, split := 15, before := [15, 16, 18], after := [16, 18] }

/-- The memory of both. -/
def Side.memory (d : Side) (t : Toy := beside) : Memory := paint (d.cells ++ [(13, d.counts.1), (d.second, d.counts.2)] ++
  frames (nth d.before) (nth d.after) 1 ++ t.cells ++ [(10, t.returned - t.split),
  (11, nth t.after 0 - nth t.before 0), (12, nth t.after 1 - nth t.before 1)] ++ frames (nth t.before) (nth t.after) 0)

/-- Honest pointers: the OS uses the instances 0, 2 and 4 and the calls the instances 1 and 3. -/
def fair (K : Trust.Kind) : Side :=
  { stop := spot K 5, before := [spot K 1, spot K 3, spot K 5], after := [spot K 2, spot K 4] }

/-- The sides in which one condition fails. -/
def spoiled (K : Trust.Kind) : SegmentRule → Side
  -- The base is just below the prime, so the pointers pass zero, and the proof system says nothing.
  | .baseAddress =>
    let far (j : Nat) : Felt := Felt.ofNat' (j * K.width)
    { base := - Felt.ofNat' K.width, stop := far 103, before := [far 99, far 101, far 103], after := [far 100, far 102],
      own := [100, 1, 1], cells := wrong K (99 * K.width) }
  -- An instance in the segment is wrong.
  | .whole => { fair K with cells := wrong K (1000 + K.width) }
  -- The checked segment is elsewhere.
  | .o1Received => { fair K with base := 5000, received := 1000, cells := wrong K (1000 + K.width) }
  -- The checked segment ends before the pointer that the OS returns.
  | .o1Returned => { fair K with stop := 1000, returned := spot K 5, cells := wrong K (1000 + K.width) }
  -- The first callee returned another pointer than the one that the OS looked at.
  | .o2Cells => { fair K with cells := (506, spot K 50) :: wrong K (1000 + 30 * K.width) }
  -- The first call goes far, the second goes back, and the OS does not compare the advance with its cell.
  | .o3Counted => { stop := spot K 5, before := [spot K 1, spot K 51, spot K 5], after := [spot K 50, spot K 4],
                    counts := (49, 0), cells := wrong K (1000 + 30 * K.width) }
  -- The first call starts outside the segment.
  | .o4First =>
    let low (j : Nat) : Felt := Felt.ofNat' (700 + j * K.width)
    { stop := low 4, before := [low 0, low 2, low 4], after := [low 1, low 3], cells := wrong K 700 }
  -- The second call starts outside the segment.
  | .o4Next =>
    let low (j : Nat) : Felt := Felt.ofNat' (700 + j * K.width)
    { stop := low 2, before := [spot K 1, low 0, low 2], after := [spot K 2, low 1], cells := wrong K 700 }
  -- The OS returns another pointer than the last one.
  | .o4Last => { fair K with stop := 1000, returned := 1000, cells := wrong K (1000 + K.width) }
  -- The OS uses so many instances that the pointer goes round the field, back to the base.
  | .o4Short => { stop := 1000, before := [spot K 1, spot K 3, 1000], after := [spot K 2, spot K 4],
                  own := [1, 1, PRIME - 4], cells := wrong K (1000 + K.width) }
  -- The number of the second call is negative, in a cell that nobody checked.
  | .o5Cells => { stop := spot K 5, before := [spot K 1, spot K 51, spot K 5], after := [spot K 50, spot K 4],
                  counts := (49, -47), second := 400, cells := wrong K (1000 + 30 * K.width) }

/-- The call with the bad segment. -/
def target : SegmentRule → Nat
  | .o4Next => 1
  | _ => 0

/-- All conditions on the range checks hold, only the condition `x` on this segment fails, and some call has a bad
segment. -/
def SegmentControl (K : Trust.Kind) (x : SegmentRule) (m : Memory) (r : OsRange) (s : OsSegment) : Prop :=
  OsChain m 2 toyCall r ∧ (∀ y, SegmentRule.Holds zeros K m 2 toyCall r s y ↔ y ≠ x) ∧ ¬ SegmentGood zeros K m 2 toyCall

theorem segmentControl {K : Trust.Kind} {x : SegmentRule} {d : Side} (i : Nat) (is : K ∈ plain)
    (h : (RangeRule.all.all fun y => rangeB d.memory 2 toyCall beside.range y) = true ∧
      (SegmentRule.all.all fun y => segmentB zeros K d.memory 2 toyCall beside.range d.segment y == (y != x)) = true ∧
      i < 2 ∧ segmentBad zeros K d.memory toyCall i = true) :
    SegmentControl K x d.memory beside.range d.segment := by
  refine ⟨osChain_iff.mpr fun y => rangeB_iff y |>.mp (List.all_eq_true.mp h.1 y y.mem_all), fun y => ?_,
    segmentBad_sound is h.2.2.1 h.2.2.2⟩
  have := List.all_eq_true.mp h.2.1 y y.mem_all
  rw [beq_iff_eq] at this
  rw [← segmentB_iff (m := d.memory) is (paint_field _), this]
  simp

/-- **No condition on another segment can be dropped**, for each of the five builtins. The conditions on the range
checks all hold. -/
theorem segment_needed (K : Trust.Kind) (is : K ∈ plain) (x : SegmentRule) : ∃ m r s, SegmentControl K x m r s := by
  have h : ∀ K ∈ plain, ∀ x ∈ SegmentRule.all, let m := (spoiled K x).memory
      (RangeRule.all.all fun y => rangeB m 2 toyCall beside.range y) = true ∧
      (SegmentRule.all.all fun y => segmentB zeros K m 2 toyCall beside.range (spoiled K x).segment y == (y != x)) = true ∧
      target x < 2 ∧ segmentBad zeros K m toyCall (target x) = true := by decide +kernel
  exact ⟨_, _, _, segmentControl (target x) is (h K is x x.mem_all)⟩

/-- **Alignment is part of the condition O3.** The first call moves the pointer forward by one cell, which is no
whole instance. Then the second call uses cells that lie across two instances, and nothing checks them as one. This
cannot happen to a segment with instances of one cell. -/
theorem segment_misaligned (K : Trust.Kind) (is : K ∈ [Trust.Kind.pedersen, .poseidon, .bitwise, .ecOp]) :
    ∃ m r s, SegmentControl K .o3Counted m r s ∧ (s.after 0).val = (s.before 0).val + 1 := by
  let off (j : Nat) : Felt := Felt.ofNat' (1001 + j * K.width)
  let bits : List (Nat × Felt) := if K = .bitwise then [(1000 + 3 * K.width + 3, 5), (1000 + 3 * K.width + 4, 5)] else []
  let d : Side := { stop := off 4, before := [spot K 1, off 2, off 4], after := [off 1, off 3],
                    cells := (1000 + 3 * K.width, 5) :: bits }
  refine ⟨_, _, _, segmentControl (d := d) 1 ?_ ?_, ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is <;>
    rcases is with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **A segment of hashes needs the conditions on the range checks.** Here all conditions on the segment hold, but
the OS did not compare the first range-check cell (O6). The number of instances of the second call is negative, and
the first call has a bad segment. -/
theorem segment_needs_range (K : Trust.Kind) (is : K ∈ plain) : ∃ m r s,
    (∀ y, RangeRule.Holds m 2 toyCall r y ↔ y ≠ .o6First) ∧ OsSegmentChain zeros K m 2 toyCall r s ∧
      ¬ SegmentGood zeros K m 2 toyCall := by
  let t : Toy := { stop := 12, split := 15, before := [15, 16, 12], after := [16, 12], cells := [(10, 0)] }
  let d (K : Trust.Kind) : Side := { spoiled K .o5Cells with second := 14 }
  have h : ∀ K ∈ plain, (RangeRule.all.all fun y => rangeB ((d K).memory t) 2 toyCall t.range y == (y != .o6First)) = true ∧
      (SegmentRule.all.all fun y => segmentB zeros K ((d K).memory t) 2 toyCall t.range (d K).segment y) = true ∧
      segmentBad zeros K ((d K).memory t) toyCall 0 = true := by decide +kernel
  obtain ⟨range, segment, bad⟩ := h K is
  refine ⟨(d K).memory t, t.range, (d K).segment, fun y => ?_, osSegmentChain_iff.mpr fun y => ?_,
    segmentBad_sound is (by decide) bad⟩
  · have := List.all_eq_true.mp range y y.mem_all
    rw [beq_iff_eq] at this
    rw [← rangeB_iff, this]
    simp
  · exact (segmentB_iff is (paint_field _) y).mp (List.all_eq_true.mp segment y y.mem_all)

/-! ## A chain that meets all conditions -/

/-- Types with six builtins. -/
def blockTypes : Sierra :=
  let base := ClassControls.typesWith (ClassControls.userType [9] none)
  let types := base.types ++ [(14, ⟨"Bitwise", []⟩), (15, ⟨"EcOp", []⟩), (16, ⟨"Poseidon", []⟩), (17, ⟨"RangeCheck96", []⟩)]
  { base with
    types := types
    sizes := HairyCairoSpec.Sierra.typeSizes (types.map fun (id, d) => ⟨id, d.generic, d.args.map typeArgOf⟩) }

/-- An entry point with these builtins, in the order of the OS. -/
def blockEntry : SFunc := ClassControls.entry [12, 10, 14, 15, 16, 17] 5 9

/-- It has the signature of an entry point. -/
theorem block_signed : signed blockTypes blockEntry [9] = true := by decide +kernel

/-- Registers at the start of call `i`. -/
def blockStart (i : Nat) : Registers := ⟨0, 512 + 40 * i, 512 + 40 * i⟩

/-- Registers at the end of call `i`. -/
def blockStop (i : Nat) : Registers := ⟨0, 531 + 40 * i, 512 + 40 * i⟩

/-- Two calls of the entry point. -/
def blockCall (i : Nat) : OsCall := callOf blockTypes blockEntry (blockStart i) (blockStop i)

/-- A hash and a permutation that are known at one point, and zeros elsewhere. -/
def someFns : AirFns := ⟨fun x => if x = [3, 4] then [77] else [0], fun x => if x = [1, 2, 3] then [4, 5, 6] else [0, 0, 0],
  fun _ => [0, 0]⟩

/-- The range checks: cell 10 for the OS itself, twelve cells for its checks of advances, then one cell for the first
call and two for the second. -/
def blockRange : OsRange where
  base := 10
  stop := 26
  received := 10
  returned := 26
  split := 23
  before := nth [23, 24, 26]
  after := nth [24, 26]
  cell i := 11 + i

/-- The position of a builtin in the example. -/
def rank : Trust.Kind → Nat
  | .pedersen => 0
  | .poseidon => 1
  | .bitwise => 2
  | .ecOp => 3
  | _ => 4

/-- The pointer of instance `j`. -/
def blockSpot (K : Trust.Kind) (j : Nat) : Felt := Felt.ofNat' (1000 + 100 * rank K + j * K.width)

/-- The other segments: one instance for the OS, one for the first call, two for the second, one for the OS. -/
def blockSegment (K : Trust.Kind) : OsSegment where
  base := blockSpot K 0
  stop := blockSpot K 5
  received := blockSpot K 0
  returned := blockSpot K 5
  before := nth [blockSpot K 1, blockSpot K 2, blockSpot K 5]
  after := nth [blockSpot K 2, blockSpot K 4]
  cell i := 13 + 2 * rank K + i
  own i := [1, 0, 1].getD i 0

/-- The builtin pointers that call `i` gets, in the order of the signature. -/
def blockGiven (i : Nat) : List Felt := [(blockSegment .pedersen).before i, blockRange.before i,
  (blockSegment .bitwise).before i, (blockSegment .ecOp).before i, (blockSegment .poseidon).before i, (blockSegment .rc96).before i]

/-- The builtin pointers that call `i` returns. -/
def blockBack (i : Nat) : List Felt := [(blockSegment .pedersen).after i, blockRange.after i,
  (blockSegment .bitwise).after i, (blockSegment .ecOp).after i, (blockSegment .poseidon).after i, (blockSegment .rc96).after i]

/-- The memory of the run: the first cell of the OS, the advances, some records and the two frames. -/
def blockMemory : Memory := paint (
  [(10, 3), (11, 1), (12, 2), (23, 7), (24, Felt.ofNat' (2 ^ 128 - 1)), (25, 9)] ++
  plain.flatMap (fun K => [(13 + 2 * rank K, 1), (14 + 2 * rank K, 2)]) ++
  -- One Pedersen record, one of Poseidon, one of bit operations and one range check of 96 bits.
  [(1003, 3), (1004, 4), (1005, 77), (1106, 1), (1107, 2), (1108, 3), (1109, 4), (1110, 5), (1111, 6),
   (1210, 12), (1211, 10), (1212, 8), (1213, 6), (1214, 14), (1401, Felt.ofNat' (2 ^ 96 - 1))] ++
  (List.range 2).flatMap fun i => (blockGiven i).zipIdx.map (fun x => (500 + 40 * i + x.2, x.1)) ++
    (blockBack i).zipIdx.map (fun x => (520 + 40 * i + x.2, x.1)))

/-- **All conditions on the range checks hold together**, for two calls. -/
theorem block_chain : OsChain blockMemory 2 blockCall blockRange := by
  have h : (RangeRule.all.all fun x => rangeB blockMemory 2 blockCall blockRange x) = true := by decide +kernel
  exact osChain_iff.mpr fun x => (rangeB_iff x).mp (List.all_eq_true.mp h x x.mem_all)

/-- **All conditions on the five other segments hold**, in the same memory and for the same calls. -/
theorem block_segments {K : Trust.Kind} (is : K ∈ plain) :
    OsSegmentChain someFns K blockMemory 2 blockCall blockRange (blockSegment K) := by
  have h : ∀ K ∈ plain, ∀ x ∈ SegmentRule.all,
      segmentB someFns K blockMemory 2 blockCall blockRange (blockSegment K) x = true := by decide +kernel
  exact osSegmentChain_iff.mpr fun x => (segmentB_iff is (paint_field _) x).mp (h K is x x.mem_all)

/-- The calls do use the builtins: each call takes and returns the six pointers. -/
theorem block_ports : (List.range 2).all (fun i => (blockCall i).range.isSome &&
    plain.all fun K => ((blockCall i).segment K).isSome) = true := by decide +kernel

/-- The entry point takes only builtins of `plain`. -/
theorem block_takes {K : Trust.Kind} (h : Takes blockTypes blockEntry K) : K ∈ plain := by
  cases K
  case addMod => exact absurd h.1 (by decide +kernel)
  case mulMod => exact absurd h.1 (by decide +kernel)
  all_goals decide

private theorem block_sizes : blockTypes.sizesOf (blockEntry.params.map Prod.snd) = .ok [1, 1, 1, 1, 1, 1, 1, 1, 2] := by
  have h : (blockTypes.sizesOf (blockEntry.params.map Prod.snd)).toOption = some [1, 1, 1, 1, 1, 1, 1, 1, 2] := by
    decide +kernel
  cases e : blockTypes.sizesOf (blockEntry.params.map Prod.snd) with
  | error _ => rw [e] at h; cases h
  | ok ws => rw [e] at h; cases h; rfl

/-- **The builtin premises of the class theorem hold for both calls**, by the theorems about chains. -/
theorem block_rules {i : Nat} (lt : i < 2) :
    RcAir blockTypes blockEntry blockMemory (blockStart i) (blockStop i) ∧
      BuiltinAir someFns blockTypes blockEntry blockMemory (blockGiven i)
        (((stackRef (Target.widths blockTypes blockEntry).sum).eval blockMemory (blockStop i)).getD []) := by
  refine ⟨rcAir_of_chain block_chain lt rfl, ?_⟩
  refine builtinAir_of_chain (rest := [0, 0, 0, 0]) (ws := [1, 1, 1, 1, 1, 1, 1, 1, 2]) block_chain
    (fun K takes => block_segments (block_takes takes)) lt rfl block_sizes ?_ ?_ ?_
  all_goals
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide +kernel

end HairyCairoChecker.V1.Starknet.OsControls
