import HairyCairoChecker.SierraCasm.OwnershipProvenance
import HairyCairoSpec.Trust.Entry

/-! # Deciding the entry contract on a listed trace

`entryB` decides `EntryContract` for one recorded run. An untrusted proposer
gives each cell a color: 0 for no claim, 1 for a pointer to prior memory outside
the array arguments, `i + 2` for a pointer into array argument `i`, and then one
color per allocation. The check is that every source has its color, that
executed copies, offsets and additions keep it (`colorB`), and that every read
through a colored pointer lands where the color says (`Tint.room`). `Flow` from
a source then stays in one color (`flow_color`), which gives the three
confinement clauses. A wrong coloring can only make the check fail.

A pass says that one run satisfies the contract. It is a test of the premise,
not a proof of it for other runs.
-/

namespace HairyCairoChecker.V1.Entry

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Prov

/-- Everything the check reads about the run besides its trace. -/
structure Tint where
  /-- Where prior memory ends. -/
  reloc : Relocation
  /-- The allocations of the run. -/
  allocs : Array Allocation
  /-- The segments of the array arguments. -/
  lent : Array Segment
  /-- The proposed color of each cell. -/
  color : Nat → Nat

variable {T : Tint} {base len : Nat} {sites : List AllocSite} {m : Memory} {tr : Nat → Registers}
  {n : Nat} {shape : EntryShape}

/-- The cells a pointer of color `c` may read. -/
def Tint.room (T : Tint) (c x : Nat) : Bool :=
  if c = 1 then decide (x < T.reloc.floor) && T.lent.all fun g => !g.has x
  else if h : c - 2 < T.lent.size then T.lent[c - 2].has x
  else (T.allocs[c - 2 - T.lent.size]?).any (·.seg.has x)

/-- **One step keeps the colors.** -/
def colorB (T : Tint) (o : Prov.Operands) : Bool :=
  (o.code.opcode != .assertEq || o.code.res != .op1 || T.color o.dst == T.color o.op1) &&
  (o.code.opcode != .assertEq || o.code.res != .add ||
    if o.code.op1Addr == .imm then T.color o.dst == T.color o.op0
    else (T.color o.op0 == 0 || T.color o.dst == T.color o.op0) &&
      (T.color o.op1 == 0 || T.color o.dst == T.color o.op1)) &&
  (o.code.op1Addr != .op0 || T.color o.op0 == 0 || T.room (T.color o.op0) o.op1)

/-- Every step keeps the colors, and a `call` stores a return address of color 1. -/
def stepsB (T : Tint) (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  (List.range n).all fun k => (operands m (tr k)).all fun o =>
    colorB T o && (o.code.opcode != .call || T.color ((tr k).ap + 1) == 1)

theorem sum_cells {s t : Registers} {ins : Instr} (h : Step m s t) (hl : Loaded m s.pc ins.words)
    (hv : ins.valid = true) {x y z : Nat} (hc : ins.sums s = some (x, y, z)) :
    operands m s = some ⟨ins.repr.1, x, y, z⟩ ∧ ins.repr.1.opcode = .assertEq ∧
      ins.repr.1.res = .add ∧ ins.repr.1.op1Addr ≠ .imm := by
  have ok := Instr.offsetOk_of_valid hv
  rcases ins with ⟨body, inc⟩
  unfold Instr.sums at hc
  split at hc
  case h_1 c c' c'' e =>
    simp only at e; subst e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hc
    obtain ⟨_, hx, _, hy, _, hz, rfl, rfl, rfl⟩ := hc
    obtain ⟨d, a, b, w, ho, hd, ha, _, hb⟩ := operands_of_step h hl
    have h0 := Offset.val_ofInt (ok c.offset (by simp [Instr.rawOffsets]))
    have h1 := Offset.val_ofInt (ok c'.offset (by simp [Instr.rawOffsets, ResOperand.desc]))
    have h2 := Offset.val_ofInt (ok c''.offset (by simp [Instr.rawOffsets, ResOperand.desc]))
    simp only [Instr.repr, mkInstruction, ResOperand.desc, h0, h1] at hd ha
    simp only [CellRef.addr] at hx hy hz
    rw [hx] at hd
    rw [hy] at ha
    cases hd
    cases ha
    have hb : addr (s.base c''.register) c''.offset = some b := by
      simp only [Instr.repr, mkInstruction, ResOperand.desc, op1Address, h2] at hb
      cases hr : c''.register <;> simpa [hr, Register.toOp1Addr, op1AddressOf, Registers.base] using hb
    rw [hz] at hb
    cases hb
    refine ⟨ho, rfl, rfl, ?_⟩
    cases hr : c''.register <;> simp [Instr.repr, mkInstruction, ResOperand.desc, hr, Register.toOp1Addr]
  case h_2 => cases hc

theorem offset_imm {s : Registers} {ins : Instr} {x y : Nat} (hc : ins.offsets s = some (x, y)) :
    ins.repr.1.op1Addr = .imm := by
  rcases ins with ⟨body, inc⟩
  unfold Instr.offsets at hc
  split at hc
  case h_1 c c' k e => simp only at e; subst e; rfl
  case h_2 => cases hc

theorem steps_at (h : stepsB T m tr n = true) {k : Nat} (hk : k < n) {o : Prov.Operands}
    (ho : operands m (tr k) = some o) :
    colorB T o = true ∧ (o.code.opcode ≠ .call ∨ T.color ((tr k).ap + 1) = 1) := by
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa [ho] using this

/-- **A flow stays in one color.** -/
theorem flow_color (tr_ok : Trace m n tr) (h : stepsB T m tr n = true) {s c : Nat}
    (ne : T.color s ≠ 0) (f : Trust.Flow m tr n s c) : T.color c = T.color s := by
  induction f with
  | source => rfl
  | copy e hc _ ih =>
    obtain ⟨a, ho, h1, h2⟩ := copy_cells (tr_ok _ e.1) e.2.1 e.2.2 hc
    have := (steps_at h e.1 ho).1
    simp only [colorB, h1, h2, Bool.and_eq_true] at this
    have := this.1.1
    simp at this
    rw [this, ih]
  | store e hc _ ih =>
    obtain ⟨a, ho, h1, h2⟩ := copy_cells (tr_ok _ e.1) e.2.1 e.2.2 hc
    have := (steps_at h e.1 ho).1
    simp only [colorB, h1, h2, Bool.and_eq_true] at this
    have := this.1.1
    simp at this
    rw [← this, ih]
  | offset e hc _ ih =>
    obtain ⟨a, ho, h1, h2⟩ := offset_cells (tr_ok _ e.1) e.2.1 e.2.2 hc
    have := (steps_at h e.1 ho).1
    simp only [colorB, h1, h2, offset_imm hc, Bool.and_eq_true] at this
    have := this.1.2
    simp at this
    rw [this, ih]
  | back e hc _ ih =>
    obtain ⟨a, ho, h1, h2⟩ := offset_cells (tr_ok _ e.1) e.2.1 e.2.2 hc
    have := (steps_at h e.1 ho).1
    simp only [colorB, h1, h2, offset_imm hc, Bool.and_eq_true] at this
    have := this.1.2
    simp at this
    rw [← this, ih]
  | left e hc _ ih =>
    obtain ⟨ho, h1, h2, h3⟩ := sum_cells (tr_ok _ e.1) e.2.1 e.2.2 hc
    have := (steps_at h e.1 ho).1
    simp only [colorB, h1, h2, Bool.and_eq_true] at this
    have := this.1.2
    simp [h3] at this
    rcases this.1 with z | z
    · exact absurd (ih ▸ z) ne
    · rw [z, ih]
  | right e hc _ ih =>
    obtain ⟨ho, h1, h2, h3⟩ := sum_cells (tr_ok _ e.1) e.2.1 e.2.2 hc
    have := (steps_at h e.1 ho).1
    simp only [colorB, h1, h2, Bool.and_eq_true] at this
    have := this.1.2
    simp [h3] at this
    rcases this.2 with z | z
    · exact absurd (ih ▸ z) ne
    · rw [z, ih]

/-- **Reads through a colored source stay in the room of its color.** -/
theorem reaches (tr_ok : Trace m n tr) (h : stepsB T m tr n = true) {s : Nat} (ne : T.color s ≠ 0) :
    Reaches m tr n s fun c => T.room (T.color s) c = true := by
  intro k ins ex b off thr p c hp f hc
  obtain ⟨d, a, ho, e, ha⟩ := through_cells (tr_ok k ex.1) ex.2.1 ex.2.2 thr hc
  rw [hp] at ha
  cases ha
  have := (steps_at h ex.1 ho).1
  simp only [colorB, e, Bool.and_eq_true] at this
  have := this.2
  have cp := flow_color tr_ok h ne f
  simpa [cp, ne] using this

/-- The cell of a frame reference at the start has this color and a value. -/
def hasColor (T : Tint) (s : Registers) (c : CellRef) (k : Nat) : Bool :=
  (c.addr s).any fun a => T.color a == k

/-- Array argument `i`: its colors, its end and its length. -/
def arrayB (T : Tint) (m : Memory) (s : Registers) (i : Nat) (a : ArrayArg) : Bool :=
  hasColor T s a.start (i + 2) && hasColor T s a.stop (i + 2) &&
    match T.lent[i]?, a.start.read m s, a.stop.read m s with
    | some g, some b, some e => decide (T.reloc.builtinBase ≤ g.base ∧ g.stop ≤ T.reloc.floor) &&
        decide (g.base ≤ b.val ∧ b.val ≤ e.val ∧ e.val ≤ g.stop) && (e.val - b.val) % a.width == 0
    | _, _, _ => false

/-- **The entry contract, decided for one run.** -/
def entryB (T : Tint) (base len : Nat) (sites : List AllocSite) (m : Memory) (tr : Nat → Registers)
    (n : Nat) (shape : EntryShape) : Bool :=
  T.lent.size == shape.arrays.length &&
    decide (T.lent.toList.Pairwise fun a b => Alloc.disjB a b = true) &&
    ((List.range shape.arrays.length).all fun i => (shape.arrays[i]?).any (arrayB T m (tr 0) i)) &&
    (shape.pointers.all fun c => hasColor T (tr 0) c 1 && (c.read m (tr 0)).isSome) &&
    T.color (base + len + 1) == 1 &&
    ((List.range T.allocs.size).all fun i => (T.allocs[i]?).all
      (openOk base sites tr fun c => T.color c == i + 2 + T.lent.size)) &&
    stepsB T m tr n

/-- **The check is sound.** -/
theorem entryB_sound (tr_ok : Trace m n tr) (h : entryB T base len sites m tr n shape = true) :
    EntryContract T.reloc base len sites m tr n T.allocs.toList shape T.lent.toList := by
  simp only [entryB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨count, apart⟩, arrs⟩, ptrs⟩, costs⟩, opens⟩, steps⟩ := h
  have arr : ∀ i, ∀ hi : i < shape.arrays.length, arrayB T m (tr 0) i shape.arrays[i] = true := by
    intro i hi
    simpa [List.getElem?_eq_getElem hi] using arrs i hi
  have own : ∀ i, ∀ hi : i < shape.arrays.length, ∀ hi' : i < T.lent.size, ∃ b e : Felt,
      shape.arrays[i].start.read m (tr 0) = some b ∧ shape.arrays[i].stop.read m (tr 0) = some e ∧
      (T.reloc.builtinBase ≤ T.lent[i].base ∧ T.lent[i].stop ≤ T.reloc.floor) ∧
      (T.lent[i].base ≤ b.val ∧ b.val ≤ e.val ∧ e.val ≤ T.lent[i].stop) ∧
      (e.val - b.val) % shape.arrays[i].width = 0 := by
    intro i hi hi'
    have := arr i hi
    simp only [arrayB, Bool.and_eq_true] at this
    have := this.2
    simp only [Array.getElem?_eq_getElem hi'] at this
    split at this
    · next g b e eg hb he =>
      cases eg
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact ⟨b, e, hb, he, this.1.1, this.1.2, this.2⟩
    · contradiction
  have one : ∀ s, T.color s = 1 →
      Reaches m tr n s fun c => c < T.reloc.floor ∧ ∀ g ∈ T.lent.toList, g.has c = false := by
    intro s hs k ins ex b off thr p c hp f hc
    have := reaches tr_ok steps (by omega) ex thr hp f hc
    simp only [Tint.room, hs, ite_true, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true,
      Bool.not_eq_true'] at this
    refine ⟨this.1, fun g mg => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mg
    exact this.2 i (by simpa using hi)
  refine ⟨by simpa using count, fun g mg => ?_, apart.imp fun e => Alloc.disjB_sound e,
    fun i hi hi' => ?_, fun c mc => ?_, fun i hi hi' s hs => ?_, fun i s o hi => ?_, fun s hs => one s ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mg
    have hi' : i < T.lent.size := by simpa using hi
    obtain ⟨_, _, _, _, p, _⟩ := own i (count ▸ hi') hi'
    simpa using p
  · have hi' : i < T.lent.size := by simpa using hi'
    obtain ⟨b, e, hb, he, _, p, q⟩ := own i hi hi'
    refine ⟨b, e, hb, he, by simpa using p.1, by simpa using p.2.2,
      (e.val - b.val) / shape.arrays[i].width, ?_⟩
    have := Nat.div_add_mod (e.val - b.val) shape.arrays[i].width
    omega
  · have := ptrs c mc
    exact Option.isSome_iff_exists.mp this.2
  · have hi' : i < T.lent.size := by simpa using hi'
    have := arr i hi
    simp only [arrayB, hasColor, Bool.and_eq_true] at this
    have cs : T.color s = i + 2 := by
      rcases hs with e | e
      · simpa [e] using this.1.1
      · simpa [e] using this.1.2
    intro k ins ex b off thr p c hp f hc
    have := reaches tr_ok steps (by omega) ex thr hp f hc
    simpa [Tint.room, cs, hi'] using this
  · have hi' : i < T.allocs.size := by simpa using hi
    have op := opens i hi'
    obtain ⟨_, site, ms, sz, hit, hd⟩ := o
    simp only [Array.getElem?_eq_getElem hi', Option.all_some] at op
    have := List.all_eq_true.mp op site ms
    have cs : T.color s = i + 2 + T.lent.size := by
      have h1 := hit.1
      simp only [Array.getElem_toList] at h1 hd
      simpa [sz, h1, hd] using this
    intro k ins ex b off thr p c hp f hc
    have := reaches tr_ok steps (by omega) ex thr hp f hc
    have ne : ¬(i + 2 + T.lent.size - 2 < T.lent.size) := by omega
    have ne' : i + 2 + T.lent.size ≠ 1 := by omega
    have eq : i + 2 + T.lent.size - 2 - T.lent.size = i := by omega
    simp only [Tint.room, cs, ne, ne', dite_false, ite_false, eq, Array.getElem?_eq_getElem hi',
      Option.any_some] at this
    simpa using this
  · cases hs with
    | argument mc hc =>
      have := (ptrs _ mc).1
      simpa [hasColor, hc] using this
    | costs => exact costs
    | @back k t rel inc ex =>
      obtain ⟨d, a, b, _, ho, _⟩ := operands_of_step (tr_ok k ex.1) ex.2.1
      rcases (steps_at steps ex.1 ho).2 with e | e
      · cases t <;> cases rel <;> exact absurd rfl e
      · exact e

end HairyCairoChecker.V1.Entry
