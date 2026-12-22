import HairyCairoChecker.SierraCasm.Allocator
import HairyCairoSpec.Trust.Provenance

/-! # Deciding segment provenance on a listed trace

`Composed.provenanceB` decides `SegmentProvenance` for a run with one
allocation. `provB` decides it for any number. An untrusted proposer lists,
for each allocation, the cells that may hold a pointer derived from its base
(`taints`). The check is that each list contains the cell the hint wrote, is
closed under every executed copy and immediate offset, and that every read
through a listed cell stays in the allocation's segment. A list may be larger
than `Derived`. That can only make the check fail.
-/

namespace HairyCairoChecker.V1.Prov

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own

/-- The decoded instruction at `s.pc` and the cells of its three operands. -/
structure Operands where
  /-- The decoded word. -/
  code : Instruction
  /-- Destination cell. -/
  dst : Nat
  /-- First operand cell. -/
  op0 : Nat
  /-- Second operand cell. -/
  op1 : Nat

/-- The operand cells of the step at `s`. -/
def operands (m : Memory) (s : Registers) : Option Operands := do
  let w ← m s.pc
  let i ← decode w.val
  let d ← addr (s.base i.dstRegister) i.off0.val
  let a ← addr (s.base i.op0Register) i.off1.val
  let y ← m a
  let b ← op1Address i s y
  pure ⟨i, d, a, b⟩

/-- One step respects one set of cells. -/
def stepOk (T : Nat → Bool) (seg : Segment) (o : Operands) : Bool :=
  (o.code.opcode != .assertEq || o.code.res != .op1 || T o.dst == T o.op1) &&
  (o.code.opcode != .assertEq || o.code.res != .add || !T o.op0 || T o.dst) &&
  (o.code.op1Addr != .op0 || !T o.op0 || seg.has o.op1)

/-- The hint's destination is listed, for each site that opens a segment. -/
def openOk (base : Nat) (sites : List AllocSite) (tr : Nat → Registers) (T : Nat → Bool)
    (a : Allocation) : Bool :=
  sites.all fun site => site.size.isSome || (tr a.step).pc != base + site.pc ||
    (site.dst.addr (tr a.step)).all T

/-- **Segment provenance on a listed trace of `n` steps.** -/
def provB (base : Nat) (sites : List AllocSite) (m : Memory) (tr : Nat → Registers) (n : Nat)
    (allocs : List Allocation) (taints : List (List Nat)) : Bool :=
  (List.range allocs.length).all fun i =>
    match allocs[i]?, taints[i]? with
    | some a, some T => openOk base sites tr T.contains a &&
        (List.range n).all fun k => (operands m (tr k)).all (stepOk T.contains a.seg)
    | _, _ => false

variable {m : Memory} {s t : Registers} {ins : Instr}

/-- The operand cells of an executed instruction are those of its fields. -/
theorem operands_of_step (h : Step m s t) (hl : Loaded m s.pc ins.words) :
    ∃ d a b y, operands m s = some ⟨ins.repr.1, d, a, b⟩ ∧
      addr (s.base ins.repr.1.dstRegister) ins.repr.1.off0.val = some d ∧
      addr (s.base ins.repr.1.op0Register) ins.repr.1.off1.val = some a ∧ m a = some y ∧
      op1Address ins.repr.1 s y = some b := by
  cases h with
  | mk fetch dec _ dstAddr op0Addr _ op0Val op1Addr =>
    have := fetch_decode hl fetch dec
    subst this
    exact ⟨_, _, _, _, by simp [operands, fetch, dec, dstAddr, op0Addr, op0Val, op1Addr],
      dstAddr, op0Addr, op0Val, op1Addr⟩

theorem through_cells (h : Step m s t) (hl : Loaded m s.pc ins.words) (hv : ins.valid = true)
    {b : CellRef} {off : Int} (thr : ins.through = some (b, off)) {c : Nat}
    (hc : ins.throughCell m s = some c) : ∃ d a, operands m s = some ⟨ins.repr.1, d, a, c⟩ ∧
      ins.repr.1.op1Addr = .op0 ∧ b.addr s = some a := by
  obtain ⟨d, a, c', y, ho, -, ha, hy, hb⟩ := operands_of_step h hl
  obtain ⟨e, hreg, h1, h2, m1, m2⟩ := Instr.repr_through thr
  have ok := Instr.offsetOk_of_valid hv
  rw [hreg, h1, Offset.val_ofInt (ok _ m1)] at ha
  have hr : b.read m s = some y := by simp [CellRef.read, CellRef.addr, ha, hy]
  rw [Instr.throughCell_some thr hr] at hc
  unfold op1Address op1AddressOf at hb
  rw [e, h2, Offset.val_ofInt (ok _ m2), hc] at hb
  cases hb
  exact ⟨d, a, ho, e, ha⟩

theorem copy_cells (h : Step m s t) (hl : Loaded m s.pc ins.words) (hv : ins.valid = true)
    {x y : Nat} (hc : ins.copies m s = some (x, y)) : ∃ a, operands m s = some ⟨ins.repr.1, x, a, y⟩ ∧
      ins.repr.1.opcode = .assertEq ∧ ins.repr.1.res = .op1 := by
  have ok := Instr.offsetOk_of_valid hv
  rcases ins with ⟨body, inc⟩
  unfold Instr.copies at hc
  split at hc
  case h_1 c c' e =>
    simp only at e; subst e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hc
    obtain ⟨_, hx, _, hy, rfl, rfl⟩ := hc
    obtain ⟨d, a, b, z, ho, hd, _, _, hb⟩ := operands_of_step h hl
    have h0 := Offset.val_ofInt (ok c.offset (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (ok c'.offset (by simp [Instr.rawOffsets, ResOperand.desc]))
    simp only [Instr.repr, mkInstruction, h0] at hd
    simp only [CellRef.addr] at hx hy
    rw [hx] at hd
    cases hd
    have hb : addr (s.base c'.register) c'.offset = some b := by
      simp only [Instr.repr, mkInstruction, ResOperand.desc, op1Address, h2] at hb
      cases hr : c'.register <;> simpa [hr, Register.toOp1Addr, op1AddressOf, Registers.base] using hb
    rw [hy] at hb
    cases hb
    exact ⟨a, ho, rfl, rfl⟩
  case h_2 c b k e =>
    simp only at e; subst e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hc
    obtain ⟨_, hx, _, hy, rfl, rfl⟩ := hc
    obtain ⟨d, a, ho, _, _⟩ := through_cells h hl hv rfl hy
    obtain ⟨d', _, _, _, ho', hd, _⟩ := operands_of_step h hl
    rw [ho] at ho'
    cases ho'
    have h0 := Offset.val_ofInt (ok c.offset (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h0] at hd
    simp only [CellRef.addr] at hx
    rw [hx] at hd
    cases hd
    exact ⟨a, ho, rfl, rfl⟩
  case h_3 => cases hc

theorem offset_cells (h : Step m s t) (hl : Loaded m s.pc ins.words) (hv : ins.valid = true)
    {x y : Nat} (hc : ins.offsets s = some (x, y)) : ∃ b, operands m s = some ⟨ins.repr.1, x, y, b⟩ ∧
      ins.repr.1.opcode = .assertEq ∧ ins.repr.1.res = .add := by
  have ok := Instr.offsetOk_of_valid hv
  rcases ins with ⟨body, inc⟩
  unfold Instr.offsets at hc
  split at hc
  case h_1 c c' k e =>
    simp only at e; subst e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hc
    obtain ⟨_, hx, _, hy, rfl, rfl⟩ := hc
    obtain ⟨d, a, b, z, ho, hd, ha, _, _⟩ := operands_of_step h hl
    have h0 := Offset.val_ofInt (ok c.offset (by simp [Instr.rawOffsets]))
    have h1 := Offset.val_ofInt (ok c'.offset (by simp [Instr.rawOffsets, ResOperand.desc]))
    simp only [Instr.repr, mkInstruction, ResOperand.desc, h0, h1] at hd ha
    simp only [CellRef.addr] at hx hy
    rw [hx] at hd
    rw [hy] at ha
    cases hd
    cases ha
    exact ⟨b, ho, rfl, rfl⟩
  case h_2 => cases hc

/-- **Any closed family of sets proves provenance.** `T i` holds the cell that
allocation `i`'s hint wrote, is closed under the copies and offsets of every
step, and every read through it stays in the segment of `i`. -/
theorem of_closed {base : Nat} {sites : List AllocSite} {tr : Nat → Registers} {n : Nat}
    {allocs : List Allocation} (T : Nat → Nat → Bool) (tr_ok : Trace m n tr)
    (h : ∀ i (hi : i < allocs.length), openOk base sites tr (T i) allocs[i] = true ∧
      ∀ k, k < n → (operands m (tr k)).all (stepOk (T i) allocs[i].seg) = true) :
    SegmentProvenance base sites m tr n allocs := by
  intro k ins ex b off thr i p c hp der hc hi
  obtain ⟨opens, steps⟩ := h i hi
  have at_step : ∀ {j : Nat} {o : Operands}, j < n → operands m (tr j) = some o →
      stepOk (T i) allocs[i].seg o = true := by
    intro j o hj ho
    have := steps j hj
    rwa [ho] at this
  have mem : ∀ {x : Nat}, Derived base sites m tr n allocs i x → T i x = true := by
    intro x d
    induction d with
    | base o =>
      obtain ⟨_, site, ms, sz, hit, hd⟩ := o
      have := List.all_eq_true.mp opens site ms
      simpa [sz, hit.1, hd] using this
    | copy e hcp _ ih =>
      obtain ⟨a, ho, h1, h2⟩ := copy_cells (tr_ok _ e.1) e.2.1 e.2.2 hcp
      have := at_step e.1 ho
      simp only [stepOk, h1, h2, Bool.and_eq_true] at this
      simpa [ih] using this.1.1
    | store e hcp _ ih =>
      obtain ⟨a, ho, h1, h2⟩ := copy_cells (tr_ok _ e.1) e.2.1 e.2.2 hcp
      have := at_step e.1 ho
      simp only [stepOk, h1, h2, Bool.and_eq_true] at this
      simpa [ih] using this.1.1
    | offset e hof _ ih =>
      obtain ⟨a, ho, h1, h2⟩ := offset_cells (tr_ok _ e.1) e.2.1 e.2.2 hof
      have := at_step e.1 ho
      simp only [stepOk, h1, h2, Bool.and_eq_true] at this
      simpa [ih] using this.1.2
  obtain ⟨d, a, ho, e, ha⟩ := through_cells (tr_ok k ex.1) ex.2.1 ex.2.2 thr hc
  rw [hp] at ha
  cases ha
  have := at_step ex.1 ho
  simp only [stepOk, e, Bool.and_eq_true] at this
  simpa [mem der] using this.2

/-- **The check is sound.** -/
theorem provB_sound {base : Nat} {sites : List AllocSite} {tr : Nat → Registers} {n : Nat}
    {allocs : List Allocation} {taints : List (List Nat)} (tr_ok : Trace m n tr)
    (h : provB base sites m tr n allocs taints = true) :
    SegmentProvenance base sites m tr n allocs := by
  refine of_closed (fun i => (taints[i]?.getD []).contains) tr_ok fun i hi => ?_
  have row := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hi] at row
  cases hT : taints[i]? with
  | none => rw [hT] at row; cases row
  | some T =>
    simp only [hT, Bool.and_eq_true, List.all_eq_true, List.mem_range] at row
    exact row

end HairyCairoChecker.V1.Prov
