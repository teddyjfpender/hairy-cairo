import CairoVM.Decode.Stwo
import HairyCairoSpec.Casm.Segmented
import VMAgreement.Steps

/-!
# The typed cells of `Casm.Segmented` are the stores of cairo-vm-lean

`Casm.Segmented` belongs to the main build and does not know cairo-vm-lean. Here are the translations of
addresses, cells, stores and registers. They lose nothing. `dedicated_iff` says that both projects mean the same
sixteen instruction classes.
-/

namespace VMAgreement

open HairyCairoSpec
open CairoVM (Address MemoryView Store Value DecodedInstruction MachineState ExecutionProfile)
open CairoVM.Execution
open CairoVM.Execution.Base (RegistersValid Offset FieldOffset OperandsIn Op1At registerAddress Operands)

/-- An address. -/
def pointer (a : Address) : Casm.Segmented.Pointer := ⟨a.segment, a.offset⟩

/-- The way back. -/
def address (p : Casm.Segmented.Pointer) : Address := ⟨p.segment, p.offset⟩

/-- A cell. -/
def cell : Value → Casm.Segmented.Cell
  | .felt x => .number x
  | .relocatable a => .pointer (pointer a)

/-- The way back. -/
def value : Casm.Segmented.Cell → Value
  | .number x => .felt x
  | .pointer p => .relocatable (address p)

theorem value_cell (v : Value) : value (cell v) = v := by cases v <;> rfl
theorem cell_value (c : Casm.Segmented.Cell) : cell (value c) = c := by cases c <;> rfl

theorem cell_inj {v w : Value} (h : cell v = cell w) : v = w := by
  rw [← value_cell v, h, value_cell]

/-- The cells of a memory. -/
def view (m : MemoryView) : Casm.Segmented.Store := fun p => (m (address p)).map cell

/-- Registers. -/
def state (r : CairoVM.Registers) : Casm.Segmented.State := ⟨pointer r.pc, r.ap, r.fp⟩

/-- The way back. -/
def registers (s : Casm.Segmented.State) : CairoVM.Registers := ⟨address s.pc, s.ap, s.fp⟩

/-- The opcode extensions of a profile. -/
def enabled (p : ExecutionProfile) : Casm.OpcodeExtension → Bool
  | .stone => true
  | .blake2s => p.blake
  | .blake2sFinalize => p.blakeFinalize
  | .qm31 => p.qm31Operation

theorem enabled_instr (p : ExecutionProfile) (i : DecodedInstruction) :
    enabled p (instr i).opcodeExtension = p.supports i.opcodeExtension := by
  cases h : i.opcodeExtension <;> simp only [instr, h] <;> rfl

theorem view_some {m : MemoryView} {a : Address} {v : Value} :
    view m (pointer a) = some (cell v) ↔ m a = some v := by
  change (m a).map cell = _ ↔ _
  cases m a with
  | none => simp
  | some w => simp only [Option.map_some, Option.some.injEq]; exact ⟨cell_inj, congrArg cell⟩

theorem flat_cell (β : Bases) (v : Value) : (cell v).flat β = val β v := by cases v <;> rfl

theorem flat_state (β : Bases) (r : CairoVM.Registers) : (state r).flat β = regs β r := rfl

theorem fits_iff {β : Bases} : Casm.Segmented.Placed β ↔ Fits β :=
  ⟨fun h => ⟨h.positive, h.small⟩, fun h => ⟨h.positive, h.small⟩⟩

theorem covers_iff {β : Bases} {m : MemoryView} {mem : Casm.Memory} :
    Casm.Segmented.Covers β (view m) mem ↔ Covers β m mem := by
  constructor
  · intro h a v e
    rw [← flat_cell]
    exact h (pointer a) (cell v) (view_some.mpr e)
  · intro h p c e
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [flat_cell]
    exact h _ _ hv

/-- **A store for typed cells.** Finitely many 64-bit cells are the cells of a store of cairo-vm-lean. -/
theorem store_exists {m : Casm.Segmented.Store} (real : m.Real) : ∃ st : Store, view st.read = m := by
  obtain ⟨xs, fin⟩ := real
  let model : MemoryView := fun a => (m (pointer a)).map value
  let cells := xs.filterMap fun p => (m p).map fun c => (address p, value c)
  have valid : ∀ c ∈ cells, c.1.Valid64 ∧ c.2.Valid64 ∧ model c.1 = some c.2 := by
    intro c h
    obtain ⟨p, -, h⟩ := List.mem_filterMap.mp h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, one, two⟩ := fin p c' hc
    refine ⟨one, ?_, congrArg (Option.map value) hc⟩
    cases c' with
    | number => trivial
    | pointer => exact two
  obtain ⟨st, written, le⟩ := Store.writeMany_complete (s := Store.empty) (xs := cells) (model := model)
    (fun a v h => by simp at h) valid
  refine ⟨st, funext fun p => ?_⟩
  change (st.read (address p)).map cell = m p
  cases h : m p with
  | none =>
    cases r : st.read (address p) with
    | none => rfl
    | some v =>
      have : (m p).map value = some v := le r
      rw [h] at this
      cases this
  | some c =>
    have : (address p, value c) ∈ cells :=
      List.mem_filterMap.mpr ⟨p, (fin p c h).1, by rw [h]; rfl⟩
    rw [(Store.writeMany_sound written).2 _ this]
    exact congrArg some (cell_value c)

/-! ## Instruction classes -/

private theorem guarded {b : Bool} {α : Type} {f : Unit → Option α} :
    ((guard (b = true) : Option Unit) >>= f).isSome = (b && (f ()).isSome) := by cases b <;> rfl

private theorem bound {p : Prop} [Decidable p] {α : Type} {f : Unit → Option α} :
    ((guard p : Option Unit).bind f).isSome = (decide p && (f ()).isSome) := by
  by_cases h : p <;> simp [guard, h]

private theorem either {c : Prop} [Decidable c] {α : Type} {x y : Option α} :
    (if c then x else y).isSome = (decide c && x.isSome || !decide c && y.isSome) := by
  by_cases h : c <;> simp [h]

private theorem stopped {α β : Type} {f : α → Option β} : ((failure : Option α).bind f).isSome = false := rfl

/-- One opcode at a time, to keep the case splits small. -/
local macro "classes" i:ident h:ident : tactic => `(tactic|
  (unfold Casm.Instruction.dedicated DecodedInstruction.classify
   have o0 : (instr $i:ident).off0.val = ($i:ident).off0 := rfl
   have o1 : (instr $i:ident).off1.val = ($i:ident).off1 := rfl
   have o2 : (instr $i:ident).off2.val = ($i:ident).off2 := rfl
   simp only [o0, o1, o2]
   generalize (($i:ident).off0 == -1) = d1, (($i:ident).off0 == 0) = d0, (($i:ident).off0 == -2) = d2, (($i:ident).off1 == -1) = a1,
     (($i:ident).off1 == 1) = a0, (($i:ident).off2 == 1) = b1, (($i:ident).off2 == -1) = b2
   clear o0 o1 o2
   simp only [$h:ident, instr, DecodedInstruction.res, DecodedInstruction.apUpdate]
   clear $h:ident
   obtain ⟨-, -, -, dr, r0, src, res, pc, ap, op, ext⟩ := $i:ident
   dsimp only
   cases pc <;> cases res <;> simp only [guarded, either] <;>
     first
     | (cases b1 <;> cases src <;> rfl)
     | (cases dr <;> cases r0 <;> cases src <;> cases ap <;>
         simp [bound, beq_eq_decide, bne, stopped, Bool.and_comm, Bool.and_left_comm,
           Bool.and_assoc])))

private theorem nops {i : DecodedInstruction} (h : i.opcodeExtension = .stone ∧ i.opcode = .nop) :
    (instr i).dedicated = i.classify.isSome := by classes i h

private theorem asserts {i : DecodedInstruction} (h : i.opcodeExtension = .stone ∧ i.opcode = .assertEq) :
    (instr i).dedicated = i.classify.isSome := by classes i h

private theorem calls {i : DecodedInstruction} (h : i.opcodeExtension = .stone ∧ i.opcode = .call) :
    (instr i).dedicated = i.classify.isSome := by classes i h

private theorem rets {i : DecodedInstruction} (h : i.opcodeExtension = .stone ∧ i.opcode = .ret) :
    (instr i).dedicated = i.classify.isSome := by classes i h

private theorem blocks {i : DecodedInstruction} (h : i.opcodeExtension = .blake) :
    (instr i).dedicated = i.classify.isSome := by 
  cases o : i.opcode <;> (have h := And.intro h o; classes i h)

private theorem finals {i : DecodedInstruction} (h : i.opcodeExtension = .blakeFinalize) :
    (instr i).dedicated = i.classify.isSome := by 
  cases o : i.opcode <;> (have h := And.intro h o; classes i h)

private theorem packs {i : DecodedInstruction} (h : i.opcodeExtension = .qm31Operation) :
    (instr i).dedicated = i.classify.isSome := by 
  cases o : i.opcode <;> (have h := And.intro h o; classes i h)

/-- **The same sixteen classes.** -/
theorem dedicated_iff (i : DecodedInstruction) : (instr i).dedicated = i.classify.isSome := by
  cases e : i.opcodeExtension
  · cases o : i.opcode
    · exact nops ⟨e, o⟩
    · exact calls ⟨e, o⟩
    · exact rets ⟨e, o⟩
    · exact asserts ⟨e, o⟩
  · exact blocks e
  · exact finals e
  · exact packs e

/-! ## Operands -/

theorem at_iff {m : Store} {a : Address} {k : Int} {v : Value} (valid : a.Valid64) :
    (view m.read).at (pointer a) k = some (cell v) ↔ ∃ b, Offset a k b ∧ m.read b = some v := by
  unfold Casm.Segmented.Store.at Casm.Segmented.Pointer.move
  constructor
  · intro h
    split at h
    · rename_i low
      have read : m.read ⟨a.segment, ((a.offset : Int) + k).toNat⟩ = some v := view_some.mp h
      exact ⟨_, ⟨valid, low, (Store.valid_of_read read).1.2.2, rfl⟩, read⟩
    · cases h
  · rintro ⟨b, ⟨-, low, -, rfl⟩, read⟩
    rw [if_pos (show 0 ≤ ((pointer a).offset : Int) + k from low)]
    exact view_some.mpr read

theorem base_eq (r : CairoVM.Registers) (x : CairoVM.Register) :
    (state r).base (match x with | .ap => .ap | .fp => .fp) = pointer (registerAddress r x) := by
  cases x <;> rfl

theorem base_valid {r : CairoVM.Registers} (valid : RegistersValid r) (x : CairoVM.Register) :
    (registerAddress r x).Valid64 := by
  have one : -(2 ^ 63 : Int) ≤ 1 ∧ (1 : Int) < 2 ^ 63 := by decide
  cases x
  · exact ⟨one.1, one.2, valid.2.1⟩
  · exact ⟨one.1, one.2, valid.2.2⟩

/-- Assigned operands, read by either project. -/
theorem operands_iff {m : Store} {r : CairoVM.Registers} (valid : RegistersValid r) {i : DecodedInstruction}
    (imm : i.op1Addr = .imm → i.off2 = 1) {o : Operands} (stored : o.op0.Valid64) :
    OperandsIn m r i o ↔
      (view m.read).at ((state r).base (instr i).dstRegister) (instr i).off0.val = some (cell o.dst) ∧
      (view m.read).at ((state r).base (instr i).op0Register) (instr i).off1.val = some (cell o.op0) ∧
      ∃ p, (state r).source (cell o.op0) (instr i).op1Addr = some p ∧
        (view m.read).at p (instr i).off2.val = some (cell o.op1) := by
  have third : (∃ p, (state r).source (cell o.op0) (instr i).op1Addr = some p ∧
      (view m.read).at p (instr i).off2.val = some (cell o.op1)) ↔
        ∃ a1, Op1At r i o.op0 a1 ∧ m.read a1 = some o.op1 := by
    have ok (a : Address) (good : a.Valid64) : (∃ p, some (pointer a) = some p ∧
        (view m.read).at p (instr i).off2.val = some (cell o.op1)) ↔
          ∃ a1, Offset a i.off2 a1 ∧ m.read a1 = some o.op1 := by
      rw [← at_iff good]
      constructor
      · rintro ⟨_, ⟨⟩, h⟩; exact h
      · exact fun h => ⟨_, rfl, h⟩
    cases src : i.op1Addr <;> simp only [Op1At, src] <;> simp only [instr, src]
    · cases h : o.op0 with
      | felt => simp [Casm.Segmented.State.source, cell]
      | relocatable a =>
        rw [h] at stored
        refine (ok a stored).trans ?_
        simp
    · refine (ok r.pc valid.1).trans ?_
      simp [imm src]
    · exact ok r.fpAddr (base_valid valid .fp)
    · exact ok r.apAddr (base_valid valid .ap)
  have first : (state r).base (instr i).dstRegister = pointer (registerAddress r i.dstRegister) := base_eq r _
  have second : (state r).base (instr i).op0Register = pointer (registerAddress r i.op0Register) := base_eq r _
  rw [third, first, second, at_iff (base_valid valid _), at_iff (base_valid valid _)]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨a, h1, h3⟩, ⟨b, h2, h4⟩, ⟨c, h5, h6⟩⟩
  · rintro ⟨⟨a, h1, h3⟩, ⟨b, h2, h4⟩, ⟨c, h5, h6⟩⟩
    exact ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩

end VMAgreement
