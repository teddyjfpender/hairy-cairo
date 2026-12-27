import HairyCairoSpec.Casm.Deterministic
import CairoVM.Execution.Dispatch
import VMAgreement.Flat

/-!
# Where the two machine models differ

Each theorem is one difference between a step of `Casm.Step` and one of cairo-vm-lean. The program is at
segment 0, the stack at segment 1, and the layout `[10, 10, 10]` puts the segments at 1, 11 and 21. The
flat memory holds exactly the relocated cells. `OnlyCasm` says that `Casm.Step` has a step and cairo-vm-lean
has none, whatever is written into its unassigned cells.
-/

namespace VMAgreement.Differences

open HairyCairoSpec
open HairyCairoSpec.Casm (encode decode)
open CairoVM (Address Value Store MachineState)
open CairoVM.Execution

/-- Segments of ten cells, from address 1. -/
def β : Bases
  | .ofNat n => 1 + 10 * n
  | .negSucc _ => 0

/-- This is a placement that cairo-vm-lean itself computes. -/
theorem layout : ∃ l, CairoVM.Relocation.Layout.fromSizes [10, 10, 10] = .ok l :=
  ⟨_, rfl⟩

/-- The relocated cells and nothing else. -/
def flat (xs : List (Address × Value)) : Casm.Memory :=
  fun n => (xs.map fun p => (loc β p.1, val β p.2)).lookup n

/-- A field element. -/
abbrev felt (x : HairyCairoSpec.Felt) : Value := .felt x

/-- An address. -/
abbrev ptr (s : Int) (n : Nat) : Value := .relocatable ⟨s, n⟩

/-- A cell of the program. -/
abbrev code (n : Nat) (w : Nat) : Address × Value := (⟨0, n⟩, .felt (Felt.ofNat' w))

/-- A cell of the stack. -/
abbrev stack (n : Nat) (v : Value) : Address × Value := (⟨1, n⟩, v)

/-- `pc` at the start of the program, `ap = fp = 5`. -/
def here : CairoVM.Registers := ⟨⟨0, 0⟩, 5, 5⟩

/-- One ordinary step of `Casm.Step`, as a decidable condition. -/
theorem stone {mem : Casm.Memory} {s t : Casm.Registers} (i : Casm.Instruction) (dst op0 op1 : HairyCairoSpec.Felt)
    (a b c : Nat)
    (h : mem s.pc = some (Felt.ofNat' (encode i)) ∧ decode (encode i) = some i ∧
      i.opcodeExtension = .stone ∧ Casm.addr (s.base i.dstRegister) i.off0.val = some a ∧
      Casm.addr (s.base i.op0Register) i.off1.val = some b ∧ mem a = some dst ∧ mem b = some op0 ∧
      Casm.op1Address i s op0 = some c ∧ mem c = some op1)
    (ok : (i.opcode = .assertEq → Casm.computeRes i.res op0 op1 = some dst) ∧
      (i.opcode = .call → dst = Felt.ofNat' s.fp ∧ op0 = Felt.ofNat' (s.pc + i.size)))
    (next : Casm.nextPc i s ⟨dst, op0, op1, Casm.computeRes i.res op0 op1⟩ = some t.pc ∧
      Casm.nextAp i s ⟨dst, op0, op1, Casm.computeRes i.res op0 op1⟩ = some t.ap ∧
      Casm.nextFp i s ⟨dst, op0, op1, Casm.computeRes i.res op0 op1⟩ = t.fp) :
    Casm.Step mem s t := by
  obtain ⟨fetch, dec, ext, dstAddr, op0Addr, dstVal, op0Val, op1Addr, op1Val⟩ := h
  refine .mk (o := ⟨dst, op0, op1, Casm.computeRes i.res op0 op1⟩) fetch ?_ ?_ dstAddr op0Addr dstVal
    op0Val op1Addr op1Val ?_ ?_ next.1 next.2.1 next.2.2
  · rwa [Felt.val_ofNat', Nat.mod_eq_of_lt (Casm.encode_lt_prime i)]
  · simp [Casm.extensionHolds, ext]
  · simp [Casm.vmRes, ext]
  · unfold Casm.opcodeHolds
    cases op : i.opcode
    · trivial
    · exact ok.1 op
    · exact ok.2 op
    · trivial

/-- `Casm.Step` moves to `t`, and cairo-vm-lean has no step, on the same cells. -/
def OnlyCasm (xs : List (Address × Value)) (r : CairoVM.Registers) (t : Casm.Registers) : Prop :=
  (∃ m : Store, m.read = cells xs) ∧ Casm.Step (flat xs) (regs β r) t ∧ Refuses (cells xs) r

theorem only_casm {xs : List (Address × Value)} {r : CairoVM.Registers} {t : Casm.Registers}
    {e : CairoVM.StepError} (stored : ∀ p ∈ xs, p.1.Valid64 ∧ p.2.Valid64 ∧ xs.lookup p.1 = some p.2)
    (step : Casm.Step (flat xs) (regs β r) t) (stuck : FailsOn xs r e) (known : ∀ a, e ≠ .missingCell a) :
    OnlyCasm xs r t :=
  ⟨store_of xs stored, step, refuses (store_of xs stored) stuck known⟩

/-- `[ap] = [fp - 1]`, the base of the examples. -/
def assign : Casm.Instruction where
  off0 := .ofInt 0
  off1 := .ofInt (-1)
  off2 := .ofInt (-1)
  dstRegister := .ap
  op0Register := .fp
  op1Addr := .fp
  res := .op1
  pcUpdate := .regular
  apUpdate := .regular
  opcode := .assertEq
  opcodeExtension := .stone

/-! ## Both models agree -/

/-- `[ap] = [fp - 1]; ap++` on a pointer. The control for this file: both have the step, with the same
registers. -/
theorem agreed : StepsOn [code 0 (encode { assign with apUpdate := .add1 }), stack 4 (ptr 2 3),
      stack 5 (ptr 2 3)] here ⟨⟨0, 1⟩, 6, 5⟩ ∧
    Casm.Step (flat [code 0 (encode { assign with apUpdate := .add1 }), stack 4 (ptr 2 3),
      stack 5 (ptr 2 3)]) (regs β here) (regs β ⟨⟨0, 1⟩, 6, 5⟩) :=
  ⟨by eval_step, stone { assign with apUpdate := .add1 } 24 24 24 16 15 15 (by decide) (by decide) (by decide)⟩

/-! ## Values have a type in cairo-vm-lean -/

/-- `[ap] = [[fp - 1]]`, where `[fp - 1]` is a number and not an address. -/
theorem felt_pointer : OnlyCasm
    [code 0 (encode { assign with op1Addr := .op0, off2 := .ofInt 0 }), stack 4 (felt 12), stack 1 (felt 7),
      stack 5 (felt 7)]
    here ⟨2, 16, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with op1Addr := .op0, off2 := .ofInt 0 } 7 12 7 16 15 12
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `jmp abs [fp - 1]` to a number. -/
theorem felt_jump : OnlyCasm
    [code 0 (encode { assign with opcode := .nop, pcUpdate := .jump }), stack 4 (felt 3),
      stack 5 (felt 0)]
    here ⟨3, 16, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with opcode := .nop, pcUpdate := .jump } 0 3 3 16 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `jmp rel [fp - 1]` by an address. Conditional jumps and `ap +=` have the same rule. -/
theorem pointer_offset : OnlyCasm
    [code 0 (encode { assign with opcode := .nop, pcUpdate := .jumpRel }), stack 4 (ptr 0 3),
      stack 5 (felt 0)]
    here ⟨5, 16, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with opcode := .nop, pcUpdate := .jumpRel } 0 4 4 16 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `jmp rel [fp - 1] if [ap] != 0` by an address. -/
theorem pointer_branch : OnlyCasm
    [code 0 (encode { assign with opcode := .nop, res := .unconstrained, pcUpdate := .jnz }),
      stack 4 (ptr 0 3), stack 5 (felt 1)]
    here ⟨5, 16, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with opcode := .nop, res := .unconstrained, pcUpdate := .jnz } 1 4 4 16 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `ap += [fp - 1]` by an address. -/
theorem pointer_advance : OnlyCasm
    [code 0 (encode { assign with opcode := .nop, apUpdate := .add }), stack 4 (ptr 0 3),
      stack 5 (felt 0)]
    here ⟨2, 20, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with opcode := .nop, apUpdate := .add } 0 4 4 16 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `[ap] = [fp - 1] + [fp - 2]` with two addresses. -/
theorem pointer_sum : OnlyCasm
    [code 0 (encode { assign with res := .add, off2 := .ofInt (-2) }), stack 4 (ptr 0 3),
      stack 3 (ptr 0 4), stack 5 (felt 9)]
    here ⟨2, 16, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with res := .add, off2 := .ofInt (-2) } 9 4 5 16 15 14
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- The product of an address and a number. -/
theorem pointer_product : OnlyCasm
    [code 0 (encode { assign with res := .mul, off2 := .ofInt (-2) }), stack 4 (ptr 0 3),
      stack 3 (felt 5), stack 5 (felt 20)]
    here ⟨2, 16, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with res := .mul, off2 := .ofInt (-2) } 20 4 5 16 15 14
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `[ap] = [fp - 1]`, where one side is an address and the other its flat number. -/
theorem equal_number : OnlyCasm
    [code 0 (encode assign), stack 4 (ptr 2 0), stack 5 (felt 21)]
    here ⟨2, 16, 16⟩ :=
  only_casm (e := .assertionFailed) (by decide)
    (stone assign 21 21 21 16 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- The end of one segment and the start of the next have the same flat address. -/
theorem equal_end : OnlyCasm
    [code 0 (encode assign), stack 4 (ptr 2 0), stack 5 (ptr 1 10)]
    here ⟨2, 16, 16⟩ :=
  only_casm (e := .assertionFailed) (by decide)
    (stone assign 21 21 21 16 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `call rel 5`. -/
def callRel : Casm.Instruction where
  off0 := .ofInt 0
  off1 := .ofInt 1
  off2 := .ofInt 1
  dstRegister := .ap
  op0Register := .ap
  op1Addr := .imm
  res := .op1
  pcUpdate := .jumpRel
  apUpdate := .add2
  opcode := .call
  opcodeExtension := .stone

/-- A `call` whose two saved words are numbers. -/
theorem call_numbers : OnlyCasm
    [code 0 (encode callRel), code 1 5, stack 5 (felt 16), stack 6 (felt 3)]
    here ⟨6, 18, 18⟩ :=
  only_casm (e := .assertionFailed) (by decide)
    (stone callRel 16 3 5 16 17 2
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-! ## Words and widths -/

/-- An immediate that is not the next word. Both decoders accept the instruction. -/
theorem immediate_offset : OnlyCasm
    [code 0 (encode { assign with op1Addr := .imm, off2 := .ofInt 2 }), code 2 7,
      stack 4 (felt 0), stack 5 (felt 7)]
    here ⟨3, 16, 16⟩ :=
  only_casm (e := .invalidOperand) (by decide)
    (stone { assign with op1Addr := .imm, off2 := .ofInt 2 } 7 0 7 16 15 3
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- A `call` that saves its two words in the other order (`Strict.call`). -/
theorem loose_call : OnlyCasm
    [code 0 (encode { callRel with off0 := .ofInt 1, off1 := .ofInt 0 }), code 1 5,
      stack 5 (ptr 0 2), stack 6 (ptr 1 5)]
    here ⟨6, 18, 18⟩ :=
  only_casm (e := .invalidInstruction (encode { callRel with off0 := .ofInt 1, off1 := .ofInt 0 })) (by decide)
    (stone { callRel with off0 := .ofInt 1, off1 := .ofInt 0 } 16 3 5 17 16 2
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `ret`. -/
def ret : Casm.Instruction :=
  { assign with off0 := .ofInt (-2), dstRegister := .fp, pcUpdate := .jump, opcode := .ret }

/-- A `ret` that takes the new `fp` from `[fp - 3]` (`Strict.ret`). -/
theorem loose_ret : OnlyCasm
    [code 0 (encode { ret with off0 := .ofInt (-3) }), stack 2 (ptr 1 3),
      stack 4 (ptr 0 7)]
    here ⟨8, 16, 14⟩ :=
  only_casm (e := .invalidInstruction (encode { ret with off0 := .ofInt (-3) })) (by decide)
    (stone { ret with off0 := .ofInt (-3) } 14 8 8 13 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-- `ap` is a natural number here and a 64-bit offset there. -/
theorem wide_ap : OnlyCasm
    [code 0 (encode { assign with dstRegister := .fp, apUpdate := .add1 }),
      stack 4 (felt 7), stack 5 (felt 7)]
    ⟨⟨0, 0⟩, 2 ^ 64 - 1, 5⟩ ⟨2, 2 ^ 64 + 11, 16⟩ :=
  only_casm (e := .invalidAddress) (by decide)
    (stone { assign with dstRegister := .fp, apUpdate := .add1 } 7 7 7 16 15 15
      (by decide) (by decide) (by decide)) (by eval_step) nofun

/-! ## The one difference in the other direction

cairo-vm-lean keeps only the offset of the new `fp` after a `ret`. It then reads `fp` in segment 1. The entry
frame of its runner saves an address in another segment, so the last `ret` of **every** run in execution
mode is such a step. The upstream refinement excludes it with `ReturnFrame`. -/

/-- Both models step, to a different `fp`, and `Casm.Step` has no other step. -/
def OtherFrame (xs : List (Address × Value)) (t : CairoVM.Registers) (u : Casm.Registers) : Prop :=
  (∃ m : Store, m.read = cells xs) ∧ StepsOn xs here t ∧
    Casm.Step (flat xs) (regs β here) u ∧ ¬ Casm.Step (flat xs) (regs β here) (regs β t)

theorem other_frame {xs : List (Address × Value)} {t : CairoVM.Registers} {u : Casm.Registers}
    (stored : ∀ p ∈ xs, p.1.Valid64 ∧ p.2.Valid64 ∧ xs.lookup p.1 = some p.2)
    (there : StepsOn xs here t) (step : Casm.Step (flat xs) (regs β here) u)
    (ne : regs β t ≠ u) : OtherFrame xs t u :=
  ⟨store_of xs stored, there, step, fun same => ne (same.det step)⟩

/-- The saved `fp` is an address in segment 2, as in the entry frame. -/
theorem foreign_frame : OtherFrame [code 0 (encode ret), stack 3 (ptr 2 0), stack 4 (ptr 0 7)]
    ⟨⟨0, 7⟩, 5, 0⟩ ⟨8, 16, 21⟩ :=
  other_frame (by decide) (by eval_step) (stone ret 21 8 8 14 15 15 (by decide) (by decide) (by decide)) (by decide)

/-- The saved `fp` is a number. -/
theorem number_frame : OtherFrame [code 0 (encode ret), stack 3 (felt 4), stack 4 (ptr 0 7)]
    ⟨⟨0, 7⟩, 5, 4⟩ ⟨8, 16, 4⟩ :=
  other_frame (by decide) (by eval_step) (stone ret 4 8 8 14 15 15 (by decide) (by decide) (by decide)) (by decide)

/-! ## Memory and profiles -/

/-- `[ap] = [fp - 1]` before `[ap]` is written. -/
def unwritten : List (Address × Value) := [code 0 (encode assign), stack 4 (felt 7)]

/-- `Casm.Memory` is the memory at the end of a run. In an earlier memory a step may be missing. -/
theorem final_memory : ¬ ∃ t, Casm.Step (flat unwritten) (regs β here) t := by
  rintro ⟨t, step⟩
  cases step with
  | @mk w i o dstA op0A op1A fetch dec ext dstAddr op0Addr dstVal =>
    cases (show _ = w from Option.some.inj fetch)
    cases (show _ = i from Option.some.inj ((show _ = some assign by decide).symm.trans dec))
    cases (show 16 = dstA from Option.some.inj dstAddr)
    cases dstVal

/-- cairo-vm-lean writes the cell and steps. -/
def deduced : Option (CairoVM.Registers × Option Value) := do
  let m ← (Store.empty.writeMany unwritten).toOption
  let t ← (Deduction.step .base ⟨here, m⟩).toOption
  return (t.regs, t.memory.read ⟨1, 5⟩)

#guard deduced == some (⟨⟨0, 1⟩, 5, 5⟩, some (felt 7))

/-- The default profile of cairo-vm-lean has no extended instruction. `Casm.Step` always has them. -/
theorem no_extensions {s t : MachineState Store} {i : CairoVM.DecodedInstruction}
    (fetched : Base.fetch s.memory s.regs = .ok i) (extended : i.opcodeExtension ≠ .stone) :
    ¬ Dispatch.Transition .base s t := by
  rintro ⟨-, j, ok, supported, -⟩
  cases fetched.symm.trans ok
  exact extended ((CairoVM.ExecutionProfile.base_supports_iff _).mp supported)

end VMAgreement.Differences
