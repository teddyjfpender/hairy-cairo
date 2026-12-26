import HairyCairoSpec.Casm.Step

/-!
# Steps by evaluation

`parts` evaluates one step of `Casm.Step` on a given memory. The examples use it, so that they need no operands
by hand.
-/

namespace VMAgreement

open HairyCairoSpec
open HairyCairoSpec.Casm

instance (i : Instruction) (s : Registers) (o : Operands) : Decidable (opcodeHolds i s o) := by
  unfold opcodeHolds
  split <;> exact inferInstance

/-- The instruction, its operands and the next registers. -/
def parts (mem : Memory) (s : Registers) : Option (Instruction × (Felt × Felt × Felt) × Registers) := do
  let w ← mem s.pc
  let i ← decode w.val
  let a ← addr (s.base i.dstRegister) i.off0.val
  let b ← addr (s.base i.op0Register) i.off1.val
  let d ← mem a
  let x ← mem b
  let c ← op1Address i s x
  let y ← mem c
  let o : Operands := ⟨d, x, y, vmRes i.opcodeExtension i.res ⟨d, x, y, none⟩⟩
  if opcodeHolds i s o then
    let pc ← nextPc i s o
    let ap ← nextAp i s o
    return (i, (d, x, y), ⟨pc, ap, nextFp i s o⟩)
  else none

theorem step_of_parts {mem : Memory} {s t : Registers} {i : Instruction} {d x y : Felt}
    (h : parts mem s = some (i, (d, x, y), t))
    (ext : extensionHolds mem i s ⟨d, x, y, vmRes i.opcodeExtension i.res ⟨d, x, y, none⟩⟩) : Step mem s t := by
  simp only [parts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, fetch, j, dec, a, dstAddr, b, op0Addr, d', dstVal, x', op0Val, c, op1Addr, y', op1Val, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i asserts
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨pc, eqPc, ap, eqAp, h⟩ := h
  cases h
  exact .mk fetch dec ext dstAddr op0Addr dstVal op0Val op1Addr op1Val
    (by cases i.opcodeExtension <;> rfl) asserts eqPc eqAp rfl

/-- One step of an instruction without an opcode extension. -/
def ordinary (mem : Memory) (s : Registers) : Option Registers :=
  match parts mem s with
  | some (i, _, t) => if i.opcodeExtension = .stone then some t else none
  | none => none

theorem step_of_ordinary {mem : Memory} {s t : Registers} (h : ordinary mem s = some t) : Step mem s t := by
  unfold ordinary at h
  split at h
  case h_2 => cases h
  rename_i i o u eq
  split at h
  case isFalse => cases h
  rename_i stone
  cases h
  exact step_of_parts eq (by simp only [extensionHolds, stone])

end VMAgreement
