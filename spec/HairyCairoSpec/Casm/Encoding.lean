import HairyCairoSpec.Casm.Instruction

/-! # Instruction encoding

Layout of an instruction word `w < 2^65`:

| bits   | field                        |
|--------|------------------------------|
| 0..16  | `off0 + 2^15`                |
| 16..32 | `off1 + 2^15`                |
| 32..48 | `off2 + 2^15`                |
| 48..63 | fifteen flags (below)        |
| 63..65 | opcode extension             |

Flags: 0 dst=fp, 1 op0=fp, 2 op1=imm, 3 op1=fp, 4 op1=ap, 5 res=add, 6 res=mul, 7 jump,
8 jump_rel, 9 jnz, 10 ap+=res, 11 ap+=1, 12 call, 13 ret, 14 assert_eq.

This must agree with upstream `cairo-lang-casm-2.19.6/src/encoder.rs`; `rs/hc-conform` checks the
agreement on the conformance corpus. `decode` is the inverse of `encode` on well-formed
instructions and rejects every other word (a TODO theorem; see `docs/spec/05-lean-spec.md`).
-/

namespace HairyCairoSpec.Casm

/-- `1` if the condition holds, else `0`, placed at `bit`. -/
private def flag (cond : Bool) (bit : Nat) : Nat := if cond then 2 ^ bit else 0

/-- The fifteen flag bits of an instruction. -/
def Instruction.flags (i : Instruction) : Nat :=
  flag (i.dstRegister == .fp) 0 + flag (i.op0Register == .fp) 1 +
  flag (i.op1Addr == .imm) 2 + flag (i.op1Addr == .fp) 3 + flag (i.op1Addr == .ap) 4 +
  flag (i.res == .add) 5 + flag (i.res == .mul) 6 +
  flag (i.pcUpdate == .jump) 7 + flag (i.pcUpdate == .jumpRel) 8 + flag (i.pcUpdate == .jnz) 9 +
  flag (i.apUpdate == .add) 10 + flag (i.apUpdate == .add1) 11 +
  flag (i.opcode == .call) 12 + flag (i.opcode == .ret) 13 + flag (i.opcode == .assertEq) 14

/-- The opcode extension as a two-bit number. -/
def OpcodeExtension.code : OpcodeExtension → Nat
  | .stone => 0
  | .blake2s => 1
  | .blake2sFinalize => 2
  | .qm31 => 3

/-- Encodes the instruction word (the immediate, if any, is the next word). -/
def encode (i : Instruction) : Nat :=
  i.off0.biased.val + 2 ^ 16 * i.off1.biased.val + 2 ^ 32 * i.off2.biased.val +
  2 ^ 48 * i.flags + 2 ^ 63 * i.opcodeExtension.code

/-- Selects the single option whose bit is set; `none` if two are set. -/
private def oneHot {α : Type} (fallback : α) : List (Bool × α) → Option α
  | [] => some fallback
  | (true, a) :: rest => if rest.any (·.1) then none else some a
  | (false, _) :: rest => oneHot fallback rest

/-- Decodes an instruction word, rejecting every word `encode` cannot produce. -/
def decode (w : Nat) : Option Instruction := do
  guard (w < 2 ^ 65)
  let f := (w / 2 ^ 48) % 2 ^ 15
  let b := fun (k : Nat) => (f / 2 ^ k) % 2 == 1
  let off := fun (k : Nat) => Offset.mk (Fin.ofNat 65536 (w / 2 ^ k))
  let ext ← match w / 2 ^ 63 with
    | 0 => some OpcodeExtension.stone
    | 1 => some .blake2s
    | 2 => some .blake2sFinalize
    | 3 => some .qm31
    | _ => none
  let op1Addr ← oneHot Op1Addr.op0 [(b 2, .imm), (b 3, .fp), (b 4, .ap)]
  let pcUpdate ← oneHot PcUpdate.regular [(b 7, .jump), (b 8, .jumpRel), (b 9, .jnz)]
  let res ← if pcUpdate == .jnz then
      (if b 5 || b 6 then none else some Res.unconstrained)
    else oneHot Res.op1 [(b 5, .add), (b 6, .mul)]
  let opcode ← oneHot Opcode.nop [(b 12, .call), (b 13, .ret), (b 14, .assertEq)]
  let apUpdate ← if opcode == .call then
      (if b 10 || b 11 then none else some ApUpdate.add2)
    else oneHot ApUpdate.regular [(b 10, .add), (b 11, .add1)]
  pure {
    off0 := off 0, off1 := off 16, off2 := off 32
    dstRegister := if b 0 then .fp else .ap
    op0Register := if b 1 then .fp else .ap
    op1Addr, res, pcUpdate, apUpdate, opcode, opcodeExtension := ext }

/-- `ret`, as upstream assembles it: `jmp abs [fp - 1]` with `fp := [fp - 2]`. -/
def retInstruction : Instruction where
  off0 := .ofInt (-2)
  off1 := .ofInt (-1)
  off2 := .ofInt (-1)
  dstRegister := .fp
  op0Register := .fp
  op1Addr := .fp
  res := .op1
  pcUpdate := .jump
  apUpdate := .regular
  opcode := .ret
  opcodeExtension := .stone

/-- The upstream word for `ret` (`0x208b7fff7fff7ffe`). -/
theorem encode_ret : encode retInstruction = 0x208b7fff7fff7ffe := by decide

/-- `decode` inverts `encode` on `ret`. -/
theorem decode_encode_ret : decode (encode retInstruction) = some retInstruction := by decide

/-- Two operand sources at once is not an instruction. -/
theorem decode_rejects_two_op1_sources : decode (0x208b7fff7fff7ffe + 2 ^ 50) = none := by decide

end HairyCairoSpec.Casm
