import HairyCairoSpec.Casm.Semantics
import HairyCairoSpec.Refine.Tower

/-! Executable controls, separate from the refinement proofs. The message
digests were generated with Python hashlib.blake2s and read as eight
little-endian words. Opcode words come from the pinned CASM fixtures. -/

open HairyCairoSpec.Casm

private def check (label : String) (pass : Bool) : IO Unit :=
  unless pass do throw (IO.userError s!"failed VM operation control {label}")

private def initial : Blake.State :=
  #v[0x6b08e647, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def sequenceBlock (offset : Nat) : Blake.Block :=
  Vector.ofFn fun i =>
    let n := offset + i.val * 4
    BitVec.ofNat 32 (n + (n+1) * 256 + (n+2) * 65536 + (n+3) * 16777216)

private def checkBlake : IO Unit := do
  let zero : Blake.Block := Vector.replicate 16 0
  check "empty" (Blake.compress initial zero 0 true ==
    #v[0x307a2169, 0x94809079, 0xd02111e1, 0x7c4a3542,
       0x48b6551f, 0x1ea5a12c, 0xfd0d251b, 0xf9eed01e])
  check "abc" (Blake.compress initial (zero.set 0 0x636261) 3 true ==
    #v[0x8c5e8c50, 0xe2147c32, 0xa32ba7e1, 0x2f45eb4e,
       0x208b4537, 0x293ad69e, 0x4c9b994d, 0x82596786])
  let first := Blake.compress initial (sequenceBlock 0) 64 false
  check "65 bytes" (Blake.compress first (zero.set 0 64) 65 true ==
    #v[0x94ee531b, 0x4b4ef3aa, 0xde489d15, 0x067f2c35,
       0x0ea4d061, 0x0b5af9df, 0x09b43916, 0x7244970e])
  check "128 bytes" (Blake.compress first (sequenceBlock 64) 128 true ==
    #v[0xde77a81f, 0x199d2567, 0x342a3a86, 0x2a96c6bc,
       0xbffc252b, 0x7ecdbe5c, 0xa31f8fde, 0x96a78866])

private def checkPacked : IO Unit := do
  let a : Packed.Q := ⟨⟨2147483646, 7⟩, ⟨12, 2147483645⟩⟩
  let b : Packed.Q := ⟨⟨5, 6⟩, ⟨20, 30⟩⟩
  check "QM31 addition" ((a.add b).pack.val == 9086519502587064077381090576171012)
  check "QM31 subtraction" ((a.sub b).pack.val == 696898276755110907204233749042330303725561)
  check "QM31 multiplication" ((a.mul b).pack.val == 55827332433300366571205124748738793)
  let i : Packed.Q := ⟨⟨0, 1⟩, ⟨0, 0⟩⟩
  let u : Packed.Q := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
  check "i squared" (i.mul i == Packed.base 2147483646)
  check "u squared" (u.mul u == ⟨⟨2, 1⟩, ⟨0, 0⟩⟩)
  check "QM31 division" ((a.mul b.inv).mul b == a)
  check "M31 reciprocal" (Packed.reciprocal 17 == 252645135)

private def ap (k : Int) : CellRef := ⟨.ap, k⟩

private def checkAssembly : IO Unit := do
  let blake := Body.blake (ap (-2)) (ap (-1)) (ap (-3)) false
  let sum := Body.qm31 (ap 0) .add (ap (-13)) (.deref (ap (-11)))
  let quotient := Body.qm31 (ap (-1)) .mul (ap 0) (.imm 17)
  check "blake_blocks 42" (Instr.words ⟨blake, true⟩ == [9804477115536408575])
  check "BLAKE2s missing ap++" (!Instr.valid ⟨blake, false⟩)
  check "qm31_ops 19" (Instr.words ⟨sum, true⟩ == [32871914372567629824])
  check "qm31_ops 22" (Instr.words ⟨quotient, true⟩ == [32877543923642302463, 17])
  check "QM31 offset overflow" (!Instr.valid ⟨.qm31 (ap 32768) .mul (ap 0) (.imm 3), true⟩)

/-- Run these controls after building the checker. -/
def main : IO Unit := do
  checkBlake
  checkPacked
  checkAssembly
  IO.println "VM operations passed four BLAKE2s messages, seven QM31 identities and five opcode checks"
