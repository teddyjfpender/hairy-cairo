import HairyCairoSpec.Casm.Instruction
import HairyCairoSpec.Felt

/-! # Instruction encoding

Layout of an instruction word `w < 2^65`, as upstream `cairo-lang-casm-2.19.6/src/encoder.rs`
(`InstructionRepr::encode`) produces it:

| bits   | field                        |
|--------|------------------------------|
| 0..16  | `off0 + 2^15`                |
| 16..32 | `off1 + 2^15`                |
| 32..48 | `off2 + 2^15`                |
| 48..63 | fifteen flags (below)        |
| 63..65 | opcode extension             |

Flags: 0 dst=fp, 1 op0=fp, 2 op1=imm, 3 op1=fp, 4 op1=ap, 5 res=add, 6 res=mul, 7 jump,
8 jump_rel, 9 jnz, 10 ap+=res, 11 ap+=1, 12 call, 13 ret, 14 assert_eq.

The flags form seven groups, each a small number: `dst` (bit 0), `op0` (bit 1), `op1` (bits
2..4, at most one set), `res` (bits 5..6), `pc` (bits 7..9), `ap` (bits 10..11) and `opcode`
(bits 12..14). `encode` and `decode` are written group by group, as nested
`low + base * rest` sums, so that the two theorems below are proved once for every instruction:

* `decode_encode`: `decode (encode i) = some i` for every well-formed `i` (REQ-SND-5);
* `encode_decode`: `decode w = some i` implies `encode i = w` and `i` is well-formed.

Together they say `decode` accepts exactly the image of `encode`, and that image is canonical.
Agreement with upstream's bit layout is checked by `encode_ret` here, by the byte-identity
tests in `Refine/Libfuncs/Examples.lean`, and on the corpus by `rs/hc-conform`.
-/

namespace HairyCairoSpec.Casm

/-! ## Group codes -/

/-- Bit 0 or 1 of the flags. -/
def Register.code : Register → Nat
  | .ap => 0
  | .fp => 1

/-- Bits 2..4 of the flags, shifted down. -/
def Op1Addr.code : Op1Addr → Nat
  | .op0 => 0
  | .imm => 1
  | .fp => 2
  | .ap => 4

/-- Bits 5..6 of the flags, shifted down. `unconstrained` (only with `jnz`) shares `0` with `op1`. -/
def Res.code : Res → Nat
  | .op1 => 0
  | .unconstrained => 0
  | .add => 1
  | .mul => 2

/-- Bits 7..9 of the flags, shifted down. -/
def PcUpdate.code : PcUpdate → Nat
  | .regular => 0
  | .jump => 1
  | .jumpRel => 2
  | .jnz => 4

/-- Bits 10..11 of the flags, shifted down. `add2` (only with `call`) shares `0` with `regular`. -/
def ApUpdate.code : ApUpdate → Nat
  | .regular => 0
  | .add2 => 0
  | .add => 1
  | .add1 => 2

/-- Bits 12..14 of the flags, shifted down. -/
def Opcode.code : Opcode → Nat
  | .nop => 0
  | .call => 1
  | .ret => 2
  | .assertEq => 4

/-- The opcode extension as a two-bit number. -/
def OpcodeExtension.code : OpcodeExtension → Nat
  | .stone => 0
  | .blake2s => 1
  | .blake2sFinalize => 2
  | .qm31 => 3

/-- Decodes a register bit. -/
def Register.ofCode : Nat → Option Register
  | 0 => some .ap
  | 1 => some .fp
  | _ => none

/-- Decodes the `op1` group; two sources at once is not an instruction. -/
def Op1Addr.ofCode : Nat → Option Op1Addr
  | 0 => some .op0
  | 1 => some .imm
  | 2 => some .fp
  | 4 => some .ap
  | _ => none

/-- Decodes the `res` group. With `jnz` the group must be `0` and means `unconstrained`. -/
def Res.ofCode (pc : PcUpdate) (c : Nat) : Option Res :=
  if pc = .jnz then (if c = 0 then some .unconstrained else none)
  else match c with
    | 0 => some .op1
    | 1 => some .add
    | 2 => some .mul
    | _ => none

/-- Decodes the `pc` group. -/
def PcUpdate.ofCode : Nat → Option PcUpdate
  | 0 => some .regular
  | 1 => some .jump
  | 2 => some .jumpRel
  | 4 => some .jnz
  | _ => none

/-- Decodes the `ap` group. With `call` the group must be `0` and means `add2`. -/
def ApUpdate.ofCode (op : Opcode) (c : Nat) : Option ApUpdate :=
  if op = .call then (if c = 0 then some .add2 else none)
  else match c with
    | 0 => some .regular
    | 1 => some .add
    | 2 => some .add1
    | _ => none

/-- Decodes the `opcode` group. -/
def Opcode.ofCode : Nat → Option Opcode
  | 0 => some .nop
  | 1 => some .call
  | 2 => some .ret
  | 4 => some .assertEq
  | _ => none

/-- Decodes the opcode extension. -/
def OpcodeExtension.ofCode : Nat → Option OpcodeExtension
  | 0 => some .stone
  | 1 => some .blake2s
  | 2 => some .blake2sFinalize
  | 3 => some .qm31
  | _ => none

/-! ## Encoding -/

/-- The fifteen flag bits, group by group. -/
def Instruction.flags (i : Instruction) : Nat :=
  i.dstRegister.code + 2 * (i.op0Register.code + 2 * (i.op1Addr.code + 8 * (i.res.code +
    4 * (i.pcUpdate.code + 8 * (i.apUpdate.code + 4 * i.opcode.code)))))

/-- Encodes the instruction word (the immediate, if any, is the next word). -/
def encode (i : Instruction) : Nat :=
  i.off0.biased.val + 2 ^ 16 * (i.off1.biased.val + 2 ^ 16 * (i.off2.biased.val +
    2 ^ 16 * (i.flags + 2 ^ 15 * i.opcodeExtension.code)))

/-- Decodes the fifteen flag bits and the extension into an instruction with the given offsets. -/
def decodeFlags (o0 o1 o2 : Offset) (f e : Nat) : Option Instruction := do
  let dst ← Register.ofCode (f % 2)
  let op0 ← Register.ofCode (f / 2 % 2)
  let op1 ← Op1Addr.ofCode (f / 2 / 2 % 8)
  let pc ← PcUpdate.ofCode (f / 2 / 2 / 8 / 4 % 8)
  let opcode ← Opcode.ofCode (f / 2 / 2 / 8 / 4 / 8 / 4)
  let res ← Res.ofCode pc (f / 2 / 2 / 8 % 4)
  let ap ← ApUpdate.ofCode opcode (f / 2 / 2 / 8 / 4 / 8 % 4)
  let ext ← OpcodeExtension.ofCode e
  pure { off0 := o0, off1 := o1, off2 := o2, dstRegister := dst, op0Register := op0,
         op1Addr := op1, res, pcUpdate := pc, apUpdate := ap, opcode, opcodeExtension := ext }

/-- Decodes an instruction word, rejecting every word `encode` cannot produce. -/
def decode (w : Nat) : Option Instruction :=
  decodeFlags ⟨⟨w % 2 ^ 16, Nat.mod_lt _ (by decide)⟩⟩
    ⟨⟨w / 2 ^ 16 % 2 ^ 16, Nat.mod_lt _ (by decide)⟩⟩
    ⟨⟨w / 2 ^ 16 / 2 ^ 16 % 2 ^ 16, Nat.mod_lt _ (by decide)⟩⟩
    (w / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 % 2 ^ 15) (w / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 15)

/-! ## Facts about the codes -/

theorem Register.ofCode_code (r : Register) : Register.ofCode r.code = some r := by
  cases r <;> rfl

theorem Op1Addr.ofCode_code (a : Op1Addr) : Op1Addr.ofCode a.code = some a := by
  cases a <;> rfl

theorem PcUpdate.ofCode_code (p : PcUpdate) : PcUpdate.ofCode p.code = some p := by
  cases p <;> rfl

theorem Opcode.ofCode_code (o : Opcode) : Opcode.ofCode o.code = some o := by
  cases o <;> rfl

theorem OpcodeExtension.ofCode_code (e : OpcodeExtension) :
    OpcodeExtension.ofCode e.code = some e := by
  cases e <;> rfl

theorem Res.ofCode_code (p : PcUpdate) (r : Res) (h : r = .unconstrained ↔ p = .jnz) :
    Res.ofCode p r.code = some r := by
  cases p <;> cases r <;> simp_all [Res.ofCode, Res.code]

theorem ApUpdate.ofCode_code (o : Opcode) (a : ApUpdate) (h : a = .add2 ↔ o = .call) :
    ApUpdate.ofCode o a.code = some a := by
  cases o <;> cases a <;> simp_all [ApUpdate.ofCode, ApUpdate.code]

theorem Register.code_lt (r : Register) : r.code < 2 := by cases r <;> decide
theorem Op1Addr.code_lt (a : Op1Addr) : a.code < 8 := by cases a <;> decide
theorem Res.code_lt (r : Res) : r.code < 4 := by cases r <;> decide
theorem PcUpdate.code_lt (p : PcUpdate) : p.code < 8 := by cases p <;> decide
theorem ApUpdate.code_lt (a : ApUpdate) : a.code < 4 := by cases a <;> decide
theorem Opcode.code_lt (o : Opcode) : o.code < 8 := by cases o <;> decide
theorem OpcodeExtension.code_lt (e : OpcodeExtension) : e.code < 4 := by cases e <;> decide

theorem Register.code_of_ofCode {c : Nat} {r : Register} (h : Register.ofCode c = some r) :
    r.code = c := by
  unfold Register.ofCode at h; split at h <;> cases h <;> rfl

theorem Op1Addr.code_of_ofCode {c : Nat} {a : Op1Addr} (h : Op1Addr.ofCode c = some a) :
    a.code = c := by
  unfold Op1Addr.ofCode at h; split at h <;> cases h <;> rfl

theorem PcUpdate.code_of_ofCode {c : Nat} {p : PcUpdate} (h : PcUpdate.ofCode c = some p) :
    p.code = c := by
  unfold PcUpdate.ofCode at h; split at h <;> cases h <;> rfl

theorem Opcode.code_of_ofCode {c : Nat} {o : Opcode} (h : Opcode.ofCode c = some o) :
    o.code = c := by
  unfold Opcode.ofCode at h; split at h <;> cases h <;> rfl

theorem OpcodeExtension.code_of_ofCode {c : Nat} {e : OpcodeExtension}
    (h : OpcodeExtension.ofCode c = some e) : e.code = c := by
  unfold OpcodeExtension.ofCode at h; split at h <;> cases h <;> rfl

theorem Res.code_of_ofCode {p : PcUpdate} {c : Nat} {r : Res} (h : Res.ofCode p c = some r) :
    r.code = c ∧ (r = .unconstrained ↔ p = .jnz) := by
  unfold Res.ofCode at h
  by_cases hp : p = .jnz
  · simp only [hp, ite_true] at h
    split at h
    · cases h; subst hp; simp_all [Res.code]
    · cases h
  · simp only [hp, ite_false] at h
    split at h <;> cases h <;> simp_all [Res.code]

theorem ApUpdate.code_of_ofCode {o : Opcode} {c : Nat} {a : ApUpdate}
    (h : ApUpdate.ofCode o c = some a) : a.code = c ∧ (a = .add2 ↔ o = .call) := by
  unfold ApUpdate.ofCode at h
  by_cases ho : o = .call
  · simp only [ho, ite_true] at h
    split at h
    · cases h; subst ho; simp_all [ApUpdate.code]
    · cases h
  · simp only [ho, ite_false] at h
    split at h <;> cases h <;> simp_all [ApUpdate.code]

theorem Instruction.flags_lt (i : Instruction) : i.flags < 2 ^ 15 := by
  have := i.dstRegister.code_lt; have := i.op0Register.code_lt; have := i.op1Addr.code_lt
  have := i.res.code_lt; have := i.pcUpdate.code_lt; have := i.apUpdate.code_lt
  have := i.opcode.code_lt
  unfold Instruction.flags; omega

/-! ## The two theorems -/

/-- `decode` inverts `encode` on every well-formed instruction (REQ-SND-5). -/
theorem decode_encode (i : Instruction) (hw : i.WellFormed) : decode (encode i) = some i := by
  obtain ⟨hres, hap⟩ := hw
  have hf := i.flags_lt
  have h0 := i.off0.biased.isLt
  have h1 := i.off1.biased.isLt
  have h2 := i.off2.biased.isLt
  have he := i.opcodeExtension.code_lt
  have hd := i.dstRegister.code_lt
  have hp := i.op0Register.code_lt
  have hq := i.op1Addr.code_lt
  have hr := i.res.code_lt
  have hs := i.pcUpdate.code_lt
  have ht := i.apUpdate.code_lt
  have ho := i.opcode.code_lt
  have e0 : encode i % 2 ^ 16 = i.off0.biased.val := by unfold encode; omega
  have e1 : encode i / 2 ^ 16 % 2 ^ 16 = i.off1.biased.val := by unfold encode; omega
  have e2 : encode i / 2 ^ 16 / 2 ^ 16 % 2 ^ 16 = i.off2.biased.val := by unfold encode; omega
  have ef : encode i / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 % 2 ^ 15 = i.flags := by unfold encode; omega
  have ee : encode i / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 15 = i.opcodeExtension.code := by
    unfold encode; omega
  have fd : i.flags % 2 = i.dstRegister.code := by unfold Instruction.flags; omega
  have fp : i.flags / 2 % 2 = i.op0Register.code := by unfold Instruction.flags; omega
  have fq : i.flags / 2 / 2 % 8 = i.op1Addr.code := by unfold Instruction.flags; omega
  have fr : i.flags / 2 / 2 / 8 % 4 = i.res.code := by unfold Instruction.flags; omega
  have fs : i.flags / 2 / 2 / 8 / 4 % 8 = i.pcUpdate.code := by unfold Instruction.flags; omega
  have ft : i.flags / 2 / 2 / 8 / 4 / 8 % 4 = i.apUpdate.code := by
    unfold Instruction.flags; omega
  have fo : i.flags / 2 / 2 / 8 / 4 / 8 / 4 = i.opcode.code := by
    unfold Instruction.flags; omega
  simp only [decode, decodeFlags, e0, e1, e2, ef, ee, fd, fp, fq, fr, fs, ft, fo,
    Register.ofCode_code, Op1Addr.ofCode_code, PcUpdate.ofCode_code, Opcode.ofCode_code,
    OpcodeExtension.ofCode_code, Res.ofCode_code _ _ hres, ApUpdate.ofCode_code _ _ hap,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- What `decodeFlags` returns: the given offsets, flags and extension, well-formed. -/
theorem decodeFlags_spec {o0 o1 o2 : Offset} {f e : Nat} {i : Instruction}
    (h : decodeFlags o0 o1 o2 f e = some i) :
    i.off0 = o0 ∧ i.off1 = o1 ∧ i.off2 = o2 ∧ i.flags = f ∧ i.opcodeExtension.code = e ∧
      i.WellFormed := by
  simp only [decodeFlags, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨d, hd, p, hp, q, hq, s, hs, o, ho, r, hr, a, ha, x, hx, rfl⟩ := h
  have cd := Register.code_of_ofCode hd
  have cp := Register.code_of_ofCode hp
  have cq := Op1Addr.code_of_ofCode hq
  have cs := PcUpdate.code_of_ofCode hs
  have co := Opcode.code_of_ofCode ho
  obtain ⟨cr, wr⟩ := Res.code_of_ofCode hr
  obtain ⟨ca, wa⟩ := ApUpdate.code_of_ofCode ha
  have cx := OpcodeExtension.code_of_ofCode hx
  refine ⟨rfl, rfl, rfl, ?_, cx, wr, wa⟩
  simp only [Instruction.flags, cd, cp, cq, cs, co, cr, ca]
  omega

/-- Every word `decode` accepts is the canonical encoding of a well-formed instruction. -/
theorem encode_decode {w : Nat} {i : Instruction} (h : decode w = some i) :
    encode i = w ∧ i.WellFormed := by
  obtain ⟨h0, h1, h2, hf, he, hw⟩ := decodeFlags_spec h
  refine ⟨?_, hw⟩
  simp only [encode, h0, h1, h2, hf, he]
  omega

/-- Encoded words fit in 65 bits. -/
theorem encode_lt (i : Instruction) : encode i < 2 ^ 65 := by
  have hf := i.flags_lt
  have h0 := i.off0.biased.isLt
  have h1 := i.off1.biased.isLt
  have h2 := i.off2.biased.isLt
  have he := i.opcodeExtension.code_lt
  unfold encode; omega

/-- Encoded words are below the prime, so a word and the field element holding it agree. -/
theorem encode_lt_prime (i : Instruction) : encode i < PRIME := by
  have := encode_lt i
  rw [PRIME_eq]; omega

/-! ## A worked example -/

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
