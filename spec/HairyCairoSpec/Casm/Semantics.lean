import HairyCairoSpec.Casm.Ast
import HairyCairoSpec.Casm.Step

/-! # Assembly-level semantics

`Instr.Sem mem s s'` says what one instruction of the assembly syntax (`Casm/Ast.lean`) does,
in terms of cells and operands rather than flag bits. It is *derived*, not trusted: the
theorem `Instr.sem_of_step` proves that whenever the bytecode of `ins` is loaded at `s.pc`, every
bit-level VM step (`Casm.Step`, the normative model) from `s` satisfies `Instr.Sem`. Libfunc
proofs reason at this level; the bridge carries them down to the bytes.

Only the direction "VM step ⇒ assembly semantics" is proved: soundness of a refinement needs
to know what every possible step does, never that a step exists.
-/

namespace HairyCairoSpec.Casm

/-- Address of a cell. -/
def CellRef.addr (s : Registers) (c : CellRef) : Option Nat := Casm.addr (s.base c.register) c.offset

/-- Value of a cell. -/
def CellRef.read (mem : Memory) (s : Registers) (c : CellRef) : Option Felt :=
  (c.addr s).bind mem

/-- Value of a cell or immediate. -/
def DerefOrImm.eval (mem : Memory) (s : Registers) : DerefOrImm → Option Felt
  | .deref c => c.read mem s
  | .imm v => some (Felt.ofInt v)

/-- Instruction-level arithmetic. -/
def Operation.apply : Operation → Felt → Felt → Felt
  | .add => (· + ·)
  | .mul => (· * ·)

/-- Value of a `ResOperand`. -/
def ResOperand.eval (mem : Memory) (s : Registers) : ResOperand → Option Felt
  | .deref c => c.read mem s
  | .doubleDeref c k => (c.read mem s).bind fun p => (Casm.addr p.val k).bind mem
  | .imm v => some (Felt.ofInt v)
  | .binOp op a b => (a.read mem s).bind fun x => (b.eval mem s).map (op.apply x)

/-- `1` if `ap++`, else `0`. -/
def incApBy (b : Bool) : Nat := if b then 1 else 0

/-- The target of a jump: relative to `pc` modulo the prime, as the VM computes it, or absolute. -/
def jumpTarget (pc : Nat) (rel : Bool) (v : Felt) : Nat := if rel then (pc + v.val) % PRIME else v.val

/-- What one instruction does. -/
def Instr.Sem (ins : Instr) (mem : Memory) (s s' : Registers) : Prop :=
  match ins.body with
  | .assertEq a r =>
    (∃ x, a.read mem s = some x ∧ r.eval mem s = some x) ∧
    s'.pc = s.pc + ins.size ∧ s'.ap = s.ap + incApBy ins.incAp ∧ s'.fp = s.fp
  | .qm31 dst op lhs rhs =>
    (∃ x y z, lhs.read mem s = some x ∧ rhs.eval mem s = some y ∧ dst.read mem s = some z ∧
      Packed.Holds op.toRes x y z) ∧
    s'.pc = s.pc + ins.size ∧ s'.ap = s.ap + incApBy ins.incAp ∧ s'.fp = s.fp
  | .blake state count block last =>
    (∃ h m t p, state.read mem s = some h ∧ block.read mem s = some m ∧
      count.read mem s = some t ∧ mem s.ap = some p ∧ Blake.Holds mem last h m t p) ∧
    s'.pc = s.pc + ins.size ∧ s'.ap = s.ap + incApBy ins.incAp ∧ s'.fp = s.fp
  | .addAp r =>
    ∃ v, r.eval mem s = some v ∧
      s'.pc = s.pc + ins.size ∧ s'.ap = (s.ap + v.val) % PRIME ∧ s'.fp = s.fp
  | .jump t rel =>
    ∃ v, t.eval mem s = some v ∧
      s'.pc = jumpTarget s.pc rel v ∧ s'.ap = s.ap + incApBy ins.incAp ∧ s'.fp = s.fp
  | .jnz t c =>
    ∃ x, c.read mem s = some x ∧
      (x = 0 → s'.pc = s.pc + ins.size) ∧
      (x ≠ 0 → ∃ v, t.eval mem s = some v ∧ s'.pc = (s.pc + v.val) % PRIME) ∧
      s'.ap = s.ap + incApBy ins.incAp ∧ s'.fp = s.fp
  | .call t rel =>
    ∃ v, t.eval mem s = some v ∧
      mem s.ap = some (Felt.ofNat' s.fp) ∧ mem (s.ap + 1) = some (Felt.ofNat' (s.pc + ins.size)) ∧
      s'.pc = jumpTarget s.pc rel v ∧ s'.ap = s.ap + 2 ∧ s'.fp = s.ap + 2
  | .ret =>
    ∃ r f, CellRef.read mem s ⟨.fp, -1⟩ = some r ∧ CellRef.read mem s ⟨.fp, -2⟩ = some f ∧
      s'.pc = r.val ∧ s'.ap = s.ap ∧ s'.fp = f.val

/-! ## The bridge -/

theorem op1AddressOf_toOp1Addr (r : Register) (s : Registers) (op0 : Felt) (off : Int) :
    op1AddressOf r.toOp1Addr s op0 off = Casm.addr (s.base r) off := by
  cases r <;> rfl

theorem addr_pc_one (pc : Nat) : Casm.addr pc 1 = some (pc + 1) := by
  simp [Casm.addr]; omega

/-- The operand part of a step evaluates the `ResOperand` it was assembled from. -/
theorem ResOperand.eval_of_operands (r : ResOperand) {mem : Memory} {s : Registers}
    {op0 op1 : Felt} {op0A op1A : Nat}
    (hop0A : Casm.addr (s.base r.desc.op0Register) r.desc.off1 = some op0A)
    (hop0 : mem op0A = some op0)
    (hop1A : op1AddressOf r.desc.op1Addr s op0 r.desc.off2 = some op1A)
    (hop1 : mem op1A = some op1)
    (himm : ∀ v, r.desc.imm = some v → mem (s.pc + 1) = some (Felt.ofInt v)) :
    r.eval mem s = computeRes r.desc.res op0 op1 := by
  cases r with
  | deref c =>
    simp only [ResOperand.desc, op1AddressOf_toOp1Addr] at hop1A
    simp [ResOperand.eval, ResOperand.desc, CellRef.read, CellRef.addr, hop1A, hop1, computeRes]
  | doubleDeref c k =>
    simp only [ResOperand.desc, op1AddressOf] at hop0A hop1A
    simp [ResOperand.eval, ResOperand.desc, CellRef.read, CellRef.addr, hop0A, hop0, hop1A, hop1,
      computeRes]
  | imm v =>
    simp only [ResOperand.desc, op1AddressOf, addr_pc_one, Option.some.injEq] at hop1A himm
    subst hop1A
    have := himm v rfl
    rw [this] at hop1; cases hop1
    simp [ResOperand.eval, ResOperand.desc, computeRes]
  | binOp op a b =>
    cases b with
    | deref b =>
      simp only [ResOperand.desc, op1AddressOf_toOp1Addr] at hop0A hop1A
      cases op <;>
        simp [ResOperand.eval, ResOperand.desc, CellRef.read, CellRef.addr, DerefOrImm.eval, hop0A, hop0, hop1A,
          hop1, computeRes, Operation.toRes, Operation.apply]
    | imm v =>
      simp only [ResOperand.desc, op1AddressOf, addr_pc_one, Option.some.injEq] at hop0A hop1A himm
      subst hop1A
      have := himm v rfl
      rw [this] at hop1; cases hop1
      cases op <;>
        simp [ResOperand.eval, ResOperand.desc, CellRef.read, CellRef.addr, DerefOrImm.eval, hop0A, hop0,
          computeRes, Operation.toRes, Operation.apply]

/-- A jump operand evaluates to the second operand of the step. -/
theorem DerefOrImm.eval_of_op1 (t : DerefOrImm) {mem : Memory} {s : Registers}
    {op0 op1 : Felt} {op1A : Nat}
    (hop1A : op1AddressOf t.toRes.desc.op1Addr s op0 t.toRes.desc.off2 = some op1A)
    (hop1 : mem op1A = some op1)
    (himm : ∀ v, t.toRes.desc.imm = some v → mem (s.pc + 1) = some (Felt.ofInt v)) :
    t.eval mem s = some op1 := by
  cases t with
  | deref d =>
    simp only [DerefOrImm.toRes, ResOperand.desc, op1AddressOf_toOp1Addr] at hop1A
    simp [DerefOrImm.eval, CellRef.read, CellRef.addr, hop1A, hop1]
  | imm v =>
    simp only [DerefOrImm.toRes, ResOperand.desc, op1AddressOf, addr_pc_one,
      Option.some.injEq] at hop1A himm
    subst hop1A
    rw [himm v rfl] at hop1; cases hop1; rfl

/-- Reading back the instruction word: the loaded word decodes to the assembled instruction. -/
theorem fetch_decode {mem : Memory} {pc : Nat} {ins : Instr} {w : Felt} {i : Instruction}
    (hl : Loaded mem pc ins.words) (hf : mem pc = some w) (hd : decode w.val = some i) :
    i = ins.repr.1 := by
  have h0 := hl 0 (by simp [Instr.words])
  simp only [Nat.add_zero, Instr.words, List.getElem_cons_zero] at h0
  rw [hf] at h0; cases h0
  have hlt := encode_lt_prime ins.repr.1
  rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
    decode_encode _ ins.repr_wellFormed] at hd
  cases hd; rfl

/-- The immediate, if any, is the word after the instruction. -/
theorem loaded_imm {mem : Memory} {pc : Nat} {ins : Instr} (hl : Loaded mem pc ins.words) :
    ∀ v, ins.repr.2 = some v → mem (pc + 1) = some (Felt.ofInt v) := by
  intro v hv
  have h1 := hl 1 (by simp [Instr.words, hv])
  simpa [Instr.words, hv] using h1

/-- The offsets of a valid instruction are 16-bit. -/
theorem Instr.offsetOk_of_valid {ins : Instr} (hv : ins.valid = true) :
    ∀ x ∈ ins.rawOffsets, offsetOk x = true := by
  simp only [Instr.valid, Bool.and_eq_true, List.all_eq_true] at hv
  exact hv.1

/-- **Bridge.** Every VM step from a state whose pc holds the bytecode of a valid `ins` does
what `Instr.Sem` says. -/
theorem Instr.sem_of_step {ins : Instr} {mem : Memory} {s s' : Registers}
    (hv : ins.valid = true) (hl : Loaded mem s.pc ins.words) (h : Step mem s s') :
    ins.Sem mem s s' := by
  have hok := Instr.offsetOk_of_valid hv
  cases h with
  | mk fetch dec ext dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts hpc hap hfp =>
  rename_i w i o dstA op0A op1A
  have hi := fetch_decode hl fetch dec
  subst hi
  have himm := loaded_imm hl
  have hsize := ins.size_eq
  rcases ins with ⟨body, inc⟩
  cases body with
  | assertEq a r =>
    have h0 := Offset.val_ofInt (hok a.offset (by simp [Instr.rawOffsets]))
    have h1 := Offset.val_ofInt (hok r.desc.off1 (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (hok r.desc.off2 (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h0, h1, h2, op1Address] at *
    simp only [vmRes] at resDef
    have hev := r.eval_of_operands op0Addr op0Val op1Addr op1Val himm
    simp only [opcodeHolds] at asserts
    refine ⟨⟨o.dst, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [CellRef.read, CellRef.addr, dstAddr, dstVal]
    · rw [hev, ← resDef, asserts]
    · rw [hsize]; simp only [nextPc, Option.some.injEq] at hpc; exact hpc.symm
    · revert hap; cases inc <;> simp [nextAp, incApUpdate, incApBy] <;> exact fun h => h.symm
    · simp only [nextFp] at hfp; exact hfp.symm
  | qm31 dst op a b =>
    have h0 := Offset.val_ofInt (hok dst.offset (by simp [Instr.rawOffsets]))
    have h1 := Offset.val_ofInt (hok a.offset (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (hok b.toRes.desc.off2 (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h0, h1, h2, op1Address] at *
    simp only [extensionHolds] at ext
    refine ⟨⟨o.op0, o.op1, o.dst, ?_, ?_, ?_, ext.2.2.2⟩, ?_, ?_, ?_⟩
    · simp [CellRef.read, CellRef.addr, op0Addr, op0Val]
    · exact b.eval_of_op1 op1Addr op1Val himm
    · simp [CellRef.read, CellRef.addr, dstAddr, dstVal]
    · rw [hsize]; simp only [nextPc, Option.some.injEq] at hpc; exact hpc.symm
    · revert hap; cases inc <;> simp [nextAp, incApUpdate, incApBy] <;> exact fun h => h.symm
    · simp only [nextFp] at hfp; exact hfp.symm
  | blake state count block last =>
    have h0 := Offset.val_ofInt (hok count.offset (by simp [Instr.rawOffsets]))
    have h1 := Offset.val_ofInt (hok state.offset (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (hok block.offset (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h0, h1, h2, op1Address, op1AddressOf_toOp1Addr] at *
    have result : ∃ p, mem s.ap = some p ∧ Blake.Holds mem last o.op0 o.op1 o.dst p := by
      cases last <;> simp only [extensionHolds, Bool.false_eq_true, ↓reduceIte, blakeStep] at ext <;>
        exact ext.2.2.2.2
    obtain ⟨p, hp, out⟩ := result
    refine ⟨⟨o.op0, o.op1, o.dst, p, ?_, ?_, ?_, hp, out⟩, ?_, ?_, ?_⟩
    · simp [CellRef.read, CellRef.addr, op0Addr, op0Val]
    · simp [CellRef.read, CellRef.addr, op1Addr, op1Val]
    · simp [CellRef.read, CellRef.addr, dstAddr, dstVal]
    · rw [hsize]; simp only [nextPc, Option.some.injEq] at hpc; exact hpc.symm
    · revert hap; cases inc <;> simp [nextAp, incApUpdate, incApBy] <;> exact fun h => h.symm
    · simp only [nextFp] at hfp; exact hfp.symm
  | addAp r =>
    have h1 := Offset.val_ofInt (hok r.desc.off1 (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (hok r.desc.off2 (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h1, h2, op1Address] at *
    simp only [vmRes] at resDef
    have hev := r.eval_of_operands op0Addr op0Val op1Addr op1Val himm
    have hres : o.res ≠ none := by
      intro hn; simp [nextAp, hn] at hap
    obtain ⟨v, hvres⟩ := Option.ne_none_iff_exists'.mp hres
    refine ⟨v, by rw [hev, ← resDef, hvres], ?_, ?_, ?_⟩
    · rw [hsize]; simp only [nextPc, Option.some.injEq] at hpc; exact hpc.symm
    · simp [nextAp, hvres] at hap; exact hap.symm
    · simp only [nextFp] at hfp; exact hfp.symm
  | jump t rel =>
    have h2 := Offset.val_ofInt (hok t.toRes.desc.off2 (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h2, op1Address] at *
    have hev := t.eval_of_op1 op1Addr op1Val himm
    simp only [vmRes, computeRes] at resDef
    refine ⟨o.op1, hev, ?_, ?_, ?_⟩
    · cases rel <;> simp_all [nextPc, jumpTarget]
    · revert hap; cases inc <;> simp [nextAp, incApUpdate, incApBy] <;> exact fun h => h.symm
    · simp only [nextFp] at hfp; exact hfp.symm
  | jnz t c =>
    have h0 := Offset.val_ofInt (hok c.offset (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (hok t.toRes.desc.off2 (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h0, h2, op1Address] at *
    have hev := t.eval_of_op1 op1Addr op1Val himm
    refine ⟨o.dst, by simp [CellRef.read, CellRef.addr, dstAddr, dstVal], ?_, ?_, ?_, ?_⟩
    · intro hz
      rw [hsize]; simp [nextPc, hz] at hpc; exact hpc.symm
    · intro hnz
      refine ⟨o.op1, hev, ?_⟩
      simp [nextPc, hnz] at hpc; exact hpc.symm
    · revert hap; cases inc <;> simp [nextAp, incApUpdate, incApBy] <;> exact fun h => h.symm
    · simp only [nextFp] at hfp; exact hfp.symm
  | call t rel =>
    have h0 := Offset.val_ofInt (show offsetOk 0 = true by decide)
    have h1 := Offset.val_ofInt (show offsetOk 1 = true by decide)
    have h2 := Offset.val_ofInt (hok t.toRes.desc.off2 (by simp [Instr.rawOffsets]))
    simp only [Instr.repr, mkInstruction, h0, h1, h2, op1Address, Registers.base] at *
    have hd : dstA = s.ap := by simp [Casm.addr] at dstAddr; omega
    have h0' : op0A = s.ap + 1 := by simp [Casm.addr] at op0Addr; omega
    subst hd h0'
    have hev := t.eval_of_op1 op1Addr op1Val himm
    simp only [opcodeHolds] at asserts
    obtain ⟨ad, ao⟩ := asserts
    simp only [vmRes, computeRes] at resDef
    refine ⟨o.op1, hev, by rw [dstVal, ad], ?_, ?_, ?_, ?_⟩
    · rw [op0Val, ao, hsize]
    · cases rel <;> simp_all [nextPc, jumpTarget]
    · simp only [nextAp, Option.some.injEq] at hap; exact hap.symm
    · simp only [nextFp] at hfp; exact hfp.symm
  | ret =>
    have hm1 := Offset.val_ofInt (show offsetOk (-1) = true by decide)
    have hm2 := Offset.val_ofInt (show offsetOk (-2) = true by decide)
    simp only [Instr.repr, mkInstruction, hm1, hm2, op1Address, op1AddressOf,
      Registers.base] at *
    simp only [vmRes, computeRes] at resDef
    refine ⟨o.op1, o.dst, ?_, ?_, ?_, ?_, ?_⟩
    · simp [CellRef.read, CellRef.addr, Registers.base, op1Addr, op1Val]
    · simp [CellRef.read, CellRef.addr, Registers.base, dstAddr, dstVal]
    · simp_all [nextPc]
    · simp only [nextAp, Option.some.injEq] at hap; exact hap.symm
    · simp only [nextFp] at hfp; exact hfp.symm

end HairyCairoSpec.Casm
