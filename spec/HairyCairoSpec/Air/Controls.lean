import HairyCairoSpec.Air.Bridge

/-!
# Where the two step relations differ

Each condition of `Step.to_casm` is dropped in turn. The allowed step exists, and `Casm.Step` has no
successor at all. The last section checks that `Air.Step` is neither empty nor trivial.
-/

namespace HairyCairoSpec.Air.Controls

open HairyCairoSpec.Casm (Instruction Offset Registers decode encode)

/-- One instruction at address 100. Every other cell holds `v`. -/
def cell (w : Nat) (v : Felt) : Memory := fun a => if a = 100 then Felt.ofNat' w else v

/-- Registers in the middle of nowhere. -/
def here : Registers := ⟨100, 10, 10⟩

/-- `jmp abs [ap + 1]`, the base of the examples. -/
def jump : Instruction where
  off0 := .ofInt (-1)
  off1 := .ofInt (-1)
  off2 := .ofInt 1
  dstRegister := .fp
  op0Register := .fp
  op1Addr := .ap
  res := .op1
  pcUpdate := .jump
  apUpdate := .regular
  opcode := .nop
  opcodeExtension := .stone

/-- `[fp] = [ap + 1]`. -/
def assign : Instruction :=
  { jump with off0 := .ofInt 0, off1 := .ofInt 0, pcUpdate := .regular, opcode := .assertEq }

/-! ## Undefined registers are free -/

/-- If the source gives no next `pc`, every `pc` is possible. -/
theorem free_pc {m : Memory} {s t : State} {i : Word} (fetch : m s.pc = Felt.ofNat' i.toNat)
    (undefined : i.nextPc m s = none) (next : i.Next m s t) (x : Felt) :
    Step m s { t with pc := x } :=
  .cpu i fetch ⟨by rw [undefined]; trivial, next.2⟩

/-- The same for `ap`. -/
theorem free_ap {m : Memory} {s t : State} {i : Word} (fetch : m s.pc = Felt.ofNat' i.toNat)
    (undefined : i.nextAp m s = none) (next : i.Next m s t) (x : Felt) :
    Step m s { t with ap := x } :=
  .cpu i fetch ⟨next.1, by rw [undefined]; trivial, next.2.2⟩

/-- The same for `fp`. -/
theorem free_fp {m : Memory} {s t : State} {i : Word} (fetch : m s.pc = Felt.ofNat' i.toNat)
    (undefined : i.nextFp m s = none) (next : i.Next m s t) (x : Felt) :
    Step m s { t with fp := x } :=
  .cpu i fetch ⟨next.1, next.2.1, by rw [undefined]; trivial, next.2.2.2⟩

/-! ## The word must decode -/

/-- Both jump flags. -/
def twoJumps : Word := { Word.of jump with pcJumpRel := true }

/-- With two jump flags the prover chooses the next `pc`. -/
theorem two_jumps (x : Felt) : Step (cell twoJumps.toNat 0) (.of here) ⟨x, 10, 10⟩ ∧
    ¬ ∃ t, Casm.Step (cell twoJumps.toNat 0).lower here t := by
  constructor
  · exact free_pc (s := .of here) (t := ⟨0, 10, 10⟩) (i := twoJumps) (by decide) rfl
      ⟨trivial, rfl, rfl, trivial⟩ x
  · rintro ⟨t, st⟩
    obtain ⟨-, i, dec, -⟩ := Step.of_lower st
    have none : decode (cell twoJumps.toNat 0 (State.of here).pc).val = none := by decide
    cases none.symm.trans dec

/-- Both opcodes that move `fp`. -/
def callRet : Word := { Word.of jump with opcodeCall := true, opcodeRet := true }

/-- With `call` and `ret` together, `ap` and `fp` are free, and no return address is checked. -/
theorem call_ret (x y : Felt) : Step (cell callRet.toNat 7) (.of here) ⟨7, x, y⟩ ∧
    ¬ ∃ t, Casm.Step (cell callRet.toNat 7).lower here t := by
  constructor
  · have pc : Agrees (callRet.nextPc (cell callRet.toNat 7) (.of here)) 7 := by decide
    exact .cpu callRet (by decide) ⟨pc, trivial, trivial, trivial⟩
  · rintro ⟨t, st⟩
    obtain ⟨-, i, dec, -⟩ := Step.of_lower st
    have none : decode (cell callRet.toNat 7 (State.of here).pc).val = none := by decide
    cases none.symm.trans dec

/-- A conditional jump with the flag of a sum. -/
def jnzSum : Word := { Word.of jump with pcJumpAbs := false, pcJnz := true, resAdd := true }

/-- Not every rejected word is ambiguous. This one has a single next state, and `Casm.decode` still
refuses it. The condition is sufficient for a unique state, not necessary. -/
theorem jnz_sum : (∀ b, Step (cell jnzSum.toNat 0) (.of here) b ↔ b = ⟨101, 10, 10⟩) ∧
    ¬ ∃ t, Casm.Step (cell jnzSum.toNat 0).lower here t := by
  have none : decode (cell jnzSum.toNat 0 (State.of here).pc).val = none := by decide
  refine ⟨fun b => ⟨?_, ?_⟩, ?_⟩
  · intro st
    cases st with
    | cpu i fetch next =>
      have eq : i = jnzSum := by
        have := congrArg Fin.val fetch
        have small := i.toNat_lt
        rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)] at this
        apply Word.toNat_inj
        rw [← this]
        decide
      subst eq
      exact State.ext next.1.symm next.2.1.symm next.2.2.1.symm
    | ext dec => cases none.symm.trans dec
    | wide dec => cases none.symm.trans dec
  · rintro rfl
    exact .cpu jnzSum (by decide) ⟨by decide, by decide, by decide, trivial⟩
  · rintro ⟨t, st⟩
    obtain ⟨-, i, dec, -⟩ := Step.of_lower st
    cases none.symm.trans dec

/-! ## The instruction must be determined

These words decode. `Casm.decode` therefore does not exclude every ambiguous instruction. -/

/-- `jmp rel [ap + 1] if [fp - 1] != 0` that also compares. -/
def jnzAssert : Instruction :=
  { jump with res := .unconstrained, pcUpdate := .jnz, opcode := .assertEq }

/-- A conditional jump that also asserts an equality is allowed, and asserts nothing. -/
theorem jnz_assert : decode (encode jnzAssert) = some jnzAssert ∧
    Step (cell (encode jnzAssert) 0) (.of here) ⟨101, 10, 10⟩ ∧
    ¬ ∃ t, Casm.Step (cell (encode jnzAssert) 0).lower here t := by
  have dec : decode (encode jnzAssert) = some jnzAssert := by decide
  refine ⟨dec, .cpu (.of jnzAssert) (by decide) ⟨by decide, by decide, by decide, trivial⟩, ?_⟩
  rintro ⟨t, st⟩
  obtain ⟨-, i, dec', det, -⟩ := Step.of_lower st
  have : decode (cell (encode jnzAssert) 0 (State.of here).pc).val = some jnzAssert := by decide
  cases this.symm.trans dec'
  exact absurd det (by decide)

/-- The same jump with `ap += res`. -/
def jnzAdd : Instruction :=
  { jump with res := .unconstrained, pcUpdate := .jnz, apUpdate := .add }

/-- Here the prover chooses `ap`. -/
theorem jnz_add (x : Felt) : decode (encode jnzAdd) = some jnzAdd ∧
    Step (cell (encode jnzAdd) 0) (.of here) ⟨101, x, 10⟩ ∧
    ¬ ∃ t, Casm.Step (cell (encode jnzAdd) 0).lower here t := by
  have pc : Agrees ((Word.of jnzAdd).nextPc (cell (encode jnzAdd) 0) (.of here)) 101 := by decide
  have fp : Agrees ((Word.of jnzAdd).nextFp (cell (encode jnzAdd) 0) (.of here)) 10 := by decide
  refine ⟨by decide, .cpu (.of jnzAdd) (by decide) ⟨pc, trivial, fp, trivial⟩, ?_⟩
  rintro ⟨t, st⟩
  obtain ⟨-, i, dec', det, -⟩ := Step.of_lower st
  have : decode (cell (encode jnzAdd) 0 (State.of here).pc).val = some jnzAdd := by decide
  cases this.symm.trans dec'
  exact absurd det (by decide)

/-! ## No operand below zero -/

/-- An allowed step to the next instruction, whose word is determined, without a successor. -/
def Below (i : Instruction) (s : Registers) : Prop :=
  decode (encode i) = some i ∧ Determined i ∧
    Step (cell (encode i) 0) (.of s) ⟨101, Felt.ofNat' s.ap, Felt.ofNat' s.fp⟩ ∧
    ¬ ∃ t, Casm.Step (cell (encode i) 0).lower s t

theorem below_of {i : Instruction} {s : Registers} (at_ : s.pc = 100)
    (dec : decode (encode i) = some i) (det : Determined i)
    (step : Step (cell (encode i) 0) (.of s) ⟨101, Felt.ofNat' s.ap, Felt.ofNat' s.fp⟩)
    (low : ¬ Above (cell (encode i) 0) i s) : Below i s := by
  refine ⟨dec, det, step, ?_⟩
  rintro ⟨t, st⟩
  obtain ⟨-, j, dec', -, above⟩ := Step.of_lower st
  have val : (cell (encode i) 0 (State.of s).pc).val = encode i := by
    have : (State.of s).pc = 100 := by simp only [State.of, at_]; rfl
    rw [this]
    simp only [cell, ite_true, Felt.val_ofNat', Nat.mod_eq_of_lt (Casm.encode_lt_prime i)]
  rw [val, dec] at dec'
  cases dec'
  exact low above

/-- `[fp - 1] = [ap + 1]` at `fp = 0` reads the cell `PRIME - 1`. -/
theorem below_dst : Below { assign with off0 := .ofInt (-1) } ⟨100, 10, 0⟩ :=
  below_of rfl (by decide) (by decide)
    (.cpu (.of { assign with off0 := .ofInt (-1) }) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩)
    fun h => absurd h.dst (by decide)

/-- The first operand is read even if the result does not use it. -/
theorem below_op0 : Below { assign with off1 := .ofInt (-1) } ⟨100, 10, 0⟩ :=
  below_of rfl (by decide) (by decide)
    (.cpu (.of { assign with off1 := .ofInt (-1) }) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩)
    fun h => absurd h.op0 (by decide)

/-- `[fp] = [ap - 1]` at `ap = 0`. -/
theorem below_op1 : Below { assign with off2 := .ofInt (-1) } ⟨100, 0, 10⟩ :=
  below_of rfl (by decide) (by decide)
    (.cpu (.of { assign with off2 := .ofInt (-1) }) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩)
    fun h => absurd h.op1 (by decide)

/-- `[fp] = [[fp] - 1]` with a pointer of zero. All registers are well above zero: the pointer is
a cell, so bounds on registers do not exclude this case. -/
theorem below_pointer : Below { assign with off2 := .ofInt (-1), op1Addr := .op0 } here :=
  below_of rfl (by decide) (by decide)
    (.cpu (.of { assign with off2 := .ofInt (-1), op1Addr := .op0 }) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩)
    fun h => absurd h.op1 (by decide)

/-! ## The upper end of the field -/

/-- The last address of the field, with `ap` there too. -/
def last : State := ⟨Felt.ofInt (-1), Felt.ofInt (-1), 10⟩

/-- `assign` with `ap++`, at the last address. -/
def lastMemory : Memory := fun a =>
  if a = Felt.ofInt (-1) then Felt.ofNat' (encode { assign with apUpdate := .add1 }) else 0

/-- `pc` and `ap` wrap to zero. `Casm.Step` moves to `PRIME` instead: `Step.to_casm` applies, but no
step joins the canonical registers. -/
theorem past_prime : Step lastMemory last ⟨0, 0, 10⟩ ∧
    Casm.Step lastMemory.lower last.regs ⟨PRIME, PRIME, 10⟩ ∧
    ¬ Casm.Step lastMemory.lower last.regs (State.regs ⟨0, 0, 10⟩) := by
  have st : Step lastMemory last ⟨0, 0, 10⟩ :=
    .cpu (.of { assign with apUpdate := .add1 }) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩
  have big : Casm.Step lastMemory.lower last.regs ⟨PRIME, PRIME, 10⟩ :=
    .mk (w := lastMemory (Felt.ofInt (-1))) (i := { assign with apUpdate := .add1 })
      (o := ⟨0, 0, 0, some 0⟩) (dstA := 10) (op0A := 10) (op1A := PRIME)
      (by decide) (by decide) trivial (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl (by decide) (by decide) (by decide)
  refine ⟨st, big, fun canonical => ?_⟩
  have := congrArg Registers.pc (big.det canonical)
  exact absurd this (by decide)

/-! ## The relation itself -/

/-- The conditions hold together on an ordinary instruction, and give the step of `Casm.Step`. -/
theorem applies : ∃ t, Casm.Step (cell (encode assign) 0).lower here t ∧
    State.of t = ⟨101, 10, 10⟩ :=
  Step.to_casm (i := assign)
    (.cpu (.of assign) (by decide) ⟨by decide, by decide, by decide, by decide⟩)
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (by decide)

/-- A false equality has no next state. -/
theorem refuted (b : State) :
    ¬ Step (fun a => if a = 10 then 1 else cell (encode assign) 0 a) (.of here) b := by
  intro st
  obtain ⟨t, st, -⟩ := st.to_casm (i := assign) (by decide) (by decide)
    ⟨by decide, by decide, by decide⟩ (by decide)
  cases st with
  | @mk w i o dstA op0A op1A fetch dec ext dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef
      asserts pc ap fp =>
    cases (show _ = w from Option.some.inj fetch)
    have : i = assign := Option.some.inj (dec.symm.trans (by decide))
    subst this
    obtain ⟨e0, -, e2, -⟩ := operands_eq dstAddr op0Addr dstVal op0Val op1Addr op1Val
    have eq : o.res = some o.dst := asserts
    rw [resDef] at eq
    have : o.op1 = o.dst := Option.some.inj eq
    rw [e0, e2] at this
    exact absurd this (by decide)

/-- A cell from `2^65` holds no instruction of either kind. -/
theorem no_instruction (b : State) : ¬ Step (cell (2 ^ 65) 0) (.of here) b := by
  intro st
  cases st with
  | cpu i fetch =>
    have := congrArg Fin.val fetch
    have small := i.toNat_lt
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)] at this
    have val : (cell (2 ^ 65) 0 (State.of here).pc).val = 2 ^ 65 := by decide
    omega
  | ext dec =>
    have none : decode (cell (2 ^ 65) 0 (State.of here).pc).val = none := by decide
    cases none.symm.trans dec
  | wide dec =>
    have none : decode (cell (2 ^ 65) 0 (State.of here).pc).val = none := by decide
    cases none.symm.trans dec

/-- `[fp] = [fp] + [ap + 1]` over packed elements. -/
def packed : Instruction :=
  { assign with res := .add, opcodeExtension := .qm31 }

/-- An extended instruction steps, and the converse covers it. -/
theorem packed_applies : ∃ t, Casm.Step (cell (encode packed) 0).lower here t ∧
    State.of t = ⟨101, 10, 10⟩ := by
  have dec : decode (cell (encode packed) 0 (State.of here).pc).val = some packed := by decide
  refine Step.to_casm (i := packed) ?_ dec (by decide) ⟨by decide, by decide, by decide⟩
    (by decide)
  exact .ext dec ⟨rfl, .inl rfl⟩
    ⟨rfl, by decide, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, by decide, by decide, by
      show (_ : Felt) = _
      decide⟩

/-! ## Wide registers at an extended instruction -/

/-- `packed` in a memory whose other cells hold no packed element. -/
def wideMemory : Memory := cell (encode packed) (Felt.ofNat' (2 ^ 200))

/-- `fp` is six below the modulus of S-two. -/
def wideState : Registers := ⟨100, 10, 2 ^ 31 - 6⟩

/-- **`Near` is necessary.** The word decodes, is determined, and no operand lies below zero. The model
allows every next state, and `Casm.Step` has none. A row of S-two can really read other cells there: see
`wrapped_row` in tools/vm_agreement. -/
theorem wide (b : State) : Step wideMemory (.of wideState) b ∧
    decode (wideMemory (State.of wideState).pc).val = some packed ∧ Determined packed ∧
    Above wideMemory packed wideState ∧ ¬ Near packed wideState ∧
    ¬ ∃ t, Casm.Step wideMemory.lower wideState t := by
  have dec : decode (wideMemory (State.of wideState).pc).val = some packed := by decide
  refine ⟨.wide dec (by decide) (by decide), dec, by decide, ⟨by decide, by decide, by decide⟩,
    by decide, ?_⟩
  rintro ⟨t, st⟩
  cases st with
  | @mk w i o dstA op0A op1A fetch dec' ext dstAddr op0Addr dstVal op0Val op1Addr op1Val =>
    cases (show _ = w from Option.some.inj fetch)
    cases dec.symm.trans dec'
    obtain ⟨e0, e1, e2, -⟩ := operands_eq dstAddr op0Addr dstVal op0Val op1Addr op1Val
    obtain ⟨-, -, -, a, b, ha, -⟩ := (extension_iff (by decide) e0 e1 e2).mp ext
    have big : (wideMemory.at ((State.of wideState).base packed.op0Register) packed.off1).val =
        2 ^ 200 := by decide
    have small : a.pack.val < 2 ^ 144 := by
      have := a.x.a.isLt; have := a.x.b.isLt; have := a.y.a.isLt; have := a.y.b.isLt
      refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      simp only [Casm.Packed.modulus] at *
      omega
    rw [ha] at big
    omega

end HairyCairoSpec.Air.Controls
