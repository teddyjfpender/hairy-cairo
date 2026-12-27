import VMAgreement.Exact

/-!
# The exact difference between one step of the two machines

`step_exact` is two-sided. On assigned cells, the dispatcher of cairo-vm-lean for cairo-vm 4.0.0
(`Dispatch.Transition`) goes from `r` to `t` if and only if `Casm.Step` does, on every flat memory that covers the
cells, and the step is `Segmented.Typed`. The clauses of `Typed` never compare numbers. `Needed` shows for each
clause that it cannot be left out.
-/

namespace VMAgreement

open HairyCairoSpec
open HairyCairoSpec.Casm.Segmented (Typed typed_iff)
open CairoVM (Address Store Value DecodedInstruction MachineState ExecutionProfile)
open CairoVM.Execution
open CairoVM.Execution.Base (RegistersValid Op1At OperandsIn ResultRule Asserts FpRule ApRule PcRule Operands)

variable {β : Bases} {m : Store} {mem : Casm.Memory} {r t : CairoVM.Registers} {i : DecodedInstruction}
  {o : Operands} {res : Option Value}

/-! ## Blake2s blocks -/

theorem numbers_iff {a : Address} {n : Nat} : (view m.read).numbers (cell (.relocatable a)) n = true ↔
    ∀ j < n, ∃ x, m.read (CairoVM.Execution.Blake.atOffset a j) = some (.felt x) := by
  change ((List.range n).all fun j => _) = true ↔ _
  rw [List.all_eq_true]
  refine forall_congr' fun j => ?_
  rw [List.mem_range]
  refine imp_congr_right fun _ => ?_
  change (((m.read (CairoVM.Execution.Blake.atOffset a j)).map cell).any (·.kind == none)) = true ↔ _
  cases m.read (CairoVM.Execution.Blake.atOffset a j) with
  | none => simp
  | some v => cases v <;> simp [cell, Casm.Segmented.Cell.kind]

/-- The 32-bit words of a flat block, as cairo-vm-lean writes them. -/
def lift32 {n : Nat} (v : Vector Casm.Blake.Word n) : Vector UInt32 n := v.map UInt32.ofBitVec

theorem words_lift {n : Nat} (v : Vector Casm.Blake.Word n) : Blake.words (lift32 v) = v := by
  apply Vector.ext
  intro j lt
  simp [Blake.words, lift32]

theorem words_of_flat (fits : Fits β) (cover : Covers β m.read mem) {a : Address} (valid : a.Valid64) {n : Nat}
    {ws : Vector UInt32 n} (numbers : (view m.read).numbers (cell (.relocatable a)) n = true)
    (flat : Casm.Blake.Words mem (val β (.relocatable a)) (Blake.words ws)) :
    CairoVM.Execution.Blake.WordsAt m a ws := by
  intro j
  obtain ⟨x, read⟩ := numbers_iff.mp numbers j j.isLt
  refine ⟨(Store.valid_of_read read).1, ?_⟩
  obtain ⟨v, hv, eq⟩ := flat j
  rw [fits.loc_val valid.2.2] at hv
  have there := cover _ _ read
  rw [show loc β (CairoVM.Execution.Blake.atOffset a j) = loc β a + j.val from (Nat.add_assoc ..).symm] at there
  obtain rfl : v = x := Option.some.inj (hv.symm.trans there)
  rw [read]
  refine congrArg (fun y => some (Value.felt y)) (Fin.ext ?_)
  have small : ws[j].toNat < PRIME := Nat.lt_trans ws[j].toNat_lt (by decide)
  change v.val = (Felt.ofNat' ws[j].toNat).val
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt small, eq]
  simp [Blake.words, Vector.get]

theorem numbers_of_words {a : Address} {n : Nat} {ws : Vector UInt32 n}
    (h : CairoVM.Execution.Blake.WordsAt m a ws) :
    (view m.read).numbers (cell (.relocatable a)) n = true :=
  numbers_iff.mpr fun j lt => ⟨_, (h ⟨j, lt⟩).2⟩

/-! ## Operand values -/

theorem read_valid (ops : OperandsIn m r i o) : o.dst.Valid64 ∧ o.op0.Valid64 ∧ o.op1.Valid64 := by
  obtain ⟨_, _, _, -, -, hd, h0, -, h1⟩ := ops
  exact ⟨(Store.valid_of_read hd).2, (Store.valid_of_read h0).2, (Store.valid_of_read h1).2⟩

/-- The flat operands are the typed ones. -/
theorem flat_operands (fits : Fits β) (cover : Covers β m.read mem) (ops : OperandsIn m r i o)
    {c : Casm.Operands} {dA aA bA : Nat}
    (dAt : Casm.addr ((regs β r).base (instr i).dstRegister) (instr i).off0.val = some dA)
    (aAt : Casm.addr ((regs β r).base (instr i).op0Register) (instr i).off1.val = some aA)
    (dV : mem dA = some c.dst) (aV : mem aA = some c.op0)
    (bAt : Casm.op1Address (instr i) (regs β r) c.op0 = some bA) (bV : mem bA = some c.op1) :
    c.dst = val β o.dst ∧ c.op0 = val β o.op0 ∧ c.op1 = val β o.op1 := by
  obtain ⟨ad, a0, a1, offD, off0, readD, read0, off1, read1⟩ := ops
  have e1 : dA = loc β ad := by
    refine Option.some.inj (dAt.symm.trans ?_)
    rw [← addr_offset offD]
    cases h : i.dstRegister <;> simp only [instr, h] <;> rfl
  have e2 : aA = loc β a0 := by
    refine Option.some.inj (aAt.symm.trans ?_)
    rw [← addr_offset off0]
    cases h : i.op0Register <;> simp only [instr, h] <;> rfl
  subst e1 e2
  have op0 := Option.some.inj (aV.symm.trans (cover _ _ read0))
  rw [op0] at bAt
  cases Option.some.inj (bAt.symm.trans (op1_flat fits (Store.valid_of_read read0).2 off1))
  exact ⟨Option.some.inj (dV.symm.trans (cover _ _ readD)), op0, Option.some.inj (bV.symm.trans (cover _ _ read1))⟩

/-- The second operand address of a packed operation, as cairo-vm-lean computes it. -/
theorem op1_ok {a0 a1 : Address} {v : Value} (ne : i.op1Addr ≠ .op0) (h : Op1At r i v a1)
    (w : Option Value) : Base.op1Address r i a0 w = .ok a1 := by
  unfold Op1At at h
  unfold Base.op1Address
  cases k : i.op1Addr <;> simp only [k] at h <;> simp only
  · exact (ne k).elim
  · rw [if_pos h.1]; exact (Base.offsetAddress_ok_iff ..).mpr h.2
  · exact (Base.offsetAddress_ok_iff ..).mpr h
  · exact (Base.offsetAddress_ok_iff ..).mpr h

/-! ## Both directions -/

/-- A step of cairo-vm-lean satisfies every clause. -/
theorem typed_of_step {p : ExecutionProfile} (step : Dispatch.Transition p ⟨r, m⟩ ⟨t, m⟩) :
    Typed (enabled p) (view m.read) (state r) (state t) := by
  obtain ⟨⟨i, fetch, cls⟩, i', fetch', sup, rule⟩ := step
  cases fetch.symm.trans fetch'
  obtain ⟨w, word, ok, enc⟩ := CairoVM.Execution.Blake.fetched_of_fetch fetch
  have shape : (instr i).dedicated = true := (dedicated_iff i).trans cls
  have dec := ((decode_iff w.val (instr i)).mp ⟨i, (CairoVM.decodeInstruction_ok_iff ..).mpr ⟨ok, enc⟩, rfl⟩).1
  have on : enabled p (instr i).opcodeExtension = true := (enabled_instr p i).trans sup
  have finish : ∀ {o : Operands}, RegistersValid r → OperandsIn m r i o →
      Casm.Segmented.operandClauses (view m.read) (instr i) (state r) (state t) (cell o.dst) (cell o.op0)
        (cell o.op1) = [] → Typed (enabled p) (view m.read) (state r) (state t) := by
    intro o valid ops clauses
    obtain ⟨hd, h0, q, hq, h1⟩ := (operands_iff valid (fun e => (class_facts shape).1 (by simp only [instr, e])) (read_valid ops).2.1).mp ops
    exact typed_iff.mpr ⟨w, instr i, _, _, _, q, view_some.mpr word, dec, shape, on, hd, h0, hq, h1, clauses⟩
  have same {j : DecodedInstruction} {w' : CairoVM.Felt} (word' : m.read r.pc = some (.felt w')) (ok' : j.Valid)
      (enc' : j.encode = w'.val) : j = i := by
    cases Value.felt.inj (Option.some.inj (word.symm.trans word'))
    exact Except.ok.inj (((CairoVM.decodeInstruction_ok_iff ..).mpr ⟨ok', enc'⟩).symm.trans
      ((CairoVM.decodeInstruction_ok_iff ..).mpr ⟨ok, enc⟩))
  have block (last : Bool) (tag : i.opcodeExtension = CairoVM.Execution.Blake.blockExtension last)
      (valid : RegistersValid r) (effect : CairoVM.Execution.Blake.DecodedEffect last ⟨r, m⟩ ⟨t, m⟩ i) :
      Typed (enabled p) (view m.read) (state r) (state t) := by
    obtain ⟨o, res, ops, blk, result, asserts, fp, ap, pc⟩ := effect
    obtain ⟨-, -, -, pcs, aps, fps, -⟩ := CairoVM.Execution.Blake.valid_flags ok tag
    obtain ⟨count, a, b, c, h, msg, hd, h0, h1, readH, readM, readO, -, written, -⟩ := blk
    have ext : (instr i).opcodeExtension ≠ .qm31 := by
      cases last <;> simp [instr, tag, CairoVM.Execution.Blake.blockExtension]
    refine finish valid ops (clauses_of_rules (fun _ => result) (fun e => (ext e).elim) (fun _ => ?_)
      (regular_valid valid pcs aps fps fp ap pc) asserts fp ap pc)
    refine ⟨by rw [hd]; rfl, by rw [h0]; exact numbers_of_words readH, by rw [h1]; exact numbers_of_words readM, ?_⟩
    have out : view m.read ⟨1, r.ap⟩ = some (cell (.relocatable c)) := view_some.mpr readO
    rw [out]
    exact numbers_of_words written
  cases tag : i.opcodeExtension <;> rw [tag] at rule
  · have base := rule.2.2
    have after := Base.transition_registers_valid base
    obtain ⟨valid, -, w', j, o, res, word', ok', enc', stone, -, ops, result, asserts, fp, ap, pc⟩ := base
    cases same word' ok' enc'
    have ext : (instr i).opcodeExtension = .stone := by simp only [instr, tag]
    exact finish valid ops (clauses_of_rules (fun _ => result) (fun e => by rw [ext] at e; cases e)
      (fun e => by rw [ext] at e; rcases e with e | e <;> cases e) after asserts fp ap pc)
  · obtain ⟨valid, -, j, ⟨w', word', ok', enc'⟩, -, effect⟩ := rule
    cases same word' ok' enc'
    exact block false tag valid effect
  · obtain ⟨valid, -, j, ⟨w', word', ok', enc'⟩, -, effect⟩ := rule
    cases same word' ok' enc'
    exact block true tag valid effect
  · obtain ⟨valid, -, -, w', j, op, o, res, word', ok', enc', -, -, ops, eqn, asserts, fp, ap, pc, -⟩ := rule
    cases same word' ok' enc'
    obtain ⟨assertEq, -, -, pcs, aps, fps⟩ := QM31.valid_flags ok tag
    have ext : (instr i).opcodeExtension = .qm31 := by simp only [instr, tag]
    obtain ⟨x, y, hx, hy, hz⟩ := eqn
    have dst : res = o.dst := by
      simp only [Asserts, assertEq, Option.some.injEq] at asserts
      exact asserts
    refine finish valid ops (clauses_of_rules (fun e => (e ext).elim)
      (fun _ => ⟨⟨by rw [hx]; rfl, by rw [hy]; rfl, by rw [← dst, hz]; rfl⟩, pcs, ?_⟩)
      (fun e => by rw [ext] at e; rcases e with e | e <;> cases e)
      (regular_valid valid pcs aps fps fp ap pc) asserts fp ap pc)
    rcases aps with e | e <;> simp [e]

/-- A typed step of `Casm` is a step of cairo-vm-lean. -/
theorem step_of_typed (fits : Fits β) (cover : Covers β m.read mem) {p : ExecutionProfile}
    (valid : RegistersValid r) (typed : Typed (enabled p) (view m.read) (state r) (state t)) {x : Nat}
    (step : Casm.Step mem (regs β r) ⟨loc β t.pc, loc β t.apAddr, x⟩) :
    Dispatch.Transition p ⟨r, m⟩ ⟨t, m⟩ := by
  obtain ⟨w, j, d, a, b, q, word, dec, shape, on, hd, h0, hq, h1, clauses⟩ := typed_iff.mp typed
  have word : m.read r.pc = some (.felt w) := view_some.mp word
  obtain ⟨i, decoded, rfl⟩ := (decode_iff w.val j).mpr ⟨dec, strict_of_class shape⟩
  obtain ⟨ok, enc⟩ := (CairoVM.decodeInstruction_ok_iff ..).mp decoded
  obtain ⟨imm, one, regular⟩ := class_facts shape
  have fetch := CairoVM.Execution.Blake.fetch_of_fetched (s := ⟨r, m⟩) ⟨w, word, ok, enc⟩
  have cls : i.classify.isSome = true := (dedicated_iff i).symm.trans shape
  have sup : p.supports i.opcodeExtension = true := (enabled_instr p i).symm.trans on
  -- The operands.
  let o : Operands := ⟨value d, value a, value b⟩
  have ed : cell o.dst = d := cell_value d
  have ea : cell o.op0 = a := cell_value a
  have eb : cell o.op1 = b := cell_value b
  have stored : o.op0.Valid64 := by
    rw [← ea] at h0
    rw [show (state r).base (instr i).op0Register = pointer (Base.registerAddress r i.op0Register) from
      base_eq r _, at_iff (base_valid valid _)] at h0
    obtain ⟨_, -, read⟩ := h0
    exact (Store.valid_of_read read).2
  have ops : OperandsIn m r i o :=
    (operands_iff valid (fun e => imm (by simp only [instr, e])) stored).mpr ⟨by rw [ed]; exact hd, by rw [ea]; exact h0, q, by rw [ea]; exact hq,
      by rw [eb]; exact h1⟩
  rw [← ed, ← ea, ← eb, clauses_iff] at clauses
  obtain ⟨vd, v0, v1⟩ := read_valid ops
  have wf := wellFormed_instr ok
  have jnz : i.pcUpdate = .jnz ↔ i.res = .unconstrained := by
    rw [← (pc_instr i).2.2.1, ← (res_instr i).2.2.2]; exact wf.1.symm
  have one' : (instr i).opcode ≠ .assertEq → i.res = .op1 ∨ i.res = .unconstrained := fun n =>
    (one n).imp (res_instr i).1.mp (res_instr i).2.2.2.mp
  have regular' : (instr i).opcode = .assertEq → i.pcUpdate = .regular ∧ i.apUpdate ≠ .add := fun e =>
    ⟨(pc_instr i).2.2.2.mp (regular e).1, fun h => (regular e).2 ((ap_instr i).1.mpr h)⟩
  cases step with
  | @mk w' j' c dA aA bA fetchF decF ext dAt aAt dV aV bAt bV resDef asserts pc ap _ =>
  cases Option.some.inj ((cover _ _ word).symm.trans fetchF)
  cases Option.some.inj (dec.symm.trans decF)
  obtain ⟨cd, c0, c1⟩ := flat_operands fits cover ops dAt aAt dV aV bAt bV
  -- An ordinary result.
  have ordinary : (instr i).opcodeExtension ≠ .qm31 → ((instr i).opcode = .assertEq →
      (instr i).opcodeExtension = .stone) → ∃ res, ResultRule i o res ∧
      c = flatOps β o res ∧ ((instr i).opcode = .assertEq → res = some o.dst) ∧
      ((instr i).opcode ≠ .assertEq → i.res = .op1 → res = some o.op1) := by
    intro ne stone
    have res_eq : c.res = Casm.computeRes (instr i).res (val β o.op0) (val β o.op1) := by
      rw [resDef, ← c0, ← c1]
      cases e : (instr i).opcodeExtension <;> first | rfl | exact (ne e).elim
    have whole : ∀ res, ResultRule i o res → c = flatOps β o res := by
      intro res rule
      have := (res_flat (β := β) rule).trans res_eq.symm
      cases c
      simp only at cd c0 c1 this
      simp only [flatOps, cd, c0, c1, this]
    by_cases eq : (instr i).opcode = .assertEq
    · have asserted : c.res = some c.dst := by simpa only [Casm.opcodeHolds, eq] using asserts
      have some_kind : (Casm.Segmented.resultKind (instr i).res (cell o.op0).kind (cell o.op1).kind).isSome := by
        cases k : (instr i).res
        · rfl
        · exact k ▸ clauses.sum (stone eq) k
        · exact k ▸ clauses.product (stone eq) k
        · have := (regular eq).1
          rw [wf.1.mp k] at this
          cases this
      have rule := result_of_flat fits v0 v1 vd (clauses.equal (stone eq) eq some_kind)
        (by rw [← res_eq, asserted, cd])
      exact ⟨_, rule, whole _ rule, fun _ => rfl, fun n => (n eq).elim⟩
    · rcases one' eq with k | k
      · have rule : ResultRule i o (some o.op1) := by simp only [ResultRule, k]
        exact ⟨_, rule, whole _ rule, fun e => (eq e).elim, fun _ _ => rfl⟩
      · have rule : ResultRule i o none := by simp only [ResultRule, k]
        exact ⟨_, rule, whole _ rule, fun e => (eq e).elim, fun _ e => by rw [k] at e; cases e⟩
  have block (last : Bool) (tag : i.opcodeExtension = CairoVM.Execution.Blake.blockExtension last) :
      CairoVM.Execution.Blake.DecodedEffect last ⟨r, m⟩ ⟨t, m⟩ i := by
    have e : (instr i).opcodeExtension = if last then .blake2sFinalize else .blake2s := by
      cases last <;> simp only [instr, tag, CairoVM.Execution.Blake.blockExtension] <;> rfl
    have holds : Casm.blakeStep mem (instr i) (regs β r) c last := by
      unfold Casm.extensionHolds at ext
      rw [e] at ext
      cases last <;> exact ext
    obtain ⟨-, nop, -, -, out, readOut, h, msg, count, wordsH, wordsM, counter, wordsO⟩ := holds
    obtain ⟨res, rule, rfl, assertEq, second⟩ := ordinary (by rw [e]; cases last <;> simp)
      (fun h => by rw [nop] at h; cases h)
    obtain ⟨-, rest⟩ := rules_of_clauses fits valid vd v0 v1 clauses one' second regular' jnz asserts assertEq pc ap
    refine ⟨o, res, ops, ?_, rule, rest⟩
    obtain ⟨kd, n0, n1, nO⟩ := clauses.blake (by rw [e]; cases last <;> simp)
    obtain ⟨y, hy⟩ := value_kind.mp kd
    simp only [flatOps] at wordsH wordsM counter
    cases s0 : o.op0 with
    | felt => rw [s0] at n0; cases n0
    | relocatable a0 =>
    cases s1 : o.op1 with
    | felt => rw [s1] at n1; cases n1
    | relocatable a1 =>
    cases sO : m.read r.apAddr with
    | none => rw [show view m.read ⟨1, (state r).ap⟩ = none from congrArg (Option.map cell) sO] at nO; cases nO
    | some v =>
    rw [show view m.read ⟨1, (state r).ap⟩ = some (cell v) from congrArg (Option.map cell) sO] at nO
    cases v with
    | felt => cases nO
    | relocatable c =>
    rw [s0] at n0 wordsH v0
    rw [s1] at n1 wordsM v1
    have outV := Store.valid_of_read sO
    cases Option.some.inj (readOut.symm.trans (cover _ _ sO))
    have countEq : o.dst = CairoVM.Execution.Blake.wordValue (UInt32.ofBitVec count) := by
      rw [hy] at counter ⊢
      refine congrArg Value.felt (Fin.ext ?_)
      refine Eq.trans counter ?_
      change _ = (Felt.ofNat' (UInt32.ofBitVec count).toNat).val
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (UInt32.ofBitVec count).toNat_lt (by decide))]
      rfl
    refine ⟨UInt32.ofBitVec count, a0, a1, c, lift32 h, lift32 msg, countEq, s0, s1,
      words_of_flat fits cover v0 n0 (by rw [words_lift]; exact wordsH),
      words_of_flat fits cover v1 n1 (by rw [words_lift]; exact wordsM), sO, .refl _, ?_, fun _ _ => rfl⟩
    refine words_of_flat fits cover outV.2 nO ?_
    rw [← CairoVM.Execution.Blake.compress_eq_spec, Blake.compress_eq, words_lift, words_lift]
    exact wordsO
  refine ⟨⟨i, fetch, cls⟩, i, fetch, sup, ?_⟩
  cases tag : i.opcodeExtension
  · have e : (instr i).opcodeExtension = .stone := by simp only [instr, tag]
    obtain ⟨res, rule, rfl, assertEq, second⟩ := ordinary (by simp [e]) (fun _ => e)
    obtain ⟨-, rest⟩ := rules_of_clauses fits valid vd v0 v1 clauses one' second regular' jnz asserts assertEq pc ap
    exact ⟨.refl _, rfl, valid, rfl, w, i, o, res, word, ok, enc, tag, sup, ops, rule, rest⟩
  · exact ⟨valid, by rw [tag] at sup; exact sup, i, ⟨w, word, ok, enc⟩, tag, block false tag⟩
  · exact ⟨valid, by rw [tag] at sup; exact sup, i, ⟨w, word, ok, enc⟩, tag, block true tag⟩
  · have e : (instr i).opcodeExtension = .qm31 := by simp only [instr, tag]
    obtain ⟨assertEq, notOp0, -, pcs, -, -⟩ := QM31.valid_flags ok tag
    have op := (opcode_instr i).2.2.mpr assertEq
    have whole : c = flatOps β o (some o.dst) := by
      rw [e] at resDef
      cases c
      simp only [Casm.vmRes] at cd c0 c1 resDef
      simp only [flatOps, cd, c0, c1, resDef, Option.map_some]
    subst whole
    obtain ⟨-, rest⟩ := rules_of_clauses fits valid vd v0 v1 clauses one' (fun n => (n op).elim) regular' jnz
      asserts (fun _ => rfl) pc ap
    obtain ⟨ka, kb, kd⟩ := clauses.packed e
    obtain ⟨x0, hx0⟩ := value_kind.mp ka
    obtain ⟨x1, hx1⟩ := value_kind.mp kb
    obtain ⟨xd, hxd⟩ := value_kind.mp kd
    unfold Casm.extensionHolds at ext
    rw [e] at ext
    obtain ⟨-, -, -, holds⟩ := ext
    simp only [flatOps, hx0, hx1, hxd, val] at holds
    have eqn : ∃ op, QM31.Selects i op ∧ QM31.Equation op o o.dst := by
      have shapeO : o = ⟨.felt xd, .felt x0, .felt x1⟩ := by
        rw [← hx0, ← hx1, ← hxd]
      cases k : i.res with
      | op1 => simp only [instr, k] at holds; obtain ⟨_, _, _, _, no⟩ := holds; exact no.elim
      | unconstrained => simp only [instr, k] at holds; obtain ⟨_, _, _, _, no⟩ := holds; exact no.elim
      | add =>
        simp only [instr, k] at holds
        refine ⟨.add, k, ?_⟩
        rw [shapeO]
        exact (Packed.packed_iff x0 x1 xd (.felt xd)).1.mp holds
      | mul =>
        simp only [instr, k] at holds
        refine ⟨.mul, k, ?_⟩
        rw [shapeO]
        exact (Packed.packed_iff x0 x1 xd (.felt xd)).2.mp holds
    obtain ⟨op', selects, eqn⟩ := eqn
    have addresses := ops
    obtain ⟨ad, a0, a1, offD, off0, -, -, off1, -⟩ := addresses
    exact ⟨valid, by rw [tag] at sup; exact sup, .refl _, w, i, op', o, o.dst, word, ok, enc, tag, selects, ops, eqn,
      rest.1, rest.2.1, rest.2.2.1, rest.2.2.2, ad, a0, a1, (Base.offsetAddress_ok_iff ..).mpr offD,
      (Base.offsetAddress_ok_iff ..).mpr off0, op1_ok notOp0 off1 _, fun _ _ _ _ => rfl⟩

/-- **The exact conditions for one step.** On assigned cells, cairo-vm-lean (`Dispatch.Transition`, cairo-vm 4.0.0)
goes from `r` to `t` if and only if the step is typed and `Casm.Step` goes to the same `pc` and `ap`. The frame
pointer is the same too, unless a `ret` leaves the stack (`Casm.Segmented.frame_step`). -/
theorem step_exact (fits : Fits β) (cover : Covers β m.read mem) (p : ExecutionProfile) (valid : RegistersValid r) :
    Dispatch.Transition p ⟨r, m⟩ ⟨t, m⟩ ↔
      Typed (enabled p) (view m.read) (state r) (state t) ∧
        ∃ x, Casm.Step mem (regs β r) ⟨loc β t.pc, loc β t.apAddr, x⟩ :=
  ⟨fun step => ⟨typed_of_step step, let ⟨x, flat, _⟩ := step_flat fits step.2 cover; ⟨x, flat⟩⟩,
    fun ⟨typed, _, step⟩ => step_of_typed fits cover valid typed step⟩

end VMAgreement
