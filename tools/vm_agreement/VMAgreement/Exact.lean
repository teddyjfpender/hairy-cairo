import VMAgreement.Views

/-!
# Clauses and rules

The registers and assertions of one instruction. `clauses_of_rules` derives the clauses of
`Casm.Segmented.operandClauses` from the rules of cairo-vm-lean, and `rules_of_clauses` goes back with the help of
the flat equations of `Casm.Step`. `ExactStep` puts both together.
-/

namespace VMAgreement

open HairyCairoSpec
open HairyCairoSpec.Casm.Segmented (Typed typed_iff operandClauses resultKind need_nil)
open CairoVM (Address MemoryView Store Value DecodedInstruction MachineState ExecutionProfile)
open CairoVM.Execution
open CairoVM.Execution.Base (RegistersValid Offset FieldOffset ValueOffset Advances Op1At OperandsIn
  ValueSum ResultRule Asserts FpRule ApRule PcRule Operands registerAddress)

variable {β : Bases}

/-! ## Numbers that name addresses -/

theorem cancel {b x y : Nat} (h : (b + x) % PRIME = (b + y) % PRIME) (hx : x < PRIME) (hy : y < PRIME) :
    x = y := by
  have e : x ≡ y [MOD PRIME] := Nat.ModEq.add_left_cancel' b h
  exact Nat.ModEq.eq_of_lt_of_lt e hx hy

theorem wide : (2 : Nat) ^ 64 + 2 < PRIME := by decide

theorem loc_inj {a b : Address} (ha : a.offset < 2 ^ 64) (hb : b.offset < 2 ^ 64)
    (same : a.segment = b.segment) (h : loc β a = loc β b) : a = b := by
  obtain ⟨s, x⟩ := a
  obtain ⟨s', y⟩ := b
  cases same
  simp only [loc] at h
  congr 1
  omega

/-- Values of one kind are equal if they are equal as numbers. -/
theorem Fits.val_inj (fits : Fits β) {v w : Value} (hv : v.Valid64) (hw : w.Valid64)
    (kind : (cell v).kind = (cell w).kind) (h : val β v = val β w) : v = w := by
  cases v <;> cases w
  · exact congrArg Value.felt h
  · cases kind
  · cases kind
  · rename_i a b
    refine congrArg Value.relocatable (loc_inj (β := β) hv.2.2 hw.2.2 (Option.some.inj kind) ?_)
    rw [← fits.loc_val hv.2.2, ← fits.loc_val hw.2.2, h]

/-- A pointer moved by a number, from flat values. -/
theorem fieldOffset_of_flat {a b : Address} {x : HairyCairoSpec.Felt} (ha : a.Valid64) (hb : b.Valid64)
    (same : b.segment = a.segment) (h : (loc β a + x.val) % PRIME = loc β b % PRIME) : FieldOffset a x b := by
  have eq : (Fin.ofNat CairoVM.feltModulus a.offset + (show CairoVM.Felt from x)).val =
      (a.offset + x.val) % PRIME := by
    refine (Felt.val_add (Felt.ofNat' a.offset) x).trans ?_
    rw [Felt.val_ofNat', Nat.mod_add_mod]
  have big := wide
  have off : (a.offset + x.val) % PRIME = b.offset := by
    refine cancel (b := β a.segment) ?_ (Nat.mod_lt _ (by omega)) (by have := hb.2.2; omega)
    rw [Nat.add_mod_mod, ← Nat.add_assoc]
    simpa only [loc, same] using h
  refine ⟨ha, by rw [eq, off]; exact hb.2.2, ?_⟩
  rw [eq, off, ← same]

theorem Offset.valid {a b : Address} {k : Int} (h : Offset a k b) : b.Valid64 := by
  obtain ⟨⟨x, y, -⟩, -, small, rfl⟩ := h
  exact ⟨x, y, small⟩

theorem FieldOffset.valid {a b : Address} {x : CairoVM.Felt} (h : FieldOffset a x b) :
    b.Valid64 ∧ b.segment = a.segment := by
  obtain ⟨⟨x, y, -⟩, small, rfl⟩ := h
  exact ⟨⟨x, y, small⟩, rfl⟩

/-! ## The clauses as propositions -/

/-- `operandClauses = []`, one field for each clause. -/
structure Clauses (m : Casm.Segmented.Store) (i : Casm.Instruction) (s t : Casm.Segmented.State)
    (d a b : Casm.Segmented.Cell) : Prop where
  sum : i.opcodeExtension = .stone → i.res = .add → (resultKind i.res a.kind b.kind).isSome
  product : i.opcodeExtension = .stone → i.res = .mul → (resultKind i.res a.kind b.kind).isSome
  equal : i.opcodeExtension = .stone → i.opcode = .assertEq → (resultKind i.res a.kind b.kind).isSome →
    resultKind i.res a.kind b.kind = some d.kind
  saved : i.opcode = .call → d.kind = some 1 ∧ a.kind = some s.pc.segment
  jump : i.pcUpdate = .jump → resultKind i.res a.kind b.kind = some (some t.pc.segment)
  stay : i.pcUpdate ≠ .jump → t.pc.segment = s.pc.segment
  relative : i.pcUpdate = .jumpRel → resultKind i.res a.kind b.kind = some none
  branch : i.pcUpdate = .jnz → d = .number 0 ∨ b.kind = none
  advance : i.apUpdate = .add → resultKind i.res a.kind b.kind = some none
  width : t.pc.Small ∧ t.ap < 2 ^ 64 ∧ t.fp < 2 ^ 64
  call : i.opcode = .call → t.fp = s.ap + 2
  ret : i.opcode = .ret → t.fp = d.low
  keep : i.opcode ≠ .call → i.opcode ≠ .ret → t.fp = s.fp
  packed : i.opcodeExtension = .qm31 → a.kind = none ∧ b.kind = none ∧ d.kind = none
  blake : i.opcodeExtension = .blake2s ∨ i.opcodeExtension = .blake2sFinalize →
    d.kind = none ∧ m.numbers a 8 = true ∧ m.numbers b 16 = true ∧ (m ⟨1, s.ap⟩).any (m.numbers · 8) = true

theorem clauses_iff {m : Casm.Segmented.Store} {i : Casm.Instruction} {s t : Casm.Segmented.State}
    {d a b : Casm.Segmented.Cell} : operandClauses m i s t d a b = [] ↔ Clauses m i s t d a b := by
  unfold operandClauses
  simp only [List.append_eq_nil_iff, need_nil]
  generalize kind : resultKind i.res a.kind b.kind = k
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    have pcs : (i.pcUpdate = .jump → k = some (some t.pc.segment)) ∧
        (i.pcUpdate ≠ .jump → t.pc.segment = s.pc.segment) ∧ (i.pcUpdate = .jumpRel → k = some none) ∧
        (i.pcUpdate = .jnz → d = .number 0 ∨ b.kind = none) := by
      cases pc : i.pcUpdate <;>
        simp only [pc, List.append_eq_nil_iff, need_nil, beq_iff_eq, Bool.or_eq_true] at h5 <;> simp [h5]
    constructor
    · intro e r; rw [kind]; simpa [e, r] using h1
    · intro e r; rw [kind]; simpa [e, r] using h2
    · intro e o n
      rw [kind] at n ⊢
      cases k with
      | none => cases n
      | some k => simpa [e, o] using h3
    · intro o; simpa [o] using h4
    · rw [kind]; exact pcs.1
    · exact pcs.2.1
    · rw [kind]; exact pcs.2.2.1
    · exact pcs.2.2.2
    · intro u; rw [kind]; simpa [u] using h6
    · exact of_decide_eq_true h7
    · intro o; simpa [o] using h8
    · intro o; simpa [o] using h8
    · intro n1 n2; cases o : i.opcode <;> simp_all
    · intro e; simpa [e, and_assoc] using h9
    · intro e; rcases e with e | e <;> simpa [e, and_assoc] using h10
  · intro h
    obtain ⟨sum, product, equal, saved, jump, stay, relative, branch, advance, width, call, ret, keep, packed,
      blake⟩ := h
    rw [kind] at sum product equal jump relative advance
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases e : i.opcodeExtension = .stone <;> by_cases r : i.res = .add <;> simp_all
    · by_cases e : i.opcodeExtension = .stone <;> by_cases r : i.res = .mul <;> simp_all
    · by_cases e : i.opcodeExtension = .stone <;> by_cases o : i.opcode = .assertEq <;>
        cases k <;> simp_all
    · by_cases o : i.opcode = .call <;> simp_all
    · cases pc : i.pcUpdate <;> simp_all [need_nil]
    · by_cases u : i.apUpdate = .add <;> simp_all
    · exact decide_eq_true width
    · cases o : i.opcode <;> simp_all
    · by_cases e : i.opcodeExtension = .qm31 <;> simp_all
    · by_cases e : i.opcodeExtension = .blake2s
      · have := blake (.inl e); simp_all
      · by_cases e' : i.opcodeExtension = .blake2sFinalize
        · have := blake (.inr e'); simp_all
        · simp [e, e']

/-! ## From cairo-vm-lean to clauses -/

section Rules

variable {r t : CairoVM.Registers} {i : DecodedInstruction} {o : Operands} {res : Option Value}

theorem kind_of_result {v : Value} (h : ResultRule i o (some v)) :
    resultKind (instr i).res (cell o.op0).kind (cell o.op1).kind = some (cell v).kind := by
  unfold ResultRule at h
  cases kind : i.res <;> simp only [kind] at h <;> simp only [instr, kind]
  · cases h; rfl
  · obtain ⟨w, sum, ⟨⟩⟩ := h
    cases a : o.op0 <;> cases b : o.op1 <;> rw [a, b] at sum
    · cases sum; rfl
    · obtain ⟨c, move, rfl⟩ := sum
      exact congrArg (fun s => some (some s)) (FieldOffset.valid move).2.symm
    · obtain ⟨c, move, rfl⟩ := sum
      exact congrArg (fun s => some (some s)) (FieldOffset.valid move).2.symm
    · exact sum.elim
  · obtain ⟨a, b, ha, hb, ⟨⟩⟩ := h
    rw [ha, hb]
    rfl
  · cases h

theorem value_kind {v : Value} : (cell v).kind = none ↔ ∃ x, v = .felt x := by
  cases v with
  | felt x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  | relocatable => exact ⟨nofun, nofun⟩

theorem opcode_instr (i : DecodedInstruction) : ((instr i).opcode = .call ↔ i.opcode = .call) ∧
    ((instr i).opcode = .ret ↔ i.opcode = .ret) ∧ ((instr i).opcode = .assertEq ↔ i.opcode = .assertEq) := by
  cases h : i.opcode <;> simp [instr, h]

theorem pc_instr (i : DecodedInstruction) : ((instr i).pcUpdate = .jump ↔ i.pcUpdate = .jump) ∧
    ((instr i).pcUpdate = .jumpRel ↔ i.pcUpdate = .jumpRel) ∧ ((instr i).pcUpdate = .jnz ↔ i.pcUpdate = .jnz) ∧
    ((instr i).pcUpdate = .regular ↔ i.pcUpdate = .regular) := by
  cases h : i.pcUpdate <;> simp [instr, h]

theorem ap_instr (i : DecodedInstruction) : ((instr i).apUpdate = .add ↔ i.apUpdate = .add) ∧
    ((instr i).apUpdate = .regular ↔ i.apUpdate = .regular) ∧
    ((instr i).apUpdate = .add1 ↔ i.apUpdate = .add1) := by
  cases h : i.apUpdate <;> simp [instr, h]

theorem res_instr (i : DecodedInstruction) : ((instr i).res = .op1 ↔ i.res = .op1) ∧
    ((instr i).res = .add ↔ i.res = .add) ∧ ((instr i).res = .mul ↔ i.res = .mul) ∧
    ((instr i).res = .unconstrained ↔ i.res = .unconstrained) := by
  cases h : i.res <;> simp [instr, h]

/-- The rules of cairo-vm-lean imply every clause about the operands. A packed operation has no result rule. -/
theorem clauses_of_rules {m : Casm.Segmented.Store}
    (results : (instr i).opcodeExtension ≠ .qm31 → ResultRule i o res)
    (packed : (instr i).opcodeExtension = .qm31 → ((cell o.op0).kind = none ∧ (cell o.op1).kind = none ∧
      (cell o.dst).kind = none) ∧ i.pcUpdate = .regular ∧ i.apUpdate ≠ .add)
    (blake : (instr i).opcodeExtension = .blake2s ∨ (instr i).opcodeExtension = .blake2sFinalize →
      (cell o.dst).kind = none ∧ m.numbers (cell o.op0) 8 = true ∧ m.numbers (cell o.op1) 16 = true ∧
        (m ⟨1, r.ap⟩).any (m.numbers · 8) = true)
    (after : RegistersValid t) (asserts : Asserts r i o res) (fp : FpRule r i o.dst t.fp)
    (ap : ApRule r i res t.ap) (pc : PcRule r i o res t.pc) :
    operandClauses m (instr i) (state r) (state t) (cell o.dst) (cell o.op0) (cell o.op1) = [] := by
  rw [clauses_iff]
  have some_kind : (instr i).opcodeExtension ≠ .qm31 → (instr i).res ≠ .unconstrained →
      ∃ v, res = some v ∧ resultKind (instr i).res (cell o.op0).kind (cell o.op1).kind = some (cell v).kind := by
    intro ext ne
    have rule := results ext
    have : ∃ v, res = some v := by
      unfold ResultRule at rule
      cases k : i.res <;> simp only [k] at rule
      · exact ⟨_, rule⟩
      · obtain ⟨v, -, h⟩ := rule; exact ⟨v, h⟩
      · obtain ⟨_, _, -, -, h⟩ := rule; exact ⟨_, h⟩
      · exact (ne ((res_instr i).2.2.2.mpr k)).elim
    obtain ⟨v, rfl⟩ := this
    exact ⟨v, rfl, kind_of_result rule⟩
  have of_res : (instr i).opcodeExtension ≠ .qm31 → ∀ v, res = some v →
      resultKind (instr i).res (cell o.op0).kind (cell o.op1).kind = some (cell v).kind :=
    fun ext v h => kind_of_result (h ▸ results ext)
  have advances : ∀ {b}, Advances r i b → b.segment = r.pc.segment := by rintro b ⟨-, -, rfl⟩; rfl
  constructor
  · intro ext k
    obtain ⟨v, -, h⟩ := some_kind (by simp [ext]) (by simp [k])
    rw [h]; rfl
  · intro ext k
    obtain ⟨v, -, h⟩ := some_kind (by simp [ext]) (by simp [k])
    rw [h]; rfl
  · intro ext op _
    refine of_res (by simp [ext]) _ ?_
    simpa only [Asserts, (opcode_instr i).2.2.mp op] using asserts
  · intro op
    simp only [Asserts, (opcode_instr i).1.mp op] at asserts
    obtain ⟨b, adv, h0, hd⟩ := asserts
    rw [h0, hd]
    exact ⟨rfl, congrArg some (advances adv)⟩
  · intro k
    simp only [PcRule, (pc_instr i).1.mp k] at pc
    by_cases ext : (instr i).opcodeExtension = .qm31
    · cases ((pc_instr i).1.mp k).symm.trans (packed ext).2.1
    · exact of_res ext _ pc
  · intro k
    unfold PcRule at pc
    cases h : i.pcUpdate <;> simp only [h] at pc
    · exact advances pc
    · exact (k ((pc_instr i).1.mpr h)).elim
    · obtain ⟨_, -, move⟩ := pc; exact (FieldOffset.valid move).2
    · rcases pc with ⟨-, adv⟩ | ⟨-, move⟩
      · exact advances adv
      · cases hb : o.op1 <;> rw [hb] at move
        · exact (FieldOffset.valid move).2
        · exact move.elim
  · intro k
    simp only [PcRule, (pc_instr i).2.1.mp k] at pc
    obtain ⟨x, h, -⟩ := pc
    by_cases ext : (instr i).opcodeExtension = .qm31
    · cases ((pc_instr i).2.1.mp k).symm.trans (packed ext).2.1
    · exact of_res ext _ h
  · intro k
    simp only [PcRule, (pc_instr i).2.2.1.mp k] at pc
    rcases pc with ⟨h, -⟩ | ⟨-, move⟩
    · left; rw [h]; rfl
    · right
      cases hb : o.op1 <;> rw [hb] at move
      · rfl
      · exact move.elim
  · intro k
    simp only [ApRule, (ap_instr i).1.mp k] at ap
    obtain ⟨v, b, h, move, -⟩ := ap
    by_cases ext : (instr i).opcodeExtension = .qm31
    · exact ((packed ext).2.2 ((ap_instr i).1.mp k)).elim
    · rw [of_res ext _ h]
      cases v
      · rfl
      · exact move.elim
  · exact ⟨after.1, after.2⟩
  · intro op
    simp only [FpRule, DecodedInstruction.fpUpdate, (opcode_instr i).1.mp op] at fp
    exact fp.1
  · intro op
    simp only [FpRule, DecodedInstruction.fpUpdate, (opcode_instr i).2.1.mp op] at fp
    cases h : o.dst <;> rw [h] at fp
    · exact fp.1
    · exact fp
  · intro n1 n2
    unfold FpRule DecodedInstruction.fpUpdate at fp
    cases h : i.opcode <;> simp only [h] at fp
    · exact fp
    · exact (n1 ((opcode_instr i).1.mpr h)).elim
    · exact (n2 ((opcode_instr i).2.1.mpr h)).elim
    · exact fp
  · exact fun ext => (packed ext).1
  · exact blake

/-! ## From clauses to cairo-vm-lean -/

theorem size_le (i : DecodedInstruction) : 1 ≤ i.size ∧ i.size ≤ 2 := by
  unfold DecodedInstruction.size
  split <;> decide

/-- The next instruction, from its flat address. -/
theorem advances_of_flat {b : Address} (valid : r.pc.Valid64) (hb : b.Valid64)
    (same : b.segment = r.pc.segment) (h : loc β r.pc + i.size = loc β b) : Advances r i b := by
  have off : b.offset = r.pc.offset + i.size := by
    simp only [loc, same] at h
    omega
  exact ⟨valid, off ▸ hb.2.2, by rw [← off]; exact congrArg (Address.mk · b.offset) same.symm⟩

/-- The result of an ordinary instruction, if it is a value. -/
theorem result_of_flat (fits : Fits β) {v : Value} (h0 : o.op0.Valid64) (h1 : o.op1.Valid64) (hv : v.Valid64)
    (kinds : resultKind (instr i).res (cell o.op0).kind (cell o.op1).kind = some (cell v).kind)
    (flat : Casm.computeRes (instr i).res (val β o.op0) (val β o.op1) = some (val β v)) :
    ResultRule i o (some v) := by
  unfold ResultRule
  cases k : i.res <;> simp only [instr, k] at kinds flat <;> simp only
  · exact congrArg some (fits.val_inj hv h1 (Option.some.inj kinds).symm (Option.some.inj flat).symm)
  · have flat : val β o.op0 + val β o.op1 = val β v := Option.some.inj flat
    have move {a c : Address} {x : HairyCairoSpec.Felt} (ha : a.Valid64) (hc : c.Valid64)
        (seg : c.segment = a.segment) (eq : val β (.relocatable a) + x = val β (.relocatable c)) :
        FieldOffset a x c := by
      refine fieldOffset_of_flat (β := β) ha hc seg ?_
      have eq := congrArg Fin.val eq
      rw [Felt.val_add, fits.loc_val ha.2.2, fits.loc_val hc.2.2] at eq
      rw [eq, Nat.mod_eq_of_lt (fits.loc_lt hc.2.2)]
    refine ⟨v, ?_, rfl⟩
    cases a : o.op0 <;> cases b : o.op1 <;> cases w : v <;> rw [a, b, w] at kinds <;>
      rw [a] at h0 <;> rw [b] at h1 <;> rw [w] at hv <;> rw [a, b, w] at flat <;>
      simp only [cell, Casm.Segmented.Cell.kind, resultKind, Option.some.injEq, reduceCtorEq] at kinds
    · exact congrArg Value.felt flat.symm
    · exact ⟨_, move h1 hv kinds.symm ((add_comm (G := ZMod CairoVM.feltModulus) _ _).trans flat), rfl⟩
    · exact ⟨_, move h0 hv kinds.symm flat, rfl⟩
  · have flat : val β o.op0 * val β o.op1 = val β v := Option.some.inj flat
    cases a : o.op0 <;> cases b : o.op1 <;> cases w : v <;> rw [a, b, w] at kinds <;> rw [a, b, w] at flat <;>
      simp only [cell, Casm.Segmented.Cell.kind, resultKind, Option.some.injEq, reduceCtorEq] at kinds
    exact ⟨_, _, rfl, rfl, congrArg (fun x => some (Value.felt x)) flat.symm⟩
  · cases flat

/-- The clauses and the flat equations imply the rules for registers and assertions. -/
theorem rules_of_clauses (fits : Fits β) {m : Casm.Segmented.Store} (before : RegistersValid r)
    (hd : o.dst.Valid64) (h0 : o.op0.Valid64) (h1 : o.op1.Valid64)
    (c : Clauses m (instr i) (state r) (state t) (cell o.dst) (cell o.op0) (cell o.op1))
    (one : (instr i).opcode ≠ .assertEq → i.res = .op1 ∨ i.res = .unconstrained)
    (value : (instr i).opcode ≠ .assertEq → i.res = .op1 → res = some o.op1)
    (regular : (instr i).opcode = .assertEq → i.pcUpdate = .regular ∧ i.apUpdate ≠ .add)
    (jnz : i.pcUpdate = .jnz ↔ i.res = .unconstrained)
    (asserts : Casm.opcodeHolds (instr i) (regs β r) (flatOps β o res))
    (same : (instr i).opcode = .assertEq → res = some o.dst)
    (pc : Casm.nextPc (instr i) (regs β r) (flatOps β o res) = some (loc β t.pc))
    (ap : Casm.nextAp (instr i) (regs β r) (flatOps β o res) = some (loc β t.apAddr)) :
    RegistersValid t ∧ Asserts r i o res ∧ FpRule r i o.dst t.fp ∧ ApRule r i res t.ap ∧
      PcRule r i o res t.pc := by
  have after : RegistersValid t := ⟨c.width.1, c.width.2⟩
  have size := size_instr i
  -- A result that a jump or `ap +=` uses is the second operand.
  have used : (i.pcUpdate = .jump ∨ i.pcUpdate = .jumpRel ∨ i.apUpdate = .add) → i.pcUpdate ≠ .jnz →
      i.res = .op1 ∧ res = some o.op1 := by
    intro u n
    have ne : (instr i).opcode ≠ .assertEq := by
      intro e
      obtain ⟨x, y⟩ := regular e
      rcases u with u | u | u
      · rw [x] at u; cases u
      · rw [x] at u; cases u
      · exact y u
    have op1 := (one ne).resolve_right fun e => n (jnz.mpr e)
    exact ⟨op1, value ne op1⟩
  have step {b : Address} {x : HairyCairoSpec.Felt} {y : Address} (hb : b.Valid64) (hy : y.Valid64)
      (seg : y.segment = b.segment) (eq : (loc β b + x.val) % PRIME = loc β y) : FieldOffset b x y :=
    fieldOffset_of_flat hb hy seg (by rw [eq, Nat.mod_eq_of_lt (fits.loc_lt hy.2.2)])
  refine ⟨after, ?_, ?_, ?_, ?_⟩
  · unfold Asserts
    cases k : i.opcode <;> simp only
    · have op := (opcode_instr i).1.mpr k
      simp only [Casm.opcodeHolds, op] at asserts
      obtain ⟨saved, back⟩ := c.saved op
      have big := wide
      have small := size_le i
      -- The return address.
      cases a : o.op0 with
      | felt => rw [a] at back; cases back
      | relocatable q =>
        rw [a] at back h0
        have seg : q.segment = r.pc.segment := Option.some.inj back
        have flat := congrArg Fin.val asserts.2
        simp only [flatOps, a] at flat
        rw [fits.loc_val h0.2.2, Felt.val_ofNat', size] at flat
        have off : r.pc.offset + i.size = q.offset := by
          refine cancel (b := β r.pc.segment) ?_ (by have := before.1.2.2; omega) (by have := h0.2.2; omega)
          rw [← Nat.add_assoc]
          refine Eq.trans ?_ (Nat.mod_eq_of_lt (by have := fits.loc_lt h0.2.2; simpa only [loc, seg] using this)).symm
          simpa only [loc, seg] using flat.symm
        refine ⟨q, ⟨before.1, off ▸ h0.2.2, ?_⟩, rfl, ?_⟩
        · rw [off]; exact congrArg (Address.mk · q.offset) seg.symm
        · refine fits.val_inj hd (base_valid before .fp) saved ?_
          exact asserts.1
    · exact same ((opcode_instr i).2.2.mpr k)
  · unfold FpRule DecodedInstruction.fpUpdate
    cases k : i.opcode <;> simp only
    · exact c.keep (by simp [instr, k]) (by simp [instr, k])
    · exact ⟨c.call ((opcode_instr i).1.mpr k), after.2.2⟩
    · have := c.ret ((opcode_instr i).2.1.mpr k)
      cases e : o.dst <;> rw [e] at this
      · exact ⟨this, after.2.2⟩
      · exact this
    · exact c.keep (by simp [instr, k]) (by simp [instr, k])
  · unfold ApRule
    unfold Casm.nextAp at ap
    have seg (x : Nat) : loc β ⟨1, x⟩ = β 1 + x := rfl
    cases k : i.apUpdate <;> simp only [instr, k, regs, CairoVM.Registers.apAddr, seg] at ap <;> simp only
    · have := Option.some.inj ap; omega
    · have adv := c.advance ((ap_instr i).1.mpr k)
      by_cases n : i.pcUpdate = .jnz
      · simp only [instr, jnz.mp n, resultKind] at adv
        cases adv
      obtain ⟨op1, eq⟩ := used (.inr (.inr k)) n
      simp only [instr, op1, resultKind, Option.some.injEq] at adv
      obtain ⟨x, hx⟩ := value_kind.mp adv
      simp only [flatOps, eq, hx, Option.map_some, Option.some.injEq] at ap
      exact ⟨.felt x, t.apAddr, by rw [eq, hx],
        step (b := r.apAddr) (y := t.apAddr) (base_valid before .ap) (base_valid after .ap) rfl ap, rfl⟩
    · have := Option.some.inj ap; exact ⟨by omega, after.2.1⟩
    · have := Option.some.inj ap; exact ⟨by omega, after.2.1⟩
  · unfold PcRule
    unfold Casm.nextPc at pc
    have next : loc β r.pc + i.size = loc β t.pc → i.pcUpdate ≠ .jump → Advances r i t.pc := fun e n =>
      advances_of_flat before.1 after.1 (c.stay fun h => n ((pc_instr i).1.mp h)) e
    cases k : i.pcUpdate <;> simp only
    · simp only [instr, k] at pc
      exact next (size ▸ Option.some.inj pc) (by simp [k])
    · obtain ⟨op1, eq⟩ := used (.inl k) (by simp [k])
      have kind := c.jump ((pc_instr i).1.mpr k)
      simp only [instr, op1, resultKind, Option.some.injEq] at kind
      cases b : o.op1 with
      | felt => rw [b] at kind; cases kind
      | relocatable q =>
        rw [b] at kind h1
        simp only [instr, k, flatOps, eq, b, Option.map_some, Option.some.injEq, fits.loc_val h1.2.2] at pc
        rw [eq, b, loc_inj h1.2.2 after.1.2.2 (Option.some.inj kind) pc]
    · obtain ⟨op1, eq⟩ := used (.inr (.inl k)) (by simp [k])
      have kind := c.relative ((pc_instr i).2.1.mpr k)
      simp only [instr, op1, resultKind, Option.some.injEq] at kind
      obtain ⟨x, hx⟩ := value_kind.mp kind
      simp only [instr, k, flatOps, eq, hx, Option.map_some, Option.some.injEq] at pc
      exact ⟨x, by rw [eq, hx], step before.1 after.1 (c.stay (by simp [instr, k])) pc⟩
    · simp only [instr, k, Option.some.injEq] at pc
      split at pc
      · rename_i zero
        exact .inl ⟨(fits.zero_iff hd).mp zero, next (size ▸ pc) (by simp [k])⟩
      · rename_i ne
        have ne' : o.dst ≠ .felt 0 := fun e => ne ((fits.zero_iff hd).mpr e)
        refine .inr ⟨ne', ?_⟩
        have kind := (c.branch ((pc_instr i).2.2.1.mpr k)).resolve_left fun e => ne' (cell_inj e)
        obtain ⟨x, hx⟩ := value_kind.mp kind
        simp only [flatOps, hx] at pc
        rw [hx]
        exact step before.1 after.1 (c.stay (by simp [instr, k])) pc

end Rules

/-! ## Facts about the sixteen classes -/

theorem class_facts {j : Casm.Instruction} (h : j.dedicated = true) :
    (j.op1Addr = .imm → j.off2.val = 1) ∧ (j.opcode ≠ .assertEq → j.res = .op1 ∨ j.res = .unconstrained) ∧
      (j.opcode = .assertEq → j.pcUpdate = .regular ∧ j.apUpdate ≠ .add) := by
  unfold Casm.Instruction.dedicated at h
  rw [Bool.and_eq_true] at h
  obtain ⟨imm, h⟩ := h
  refine ⟨fun e => by simpa [e] using imm, fun n => ?_, fun e => ?_⟩
  · split at h <;> rename_i o <;> first | exact (n o).elim | skip
    · split at h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
      · exact .inr h.1.1.1
      · exact .inl h.1.1.1.1
      · exact .inl h.1.1.1.1
      · exact .inl h.1.1.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact .inl h.1.1.1.1.1.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact .inl h.1.1.1.1.1.1.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact .inl h.1.1.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact .inl h.1.1.1
    · cases h
  · split at h <;> rename_i o <;> first | (rw [e] at o; cases o; done) | skip
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
      exact ⟨h.1.1, by rcases h.1.2 with u | u <;> simp [u]⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
      exact ⟨h.1.1.1, by rcases h.1.1.2 with u | u <;> simp [u]⟩
    · cases h

/-- A class fixes at least what the decoder of cairo-vm-lean does. -/
theorem strict_of_class {j : Casm.Instruction} (h : j.dedicated = true) : Strict j := by
  unfold Casm.Instruction.dedicated at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  constructor
  · intro o
    cases e : j.opcodeExtension <;> simp only [o, e, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.2, h.1.2, h.1.1.1.1.2, h.1.1.2⟩
  · intro o
    cases e : j.opcodeExtension <;> simp only [o, e, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.2, h.2, h.1.1.1.1.2, h.1.2, h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩
  · intro e
    rcases e with e | e <;> cases o : j.opcode <;>
      simp only [o, e, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h <;>
      exact ⟨rfl, h.2.symm, h.1.1.1, h.1.1.2, h.1.2⟩
  · intro e
    cases o : j.opcode <;>
      simp only [o, e, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
    exact ⟨h.2, h.1.2, rfl, h.1.1.1, h.1.1.2⟩

end VMAgreement
