import CairoVM.Refinement.Air.BlakeOpcodeExecution
import CairoVM.Refinement.Air.QM31OpcodeExecution.Transition
import CairoVM.Refinement.Air.ResolvedReads
import VMAgreement.Blake
import VMAgreement.Packed
import VMAgreement.Published
import VMAgreement.Words

/-!
# Accepted S-two rows of the opcode extensions are steps of `Air.Step`

`packed_check` and `blake_check` start from the raw columns of a row that satisfies the constraints and
lookups of its opcode component. The next state is then one that `Air.Step` allows, for either way of
reading a register as an element of the Cairo field (`Lifts`). The premises are the arguments of the
theorems. docs/spec/23-machine-models.md, section 23.6, lists them and what they leave open.

Nothing is assumed about the registers. If one is not `Narrow`, `Step.wide` covers the row.
-/

namespace VMAgreement.Rows

open HairyCairoSpec
open HairyCairoSpec.Felt (ofNat' ofInt val_ofNat')
open CairoVM.Execution.QM31 (pack)
open CairoVM.Refinement.Air (QM31.Tables QM31.DecodeTuple RangeCheck.Tables)

abbrev Fe := HairyCairoSpec.Felt

private instance : Fact Stwo.P.Prime := ⟨CairoVM.Refinement.Air.m31_prime⟩

/-- The field of the constraints. -/
abbrev K := ZMod Stwo.P
/-- The canonical representative, as an element of the Cairo field. -/
def up (x : K) : Fe := ofNat' x.val

/-- A way to read a register in the Cairo field: canonical for small numbers, and no large number becomes
a small one. -/
structure Lifts (f : K → Fe) : Prop where
  /-- Small numbers stay. -/
  low : ∀ x, x.val < 2 ^ 30 → f x = up x
  /-- Others do not become small. -/
  high : ∀ x, (f x).val < 2 ^ 29 → x.val < 2 ^ 29

theorem lifts_up : Lifts up := by
  refine ⟨fun _ _ => rfl, fun x h => ?_⟩
  have big : Stwo.P < PRIME := by decide
  rwa [up, val_ofNat', Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt x) big)] at h

private theorem signed_low (x : K) (h : x.val < Stwo.P - 2 ^ 29 - 1) :
    (show Fe from Felt.toFelt252 x) = up x :=
  (congrArg Felt.toFelt252 (ZMod.natCast_rightInverse x).symm).trans (toFelt.of_lt h)

private theorem signed_high (x : K) (h : ¬ x.val < Stwo.P - 2 ^ 29 - 1) :
    ¬ ZMod.val (n := Felt252Prime) (Felt.toFelt252 x) < 2 ^ 29 := by
  have p : Stwo.P = 2147483647 := rfl
  have big : 2 ^ 31 < Felt252Prime := by decide
  have lt := ZMod.val_lt x
  have neg : x = -((Stwo.P - x.val : Nat) : K) := by
    rw [Nat.cast_sub (le_of_lt lt), ZMod.natCast_zmod_val, CharP.cast_eq_zero]; ring
  have eq := toFelt.neg_of_lt (n := Stwo.P - x.val) (by omega)
  rw [← neg] at eq
  have pos : 0 < Stwo.P - x.val ∧ Stwo.P - x.val ≤ 2 ^ 30 := by omega
  generalize Stwo.P - x.val = n at eq pos
  generalize Felt.toFelt252 x = y at eq ⊢
  subst eq
  intro small
  have zero : (((-(n : ZMod Felt252Prime)).val + n : Nat) : ZMod Felt252Prime) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  omega

/-- Both projects take the same representative. -/
theorem val_eq (y : F) : (show Fe from y).val = ZMod.val y := by
  have e : (show Fe from y) = ofNat' (ZMod.val y) := by
    rw [← natCast_eq, ZMod.natCast_zmod_val]
  exact (congrArg Fin.val e).trans ((val_ofNat' _).trans
    (Nat.mod_eq_of_lt (ZMod.val_lt y)))

/-- The reading of formal-proofs, where the largest numbers are negative. -/
theorem lifts_signed : Lifts Felt.toFelt252 := by
  have p : Stwo.P = 2147483647 := rfl
  refine ⟨fun x h => signed_low x (by omega), fun x h => ?_⟩
  by_cases small : x.val < Stwo.P - 2 ^ 29 - 1
  · exact lifts_up.high x (signed_low x small ▸ h)
  · exact (signed_high x small (by rw [val_eq] at h; exact h)).elim

/-- Read a state. -/
def lift (f : K → Fe) (s : RegisterState K) : Air.State := ⟨f s.pc, f s.ap, f s.fp⟩

theorem lift_eq {f : K → Fe} (lifts : Lifts f) {s : RegisterState K} (pc : s.pc.val < 2 ^ 30)
    (ap : s.ap.val < 2 ^ 30) (fp : s.fp.val < 2 ^ 30) : lift f s = lift up s := by
  simp only [lift, lifts.low _ pc, lifts.low _ ap, lifts.low _ fp]

/-- The table supplies no address above `2^29`. `table_dom` proves this for a committed table. -/
def Dom (t : QM31.Tables) : Prop := ∀ a id, t.addressToId a = some id → a.val ≤ 2^29

theorem Dom.read {t : QM31.Tables} (d : Dom t) {a : K} {n : Nat} (h : t.read a = some n) : a.val ≤ 2^29 := by
  unfold QM31.Tables.read at h
  cases e : t.addressToId a with
  | none => rw [e] at h; cases h
  | some id => exact d a id e

/-- An address that did not wrap is the same in both fields. -/
theorem up_offset (b : K) (o : K) (hb : b.val < 2^30) (ho : o.val < 65536)
    (hr : (b + (o - 32768)).val ≤ 2^29) :
    up (b + (o - 32768)) = up b + ofInt ((o.val : Int) - 32768) := by
  set n := (b + (o - 32768)).val with hn
  have e : ((n + 32768 : Nat) : K) = ((b.val + o.val : Nat) : K) := by
    push_cast; rw [hn]; simp only [ZMod.natCast_zmod_val]; ring
  have v := congrArg ZMod.val e
  have p : Stwo.P = 2147483647 := rfl
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
  unfold up
  rw [← hn]
  change ((n : Nat) : F) = ((b.val : Nat) : F) + _
  rw [← intCast_eq]
  have : ((n + 32768 : Nat) : F) = ((b.val + o.val : Nat) : F) := congrArg _ v
  push_cast at this ⊢
  linear_combination this

theorem up_add (b : K) (n : Nat) (h : b.val + n < Stwo.P) : up (b + (n : K)) = up b + ofNat' n := by
  have : (b + (n : K)).val = b.val + n := by simpa using ZMod.val_natCast_of_lt h
  unfold up; rw [this]
  change ((b.val + n : Nat) : F) = ((b.val : Nat) : F) + ((n : Nat) : F)
  push_cast; rfl

variable {mem : Felt252 → Felt252} {t : RangeCheck.Tables mem}

theorem cell {a : K} {n : Nat}
    (h : (QM31.Tables.ofResolved t).read a = some n) : (mem (up a) : Fe) = ofNat' n :=
  QM31.Tables.read_resolved h

theorem cell_val {a : K} {n : Nat}
    (h : (QM31.Tables.ofResolved t).read a = some n) (lt : n < PRIME) :
    (show Fe from mem (up a)).val = n := by
  rw [show (show Fe from mem (up a)) = ofNat' n from cell h, val_ofNat', Nat.mod_eq_of_lt lt]

/-- The decoded word, in our decoder. -/
theorem fetched {pc : K} {i : CairoVM.DecodedInstruction}
    (rd : (QM31.Tables.ofResolved t).read pc = some i.encode) (valid : i.Valid) :
    Casm.decode (show Fe from mem (up pc)).val = some (instr i) ∧ Strict (instr i) := by
  obtain ⟨dec, strict⟩ := (decode_iff _ _).mp
    ⟨i, (CairoVM.decodeInstruction_ok_iff i.encode i).mpr ⟨valid, rfl⟩, rfl⟩
  obtain ⟨eq, -⟩ := Casm.encode_decode dec
  refine ⟨?_, strict⟩
  rw [cell_val rd (by rw [← eq]; exact Casm.encode_lt_prime _)]
  exact dec

/-- What both components have in common: narrow registers give `ext`, and all others `wide`. -/
theorem glue {f : K → Fe} (lifts : Lifts f) {mem : Air.Memory} {s u : RegisterState K}
    {i : Casm.Instruction} (pc : s.pc.val ≤ 2 ^ 29) (dec : Casm.decode (mem (up s.pc)).val = some i)
    (extended : i.opcodeExtension ≠ .stone)
    (move : ∃ a b : Nat, a ≤ 2 ∧ b ≤ 1 ∧ u = ⟨s.pc + (a : K), s.ap + (b : K), s.fp⟩)
    (near : s.ap.val < 2 ^ 29 → s.fp.val < 2 ^ 29 → Air.Step mem (lift up s) (lift up u)) :
    Air.Step mem (lift f s) (lift f u) := by
  have big : Stwo.P = 2147483647 := rfl
  by_cases narrow : (lift f s).Narrow
  · have ap := lifts.high _ narrow.1
    have fp := lifts.high _ narrow.2
    have st := near ap fp
    obtain ⟨a, b, ha, hb, rfl⟩ := move
    have grow (x : K) (n : Nat) (hx : x.val ≤ 2 ^ 29) (hn : n ≤ 2) : (x + (n : K)).val < 2 ^ 30 := by
      have := ZMod.val_add_le x (n : K)
      have := ZMod.val_natCast_of_lt (n := Stwo.P) (a := n) (by omega)
      omega
    rwa [lift_eq lifts (by omega) (by omega) (by omega),
      lift_eq lifts (grow _ _ pc ha) (grow _ _ (le_of_lt ap) (by omega)) (by simp only; omega)]
  · exact .wide (by rw [show (lift f s).pc = up s.pc from lifts.low _ (by omega)]; exact dec) extended
      narrow

section Packed

open CairoVM.Refinement.Air.QM31 CairoVM.Refinement.Air.QM31OpcodeExecution

set_option maxHeartbeats 1600000 in
/-- An accepted packed row with narrow registers. -/
theorem packed_ext {r : Row} (h : r.Accepts (Tables.ofResolved t)) (dom : Dom (Tables.ofResolved t))
    (ap : r.state.ap.val < 2 ^ 29) (fp : r.state.fp.val < 2 ^ 29) :
    Air.Step mem (lift up r.state) (lift up r.successor) := by
  replace ap := lt_trans ap (by decide : 2 ^ 29 < 2 ^ 30)
  replace fp := lt_trans fp (by decide : 2 ^ 29 < 2 ^ 30)
  obtain ⟨rd, okd, tag, sel⟩ := decoded h
  obtain ⟨valid, -⟩ := (CairoVM.decodeInstruction_ok_iff _ _).mp okd
  obtain ⟨dec, strict⟩ := fetched rd valid
  have pc := dom.read rd
  obtain ⟨h0, h1, h2⟩ := offsetBounds h
  obtain ⟨m0, m1, md⟩ := Row.memory_result h
  obtain ⟨ad, a0, a1⟩ := Row.operand_addresses h
  set j := instr (instruction r) with hj
  have ext : j.opcodeExtension = .qm31 := rfl
  obtain ⟨-, src, op, upd⟩ := strict.packed ext
  have off (o : K) (ho : o.val < 65536) : (Casm.Offset.mk (offset o)).val = (o.val : Int) - 32768 := by
    simp [Casm.Offset.val, offset, Fin.ofNat, Nat.mod_eq_of_lt ho]
  -- operands
  have dstV : (Air.Memory.at mem ((lift up r.state).base j.dstRegister) j.off0) =
      ofNat' (pack ((flagOperation r.addFlag).spec r.op0.element r.op1.element)).val := by
    rw [← cell md]
    have b := dom.read md
    have base : (lift up r.state).base j.dstRegister =
        up (if r.dstFp = 1 then r.state.fp else r.state.ap) := by
      rcases h.dstFp.cases with e | e <;>
        simp [hj, instr, instruction, mode, Mode.instruction, e, Air.State.base, lift]
    rw [ad] at b ⊢
    rw [up_offset _ _ (by split <;> assumption) h0 b, ← off _ h0, ← base]; rfl
  have op0V : (Air.Memory.at mem ((lift up r.state).base j.op0Register) j.off1) =
      ofNat' (pack r.op0.element).val := by
    rw [← cell m0]
    have b := dom.read m0
    have base : (lift up r.state).base j.op0Register =
        up (if r.op0Fp = 1 then r.state.fp else r.state.ap) := by
      rcases h.op0Fp.cases with e | e <;>
        simp [hj, instr, instruction, mode, Mode.instruction, e, Air.State.base, lift]
    rw [a0] at b ⊢
    rw [up_offset _ _ (by split <;> assumption) h1 b, ← off _ h1, ← base]; rfl
  have op1V : Air.operand1 mem j (lift up r.state) = ofNat' (pack r.op1.element).val := by
    rw [← cell m1]
    have b := dom.read m1
    have im := h.immediateOffset
    rcases a1 with ⟨e, f, _, eq⟩ | ⟨e, f, _, eq⟩ | ⟨e, f, _, eq⟩
    · have o2 : r.state.pc + 1 = r.state.pc + (r.offset2 - 32768) := by
        rw [e, one_mul] at im; linear_combination -im
      rw [eq, o2] at b ⊢
      rw [up_offset _ _ (by omega) h2 b, ← off _ h2]
      simp [Air.operand1, hj, instr, instruction, mode, Mode.instruction, e, lift, Air.Memory.at]
    · rw [eq] at b ⊢
      rw [up_offset _ _ fp h2 b, ← off _ h2]
      simp [Air.operand1, hj, instr, instruction, mode, Mode.instruction, e, f, lift, Air.Memory.at]
    · rw [eq] at b ⊢
      rw [up_offset _ _ ap h2 b, ← off _ h2]
      simp [Air.operand1, hj, instr, instruction, mode, Mode.instruction, e, f, lift, Air.Memory.at]
  have succ : lift up r.successor = Air.extended j (lift up r.state) := by
    have p : Stwo.P = 2147483647 := rfl
    rw [Row.next_registers h]
    refine Air.State.ext ?_ ?_ rfl
    · rcases a1 with ⟨e, f, -⟩ | ⟨e, f, -⟩ | ⟨e, f, -⟩
      · refine Eq.trans ?_ ((up_add r.state.pc 2 (by omega)).trans ?_) <;>
          simp [lift, Air.extended, hj, instr, instruction, mode, Mode.instruction, e, Casm.Instruction.size]
      all_goals
        refine Eq.trans ?_ ((up_add r.state.pc 1 (by omega)).trans ?_) <;>
          simp [lift, Air.extended, hj, instr, instruction, mode, Mode.instruction, e, f, Casm.Instruction.size]
    · by_cases inc : r.apAdd1 = 1
      · refine Eq.trans (by simp [lift, inc]) ((up_add r.state.ap 1 (by omega)).trans ?_)
        simp [lift, Air.extended, hj, instr, instruction, mode, Mode.instruction, inc,
          CairoVM.DecodedInstruction.apUpdate]
        rfl
      · simp [lift, Air.extended, hj, instr, instruction, mode, Mode.instruction, inc,
          CairoVM.DecodedInstruction.apUpdate]
  rw [succ]
  refine .ext dec upd ?_
  unfold Air.Extension
  rw [ext]
  refine ⟨op, src, ?_⟩
  rw [dstV, op0V, op1V]
  have res : j.res = (match flagOperation r.addFlag with | .add => .add | .mul => .mul) := by
    rcases h.addFlag.cases with e | e <;>
      simp [hj, instr, instruction, mode, Mode.instruction, e, flagOperation, CairoVM.DecodedInstruction.res]
  have pk (e : CairoVM.Execution.QM31.Element) : ofNat' (pack e).val = pack e :=
    Fin.ext (by rw [val_ofNat']; exact Nat.mod_eq_of_lt (pack e).isLt)
  simp only [pk]
  rw [res]
  have pi := VMAgreement.Packed.packed_iff (pack r.op0.element) (pack r.op1.element)
    (pack ((flagOperation r.addFlag).spec r.op0.element r.op1.element)) (.felt 0)
  cases e : flagOperation r.addFlag
  · rw [e] at pi; exact pi.1.mpr ⟨_, _, rfl, rfl, rfl⟩
  · rw [e] at pi; exact pi.2.mpr ⟨_, _, rfl, rfl, rfl⟩

/-- **An accepted packed row is a step.** -/
theorem packed_row {f : K → Fe} (lifts : Lifts f) {r : Row} (h : r.Accepts (Tables.ofResolved t))
    (dom : Dom (Tables.ofResolved t)) : Air.Step mem (lift f r.state) (lift f r.successor) := by
  obtain ⟨rd, okd, -, -⟩ := decoded h
  obtain ⟨valid, -⟩ := (CairoVM.decodeInstruction_ok_iff _ _).mp okd
  refine glue lifts (dom.read rd) (fetched rd valid).1 (by simp [instr, instruction, Mode.instruction]) ?_
    fun ap fp => packed_ext h dom ap fp
  refine ⟨if r.immediate = 1 then 2 else 1, if r.apAdd1 = 1 then 1 else 0, ?_, ?_, ?_⟩
  · split <;> decide
  · split <;> decide
  · rw [Row.next_registers h]
    refine RegisterState.ext ?_ ?_ rfl <;> simp only <;> split <;> simp

end Packed

section Blake

open CairoVM.Refinement.Air.QM31 (IsBit)
open CairoVM.Refinement.Air.Blake CairoVM.Refinement.Air.BlakeOpcodeExecution
open VMAgreement.Blake (words compress_eq)

theorem words_get {n : Nat} (v : Vector UInt32 n) (i : Fin n) : ((words v).get i).toNat = v[i].toNat := by
  simp [words, Vector.get]

theorem pointed {p : K} {n : Nat} (hp : p.val < 2^29)
    (hn : n ≤ 16) (v : Vector UInt32 n)
    (h : ∀ i : Fin n, (QM31.Tables.ofResolved t).read (p + (i.val : K)) = some v[i].toNat) :
    Air.Words mem (up p) (words v) := by
  intro i
  have P : Stwo.P = 2147483647 := rfl
  rw [← up_add p i.val (by have := i.isLt; omega), words_get]
  exact cell_val (h i) (lt_trans (v[i].toNat_lt_size) (by decide))

theorem pointer {a p : K} (h : PointerAt (QM31.Tables.ofResolved t) a p) : (mem (up a) : Fe) = up p := cell h.1

-- Compression stays folded, so a wrong finalization flag fails at once instead of unfolding ten rounds.
seal HairyCairoSpec.Casm.Blake.compress in
/-- The extension of the word selects the finalization flag. -/
theorem extension_blake {m : Air.Memory} {i : Casm.Instruction} {s : Air.State} {last : Bool}
    (e : i.opcodeExtension = if last then .blake2sFinalize else .blake2s) (h : Air.Blake m i s last) :
    Air.Extension m i s := by
  unfold Air.Extension
  cases last <;> simp only [e, Bool.false_eq_true, if_false, if_true] <;> exact h

/-- The offsets of any word fit in 16 bits, because reduction never makes a number larger. -/
theorem offsets_small (w : Nat) : (QM31.DecodeTuple.ofWord w).offset0.val < 65536 ∧
    (QM31.DecodeTuple.ofWord w).offset1.val < 65536 ∧ (QM31.DecodeTuple.ofWord w).offset2.val < 65536 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact ((ZMod.val_natCast _ _).trans_le (Nat.mod_le _ _)).trans_lt (Nat.mod_lt _ (by decide))

/-- The gate of the extension column makes the interpolated start of the rounds the start that belongs to
the finalization flag. -/
theorem start_of_gate {x : K} (gate : (x - 1) * (x - 2) = 0) (c : CairoVM.Execution.Blake.Chain)
    (count : UInt32) : initialFromTag c count (x - 1) = initial c count (decide (x = 2)) := by
  by_cases last : x = 2
  · have one : x - 1 = 1 := by linear_combination last
    rw [one, decide_eq_true last, initial_finalized]
  · rw [(mul_eq_zero.mp gate).resolve_right (sub_ne_zero.mpr last), decide_eq_false last, initial_ordinary]

set_option maxHeartbeats 1600000 in
/-- A satisfied Blake2s row with narrow registers. The ten rounds are part of the premise. -/
theorem blake_ext {r : OpcodeRow} (h : r.Satisfied (QM31.Tables.ofResolved t)) (dom : Dom (QM31.Tables.ofResolved t))
    (ap : r.state.ap.val < 2 ^ 29) (fp : r.state.fp.val < 2 ^ 29) :
    Air.Step mem (lift up r.state) (lift up r.successor) := by
  replace ap := lt_trans ap (by decide : 2 ^ 29 < 2 ^ 30)
  replace fp := lt_trans fp (by decide : 2 ^ 29 < 2 ^ 30)
  have P : Stwo.P = 2147483647 := rfl
  have rd := encoded h
  obtain ⟨dec, strict⟩ := fetched rd (instruction_valid r)
  have pc := dom.read rd
  obtain ⟨w, _, _, tup⟩ := h.decode
  obtain ⟨h0, h1, h2⟩ : r.off0.val < 65536 ∧ r.off1.val < 65536 ∧ r.off2.val < 65536 :=
    by simpa only [tup] using offsets_small w
  set j := instr (instruction r) with hj
  have ext : j.opcodeExtension = if r.finalFlag then .blake2sFinalize else .blake2s := by
    cases e : r.finalFlag <;>
      simp [hj, instr, instruction, build, e, CairoVM.Execution.Blake.blockExtension]
  obtain ⟨op, src, res, upd⟩ := strict.blake (by rw [ext]; cases r.finalFlag <;> simp)
  have off (o : K) (ho : o.val < 65536) : (Casm.Offset.mk (Fin.ofNat 65536 o.val)).val =
      (o.val : Int) - 32768 := by
    simp [Casm.Offset.val, Fin.ofNat, Nat.mod_eq_of_lt ho]
  have place (f o : K) (bit : IsBit f) (ho : o.val < 65536) {n : Nat}
      (h : (QM31.Tables.ofResolved t).read (r.base f o) = some n) :
      up (r.base f o) = up (if f = 1 then r.state.fp else r.state.ap) + ofInt ((o.val : Int) - 32768) := by
    have b := dom.read h
    rw [OpcodeRow.base_address r bit] at b ⊢
    have := up_offset (if f = 1 then r.state.fp else r.state.ap) o (by split <;> assumption) ho
      (by convert b using 3)
    convert this using 3
  have regB (f : K) : (lift up r.state).base (match reg (decide (f = 1)) with | .ap => .ap | .fp => .fp) =
      up (if f = 1 then r.state.fp else r.state.ap) := by
    by_cases e : f = 1 <;> simp [reg, e, Air.State.base, lift]
  have cntr := WordRead.read_nat h.counter
  have dstV : Air.Memory.at mem ((lift up r.state).base j.dstRegister) j.off0 =
      (mem (up (r.base r.dstFp r.off0)) : Fe) := by
    rw [place _ _ h.dstBit h0 cntr, ← off _ h0, ← regB]; rfl
  have op0V : Air.Memory.at mem ((lift up r.state).base j.op0Register) j.off1 = up r.hPtr := by
    rw [← pointer h.hPtr, place _ _ h.op0Bit h1 h.hPtr.1, ← off _ h1, ← regB]; rfl
  have op1V : Air.operand1 mem j (lift up r.state) = up r.msgPtr := by
    rw [← pointer h.messagePtr, place _ _ h.op1Bit h2 h.messagePtr.1, ← off _ h2]
    by_cases e : r.op1Fp = 1 <;> simp [Air.operand1, hj, instr, instruction, build, e, lift, Air.Memory.at]
  have holds : Air.Blake mem j (lift up r.state) r.finalFlag := by
    refine ⟨op, res, src.symm, words r.h, words r.message, r.counter.toBitVec, ?_, ?_, ?_, ?_⟩
    · rw [op0V]; exact pointed h.hPtr.2 (by decide) _ fun i => WordRead.read_nat (h.inputs i)
    · rw [op1V]; exact pointed h.messagePtr.2 (by decide) _ (OpcodeRow.message_at h)
    · rw [dstV]; exact cell_val cntr (lt_trans r.counter.toNat_lt_size (by decide))
    · rw [← compress_eq, show (mem (lift up r.state).ap : Fe) = up r.outPtr from pointer h.outputPtr]
      exact pointed h.outputPtr.2 (by decide) _
        (OpcodeRow.output_of_initial h (h.initial.trans (start_of_gate h.tagGate _ _)))
  have succ : lift up r.successor = Air.extended j (lift up r.state) := by
    rw [OpcodeRow.registers h]
    apply Air.State.ext
    · refine (up_add r.state.pc 1 (by omega)).trans ?_
      by_cases e : r.op1Fp = 1 <;>
        simp [Air.extended, lift, hj, instr, instruction, build, e, Casm.Instruction.size]
    · rcases h.apBit.cases with e | e
      · simp [Air.extended, lift, hj, instr, instruction, build, e, CairoVM.DecodedInstruction.apUpdate]
      · refine Eq.trans ?_ ((up_add r.state.ap 1 (by omega)).trans ?_)
        · simp [lift, e]
        · simp [Air.extended, lift, hj, instr, instruction, build, e, CairoVM.DecodedInstruction.apUpdate]
          rfl
    · rfl
  rw [succ]
  exact .ext dec upd (extension_blake ext holds)

/-- **A satisfied Blake2s row is a step.** -/
theorem blake_row {f : K → Fe} (lifts : Lifts f) {r : OpcodeRow}
    (h : r.Satisfied (QM31.Tables.ofResolved t))
    (dom : Dom (QM31.Tables.ofResolved t)) :
    Air.Step mem (lift f r.state) (lift f r.successor) := by
  have rd := encoded h
  refine glue lifts (dom.read rd) (fetched rd (instruction_valid r)).1 ?_ ?_
    fun ap fp => blake_ext h dom ap fp
  · cases e : r.finalFlag <;>
      simp [instr, instruction, build, e, CairoVM.Execution.Blake.blockExtension]
  · rcases h.apBit.cases with a | a
    · exact ⟨1, 0, by decide, by decide, by simp [OpcodeRow.successor, a]⟩
    · exact ⟨1, 1, by decide, by decide, by simp [OpcodeRow.successor, a]⟩

end Blake

/-- The committed address table supplies no address above `2^29`. -/
theorem table_dom (t : CairoVM.Refinement.Air.ResolvedReads.Tables) : Dom t.opcode := by
  intro a id h
  change t.addresses.idAt a = some id at h
  obtain ⟨c, r, rfl, -, -⟩ := (t.addresses.active_iff a id).mp h
  rw [CairoVM.Refinement.Air.AddressTable.key_val]
  have cap := t.addressShape.capacity
  have := r.isLt
  have := c.isLt
  have : c.val * t.addressShape.height ≤ 15 * t.addressShape.height := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **From the raw columns of the packed component to a step.** -/
theorem packed_check {f : K → Fe} (lifts : Lifts f) {cols find s u}
    (ok : CairoVM.Refinement.Air.QM31OpcodeExecution.check cols (QM31.Tables.ofResolved t) find s u = true)
    (dom : Dom (QM31.Tables.ofResolved t)) : Air.Step mem (lift f s) (lift f u) := by
  obtain ⟨h, rfl, rfl⟩ := CairoVM.Refinement.Air.QM31OpcodeExecution.raw_accepts ok
  exact packed_row lifts h dom

open CairoVM.Refinement.Air.BlakeOpcodeExecution in
/-- **From the raw columns of the Blake2s opcode component to a step.** `rows` is a premise: ten linked
rounds, each correct on 32-bit words, and the output words. -/
theorem blake_check {f : K → Fe} (lifts : Lifts f) {cols seq s u} {w : RoundWitness}
    (ok : check cols seq (QM31.Tables.ofResolved t)
      (roundLookup seq (packed (CairoVM.Refinement.Air.ActiveOpcode.columns cols) 21) w) s u = true)
    (rows : CompressionRows (QM31.Tables.ofResolved t) seq (CairoVM.Refinement.Air.ActiveOpcode.columns cols) w)
    (dom : Dom (QM31.Tables.ofResolved t)) : Air.Step mem (lift f s) (lift f u) := by
  obtain ⟨h, rfl, rfl⟩ := checked_row ok w (resolved_of_check ok w rows)
  exact blake_row lifts h dom

/-- `packed_check` for committed tables, in the reading of formal-proofs. No premise about addresses is
left. -/
theorem packed_committed (t : CairoVM.Refinement.Air.ResolvedReads.Tables) {cols find s u}
    (ok : CairoVM.Refinement.Air.QM31OpcodeExecution.check cols t.opcode find s u = true) :
    Air.Step t.memory (lift Felt.toFelt252 s) (lift Felt.toFelt252 u) :=
  packed_check lifts_signed ok (table_dom t)

open CairoVM.Refinement.Air.BlakeOpcodeExecution in
/-- The same for Blake2s. -/
theorem blake_committed (t : CairoVM.Refinement.Air.ResolvedReads.Tables) {cols seq s u}
    {w : RoundWitness} (ok : check cols seq t.opcode
      (roundLookup seq (packed (CairoVM.Refinement.Air.ActiveOpcode.columns cols) 21) w) s u = true)
    (rows : CompressionRows t.opcode seq (CairoVM.Refinement.Air.ActiveOpcode.columns cols) w) :
    Air.Step t.memory (lift Felt.toFelt252 s) (lift Felt.toFelt252 u) :=
  blake_check lifts_signed ok rows (table_dom t)

end VMAgreement.Rows
