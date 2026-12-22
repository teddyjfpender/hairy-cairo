import HairyCairoSpec.Casm.Semantics

/-!
# From assembly semantics to a step

`Instr.sem_of_step` says what a step does. To show that an accepted memory exists one also needs
the converse: an instruction whose assembly semantics holds can be executed. `Instr.step_of_sem`
proves it for the instructions of forward code, at every load address, in a total memory.
-/

namespace HairyCairoSpec.Casm

/-- Instructions without a call, an extension or a computed jump. -/
def Instr.plain (ins : Instr) : Bool :=
  match ins.body with
  | .assertEq _ _ | .addAp _ | .ret | .jump (.imm _) _ | .jnz (.imm _) _ => true
  | _ => false

private theorem fetched {mem : Memory} {pc : Nat} {ins : Instr} (hl : Loaded mem pc ins.words) :
    ∃ w : Felt, mem pc = some w ∧ decode w.val = some ins.repr.1 := by
  have h0 := hl 0 (by simp [Instr.words])
  simp only [Nat.add_zero, Instr.words, List.getElem_cons_zero] at h0
  refine ⟨_, h0, ?_⟩
  have hlt := encode_lt_prime ins.repr.1
  rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
    decode_encode _ ins.repr_wellFormed]

private theorem read_cell {mem : Memory} {s : Registers} {c : CellRef} {x : Felt}
    (h : c.read mem s = some x) :
    ∃ a, Casm.addr (s.base c.register) c.offset = some a ∧ mem a = some x :=
  Option.bind_eq_some_iff.mp h

private theorem unused {mem : Memory} {s : Registers} (total : ∀ a, (mem a).isSome)
    (frame : 1 ≤ s.fp) : ∃ a x, Casm.addr s.fp (-1) = some a ∧ mem a = some x := by
  obtain ⟨x, h⟩ := Option.isSome_iff_exists.mp (total (s.fp - 1))
  refine ⟨s.fp - 1, x, ?_, h⟩
  simp only [Casm.addr]
  rw [ite_eq_right (by omega)]
  exact congrArg some (by omega)

/-- The operands of an instruction exist if its right-hand side has a value. Unused operands
read the cell below `fp`. -/
theorem ResOperand.operands {r : ResOperand} {mem : Memory} {s : Registers} {x : Felt}
    (total : ∀ a, (mem a).isSome) (frame : 1 ≤ s.fp)
    (himm : ∀ v, r.desc.imm = some v → mem (s.pc + 1) = some (Felt.ofInt v))
    (h : r.eval mem s = some x) :
    ∃ a y b z, Casm.addr (s.base r.desc.op0Register) r.desc.off1 = some a ∧ mem a = some y ∧
      op1AddressOf r.desc.op1Addr s y r.desc.off2 = some b ∧ mem b = some z ∧
      computeRes r.desc.res y z = some x := by
  obtain ⟨d, w, hd, hw⟩ := unused total frame
  cases r with
  | deref c =>
    obtain ⟨b, hb, hx⟩ := read_cell h
    exact ⟨d, w, b, x, hd, hw, (op1AddressOf_toOp1Addr ..).trans hb, hx, rfl⟩
  | doubleDeref c k =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, hy⟩ := read_cell hp
    obtain ⟨b, hb, hx⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨a, p, b, x, ha, hy, hb, hx, rfl⟩
  | imm v => exact ⟨d, w, _, x, hd, hw, addr_pc_one _, (himm v rfl).trans h, rfl⟩
  | binOp op p q =>
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a, ha, hy⟩ := read_cell hy
    cases q with
    | deref q =>
      obtain ⟨b, hb, hz⟩ := read_cell hz
      exact ⟨a, y, b, z, ha, hy, (op1AddressOf_toOp1Addr ..).trans hb, hz, by
        cases op <;> rfl⟩
    | imm v =>
      exact ⟨a, y, _, z, ha, hy, addr_pc_one _, (himm v rfl).trans hz, by
        cases op <;> rfl⟩

/-- **A plain instruction whose semantics holds can be executed.** -/
theorem Instr.step_of_sem {ins : Instr} {mem : Memory} {s t : Registers} (hv : ins.valid = true)
    (hl : Loaded mem s.pc ins.words) (plain : ins.plain = true) (total : ∀ a, (mem a).isSome)
    (frame : 1 ≤ s.fp) (h : ins.Sem mem s t) : Step mem s t := by
  have hok := Instr.offsetOk_of_valid hv
  have himm := loaded_imm hl
  have hsize := ins.size_eq
  obtain ⟨word, fetch, dec⟩ := fetched hl
  obtain ⟨d, w, hd, hw⟩ := unused total frame
  have low : (Offset.ofInt (-1)).val = -1 := Offset.val_ofInt (by decide)
  rcases ins with ⟨body, inc⟩
  cases body with
  | qm31 | blake | call => cases plain
  | assertEq a r =>
    obtain ⟨⟨x, hx, hr⟩, pc, ap, fp⟩ := h
    have h0 := Offset.val_ofInt (hok a.offset (by simp [Instr.rawOffsets]))
    have h1 := Offset.val_ofInt (hok r.desc.off1 (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (hok r.desc.off2 (by simp [Instr.rawOffsets]))
    obtain ⟨e, he, hx⟩ := read_cell hx
    obtain ⟨p, y, q, z, hp, hy, hq, hz, res⟩ := r.operands total frame himm hr
    refine .mk (o := ⟨x, y, z, some x⟩) fetch dec trivial (h0 ▸ he) (h1 ▸ hp) hx hy
      ((congrArg (op1AddressOf _ s _) h2).trans hq) hz res.symm rfl (by rw [pc, hsize]; rfl) ?_
        fp.symm
    rw [ap]
    cases inc <;> rfl
  | addAp r =>
    obtain ⟨x, hr, pc, ap, fp⟩ := h
    have h1 := Offset.val_ofInt (hok r.desc.off1 (by simp [Instr.rawOffsets]))
    have h2 := Offset.val_ofInt (hok r.desc.off2 (by simp [Instr.rawOffsets]))
    obtain ⟨p, y, q, z, hp, hy, hq, hz, res⟩ := r.operands total frame himm hr
    exact .mk (o := ⟨w, y, z, some x⟩) fetch dec trivial (low ▸ hd) (h1 ▸ hp) hw hy
      ((congrArg (op1AddressOf _ s _) h2).trans hq) hz res.symm trivial
        (by rw [pc, hsize]; rfl) (by rw [ap]; rfl) fp.symm
  | jump target rel =>
    cases target with
    | deref => cases plain
    | imm v =>
      obtain ⟨x, hx, pc, ap, fp⟩ := h
      have one : (Offset.ofInt 1).val = 1 := Offset.val_ofInt (by decide)
      refine .mk (o := ⟨w, w, x, some x⟩) fetch dec trivial (low ▸ hd) (low ▸ hd) hw hw
        ((congrArg (Casm.addr s.pc) one).trans (addr_pc_one _)) ((himm v rfl).trans hx) rfl trivial
        ?_ ?_ fp.symm
      · rw [pc]; cases rel <;> rfl
      · rw [ap]; cases inc <;> rfl
  | jnz target c =>
    cases target with
    | deref => cases plain
    | imm v =>
      obtain ⟨x, hx, zero, other, ap, fp⟩ := h
      have one : (Offset.ofInt 1).val = 1 := Offset.val_ofInt (by decide)
      have h0 := Offset.val_ofInt (hok c.offset (by simp [Instr.rawOffsets]))
      obtain ⟨e, he, hx⟩ := read_cell hx
      refine .mk (o := ⟨x, w, Felt.ofInt v, none⟩) fetch dec trivial (h0 ▸ he) (low ▸ hd) hx hw
        ((congrArg (Casm.addr s.pc) one).trans (addr_pc_one _)) (himm v rfl) rfl trivial ?_ ?_
        fp.symm
      · change some (if x = 0 then _ else _) = _
        split
        · rename_i eq; rw [zero eq, hsize]
        · rename_i ne
          obtain ⟨_, hv, pc⟩ := other ne
          cases hv
          rw [pc]
      · rw [ap]; cases inc <;> rfl
  | ret =>
    obtain ⟨r, f, hr, hf, pc, ap, fp⟩ := h
    have two : (Offset.ofInt (-2)).val = -2 := Offset.val_ofInt (by decide)
    obtain ⟨a, ha, hr⟩ := read_cell hr
    obtain ⟨b, hb, hf⟩ := read_cell hf
    exact .mk (o := ⟨f, r, r, some r⟩) fetch dec trivial (two ▸ hb) (low ▸ ha) hf hr
      ((congrArg (Casm.addr s.fp) low).trans ha) hr rfl trivial
        (by rw [pc]; rfl) (by rw [ap]; rfl) fp.symm

end HairyCairoSpec.Casm
