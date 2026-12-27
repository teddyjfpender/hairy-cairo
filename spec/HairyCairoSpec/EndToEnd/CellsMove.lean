import HairyCairoSpec.EndToEnd.CellsStep

/-!
# One step inside a function

Every flat step from a node that passes `Cert.node` is a step of typed cells, and it leads to a node whose facts
hold. This file has assertions and jumps. `CellsCall` has calls and returns.
-/

namespace HairyCairoSpec.EndToEnd.Cells

open HairyCairoSpec.Casm HairyCairoSpec.Casm.Segmented

/-! ## The clauses of the typed machine -/

/-- The next registers are 64-bit. -/
def Wide (t : State) : Prop := t.pc.Small ∧ t.ap < 2 ^ 64 ∧ t.fp < 2 ^ 64

theorem plain_clauses {m : Store} {i : Instruction} {s t : State} {x y b : Segmented.Cell}
    (stone : i.opcodeExtension = .stone) (nop : i.opcode = .nop) (shape : i.dedicated = true)
    (notJump : i.pcUpdate ≠ .jump) (number : b.kind = none) (seg : t.pc.segment = s.pc.segment) (fp : t.fp = s.fp)
    (width : Wide t) : operandClauses m i s t x y b = [] := by
  unfold Wide at width
  simp only [Instruction.dedicated, stone, nop] at shape
  cases pc : i.pcUpdate <;> cases ap : i.apUpdate <;>
    simp only [pc, ap, Bool.and_eq_true, beq_iff_eq, ne_eq, not_true_eq_false, reduceCtorEq, and_false,
      false_and, Bool.or_eq_true, or_self] at shape notJump
  all_goals
    simp [operandClauses, stone, nop, pc, ap, seg, fp, need, number, resultKind, shape]
    exact ⟨width.1, width.2.1, by omega⟩

theorem assert_clauses {m : Store} {i : Instruction} {s t : State} {x y b : Segmented.Cell}
    (stone : i.opcodeExtension = .stone) (eq : i.opcode = .assertEq) (shape : i.dedicated = true)
    (kinds : resultKind i.res y.kind b.kind = some x.kind) (seg : t.pc.segment = s.pc.segment) (fp : t.fp = s.fp)
    (width : Wide t) : operandClauses m i s t x y b = [] := by
  unfold Wide at width
  simp only [Instruction.dedicated, stone, eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at shape
  have ap : i.apUpdate ≠ .add := by rcases shape.2.1.2 with h | h <;> simp [h]
  simp [operandClauses, stone, eq, shape.2.1.1, seg, fp, need, kinds, ap]
  exact ⟨width.1, width.2.1, by omega⟩

theorem call_clauses {m : Store} {i : Instruction} {s t : State} {x y b : Segmented.Cell}
    (stone : i.opcodeExtension = .stone) (call : i.opcode = .call) (res : i.res = .op1) (pc : i.pcUpdate = .jumpRel)
    (ap : i.apUpdate = .add2) (saved : x.kind = some 1 ∧ y.kind = some s.pc.segment) (number : b.kind = none)
    (seg : t.pc.segment = s.pc.segment) (fp : t.fp = s.ap + 2) (width : Wide t) : operandClauses m i s t x y b = [] := by
  unfold Wide at width
  simp [operandClauses, stone, call, res, pc, ap, saved, number, seg, fp, need, resultKind]
  exact ⟨width.1, width.2.1, by omega⟩

theorem ret_clauses {m : Store} {i : Instruction} {s t : State} {x y b : Segmented.Cell}
    (stone : i.opcodeExtension = .stone) (ret : i.opcode = .ret) (res : i.res = .op1) (pc : i.pcUpdate = .jump)
    (ap : i.apUpdate = .regular) (seg : b.kind = some t.pc.segment) (fp : t.fp = x.low) (width : Wide t) :
    operandClauses m i s t x y b = [] := by
  unfold Wide at width
  simp [operandClauses, stone, ret, res, pc, ap, seg, fp, need, resultKind]
  exact ⟨width.1, width.2.1, by omega⟩

/-! ## Parts of a flat step -/

section

variable {c : Cert} {ws : List Int} {base halt first last top : Nat} {mem : Memory} {K : Settled} {e : Env}
  {o ap fp : Nat} {i : Instruction}

/-- The operands of a flat step at an offset of the code. -/
structure Opened (mem : Memory) (i : Instruction) (s t : Registers) (x : Casm.Operands) (dA aA bA : Nat) : Prop where
  /-- The destination address. -/
  atD : addr (s.base i.dstRegister) i.off0.val = some dA
  /-- The destination. -/
  valD : mem dA = some x.dst
  /-- The other operands. -/
  reads : Reads mem i s x.op0 x.op1 aA bA
  /-- The result. -/
  res : x.res = vmRes i.opcodeExtension i.res x
  /-- The assertion. -/
  asserts : opcodeHolds i s x
  /-- The next registers. -/
  pc : nextPc i s x = some t.pc
  /-- The next registers. -/
  ap : nextAp i s x = some t.ap
  /-- The next registers. -/
  fp : nextFp i s x = t.fp

theorem instr_lt {ws : List Int} (at1 : instrAt ws o = some i) : ∃ lt : o < ws.length, decode (Felt.ofInt ws[o]).val = some i := by
  unfold instrAt at at1
  obtain ⟨w, hw, dec⟩ := Option.bind_eq_some_iff.mp at1
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  exact ⟨lt, dec⟩

theorem opened (W : World c ws base halt first last mem) (at1 : instrAt ws o = some i) {t : Registers}
    (st : Casm.Step mem ⟨base + o, ap, fp⟩ t) : ∃ x dA aA bA, Opened mem i ⟨base + o, ap, fp⟩ t x dA aA bA := by
  obtain ⟨lt, dec⟩ := instr_lt at1
  cases st with
  | mk fetch decF _ dAt aAt dV aV bAt bV res eqs pc ap' fp' =>
    cases fetch.symm.trans (W.load o lt)
    cases decF.symm.trans dec
    exact ⟨_, _, _, _, dAt, dV, ⟨aAt, aV, bAt, bV⟩, res, eqs, pc, ap', fp'⟩

/-- An immediate. -/
theorem imm_value (W : World c ws base halt first last mem) (src : i.op1Addr = .imm) (one : i.off2.val = 1) {a x : Felt}
    {aA bA : Nat} (R : Reads mem i ⟨base + o, ap, fp⟩ a x aA bA) {w : Int} (hw : ws[o + 1]? = some w) : x = Felt.ofInt w := by
  obtain ⟨lt, hw⟩ := List.getElem?_eq_some_iff.mp hw
  have bAt := R.at1
  unfold op1Address op1AddressOf at bAt
  simp only [src, one] at bAt
  rw [addr_eq (by omega)] at bAt
  cases bAt
  have val := R.val1
  rw [show ((base + o : Nat) + (1 : Int)).toNat = base + (o + 1) by omega, W.load _ lt, hw] at val
  exact (Option.some.inj val).symm

/-- The typed immediate. -/
theorem imm_cell (W : World c ws base halt first last mem) (src : i.op1Addr = .imm) (one : i.off2.val = 1) (lt : o + 1 < ws.length)
    (a : Segmented.Cell) : (named o ap fp).source a i.op1Addr = some ⟨0, o⟩ ∧
      (store base halt c K mem).at ⟨0, o⟩ i.off2.val = some (.number (Felt.ofInt ws[o + 1])) := by
  refine ⟨by rw [src]; rfl, ?_⟩
  rw [one, ← W.word (K := K) lt]
  simp [Store.at, Pointer.move, show (0 : Int) ≤ (o : Int) + 1 by omega]

/-- A relative jump. -/
theorem target_eq (W : World c ws base halt first last mem) {w : Int} {n : Nat} (h : target o w n = true) (le : n ≤ ws.length) :
    (base + o + (Felt.ofInt w).val) % PRIME = base + n := by
  have := W.code; have := W.le; have := W.last63
  have h : (o : Int) + w = n := beq_iff_eq.mp h
  rw [Felt.val_ofInt, PRIME_eq]
  omega

/-- A typed step from its operands. -/
theorem typed_build (W : World c ws base halt first last mem) (at1 : instrAt ws o = some i) (shape : i.dedicated = true)
    (stone : i.opcodeExtension = .stone) (three : 3 ≤ fp) (le : fp ≤ ap) (ap63 : ap ≤ last) {t : Registers} {x : Casm.Operands} {dA aA bA : Nat}
    (O : Opened mem i ⟨base + o, ap, fp⟩ t x dA aA bA) (d1 : 1 ≤ dA) (a1 : 1 ≤ aA) {t' : State} {p : Pointer} {b : Segmented.Cell}
    (hp : (named o ap fp).source (stackCell base halt K aA x.op0) i.op1Addr = some p)
    (hb : (store base halt c K mem).at p i.off2.val = some b)
    (clauses : operandClauses (store base halt c K mem) i (named o ap fp) t' (stackCell base halt K dA x.dst)
      (stackCell base halt K aA x.op0) b = []) :
    Typed (· == .stone) (store base halt c K mem) (named o ap fp) t' := by
  obtain ⟨lt, dec⟩ := instr_lt at1
  have := W.last63
  have cell : ∀ {r : Register} {off : Offset} {A : Nat} {v : Felt}, addr ((⟨base + o, ap, fp⟩ : Registers).base r) off.val = some A →
      mem A = some v → 1 ≤ A → (store base halt c K mem).at ((named o ap fp).base r) off.val = some (stackCell base halt K A v) := by
    intro r off A v at_ val pos
    have := stack_cell (c := c) (K := K) (base := base) (halt := halt)
      (by cases r <;> simp only [Registers.base] <;> omega) (by cases r <;> simp only [Registers.base] <;> omega) at_ val pos
    cases r <;> exact this
  exact typed_iff.mpr ⟨_, i, _, _, b, p, W.word lt, dec, shape, beq_iff_eq.mpr stone, cell O.atD O.valD d1,
    cell O.reads.at0 O.reads.val0 a1, hp, hb, clauses⟩

theorem home_plain (W : World c ws base halt first last mem) (at1 : instrAt ws o = some i) (op : i.opcode ≠ .ret) :
    home (store base halt c K mem) (named o ap fp) = true := by
  obtain ⟨lt, dec⟩ := instr_lt at1
  unfold home
  simp [named, W.word lt, dec, op]

/-- A free cell belongs to the present frame. -/
theorem free_low (wf : e.wf = true) (F : Facts base mem K e ap fp) {q : Key} (look : e.look q = some .free) :
    (fp : Int) ≤ q.addr ap fp := by
  rw [← canon_addr F.dist]
  rcases look_cases look with listed | ⟨-, -, ahead⟩
  · generalize e.canon q = q at listed
    cases q with
    | ap y => exact ((wf_ap wf listed).2 rfl).elim
    | fp x => have := wf_fp wf listed; simp only [Key.addr]; omega
  · obtain ⟨y, hy, le⟩ := from_pos ahead
    rw [pos_addr F.dist hy]
    have := F.le
    omega

/-- A listed operand has an address above 0. -/
theorem held_pos (wf : e.wf = true) (F : Facts base mem K e ap fp) (G : Good base halt c.low top mem K) {pc : Nat} {r : Register} {off : Offset}
    {A : Nat} (at_ : addr ((⟨pc, ap, fp⟩ : Registers).base r) off.val = some A) {k : Kind} {v : Option Val} (h : e.held (key r off) = some (k, v)) :
    1 ≤ A := (G _ _ (held_cell wf F rfl rfl at_ h).1).1

/-- The operand that an instruction ignores. -/
theorem ignored_pos (three : 3 ≤ fp) {pc : Nat} {r : Register} {off : Offset} {A : Nat} (hr : r = .fp) (ho : off.val = -1)
    (at_ : addr ((⟨pc, ap, fp⟩ : Registers).base r) off.val = some A) : 1 ≤ A := by
  subst hr
  rw [ho] at at_
  simp only [Registers.base] at at_
  rw [addr_eq (by omega)] at at_
  cases at_
  omega

/-! ## Assertions -/

theorem result_held {f : Found} (h : c.result ws o e i = some f) : (i.res = .op1 ∧ i.op1Addr ≠ .op0) ∨
    ∃ k v, e.held (key i.op0Register i.off1) = some (k, v) := by
  unfold Cert.result at h
  split at h <;> rename_i res
  · unfold Cert.source at h
    split at h <;> rename_i src
    · exact .inl ⟨res, by rw [src]; nofun⟩
    · exact .inl ⟨res, by rw [src]; nofun⟩
    · exact .inl ⟨res, by rw [src]; nofun⟩
    · split at h
      · exact .inr ⟨_, _, ‹e.held _ = some _›⟩
      · exact .inr ⟨_, _, ‹e.held _ = some _›⟩
      · cases h
  · split at h
    · exact .inr ⟨_, _, ‹e.held _ = some _›⟩
    · cases h
  · split at h
    · exact .inr ⟨_, _, ‹e.held _ = some _›⟩
    · exact .inr ⟨_, _, ‹e.held _ = some _›⟩
    · exact .inr ⟨_, _, ‹e.held _ = some _›⟩
    · exact .inr ⟨_, _, ‹e.held _ = some _›⟩
    · cases h
  · cases h

theorem Good.mono {t0 t1 : Nat} (le : t0 ≤ t1) (G : Good base halt c.low t0 mem K) : Good base halt c.low t1 mem K :=
  fun a k h => let ⟨p, x, hx, f⟩ := G a k h; ⟨p, x, hx, Kind.fits_mono le f⟩

/-- **An assertion.** Its destination gets the kind of the result, and the typed machine accepts it. -/
theorem after_sound (W : World c ws base halt first last mem) (wf : e.wf = true) (F : Facts base mem K e ap fp)
    (G : Good base halt c.low top mem K) (t0 : first ≤ top) (t1 : top + c.step ≤ last) (three : 3 ≤ fp) (ap63 : ap ≤ last)
    (stone : i.opcodeExtension = .stone) (shape : i.dedicated = true) (eq : i.opcode = .assertEq)
    {t : Registers} {x : Casm.Operands} {dA aA bA : Nat} (O : Opened mem i ⟨base + o, ap, fp⟩ t x dA aA bA) {e' : Env}
    (h : c.after ws o e i = some e') : 1 ≤ dA ∧ 1 ≤ aA ∧ ∃ K1, Grows fp K K1 ∧ e'.wf = true ∧ Facts base mem K1 e' ap fp ∧
      Good base halt c.low (top + c.step) mem K1 ∧ ∀ K', Later K1 K' → Good base halt c.low last mem K' → ∃ p b,
        (named o ap fp).source (stackCell base halt K' aA x.op0) i.op1Addr = some p ∧
        (store base halt c K' mem).at p i.off2.val = some b ∧
        resultKind i.res (stackCell base halt K' aA x.op0).kind b.kind = some (stackCell base halt K' dA x.dst).kind := by
  have value : computeRes i.res x.op0 x.op1 = some x.dst := by
    have h := O.asserts
    simp only [opcodeHolds, eq] at h
    rw [← h, O.res, stone]
    rfl
  simp only [Instruction.dedicated, stone, eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at shape
  have imm1 : i.op1Addr = .imm → i.off2.val = 1 := fun h => shape.1.resolve_left (fun no => no h)
  have far : i.res ≠ .op1 → i.op1Addr ≠ .op0 := by
    intro no
    rcases shape.2.2 with h | h
    · exact (no h.1).elim
    · exact h.2
  unfold Cert.after at h
  have dAt := key_addr (s := ⟨base + o, ap, fp⟩) O.atD
  have both : ∀ f, c.result ws o e i = some f → 1 ≤ aA ∧ Finds c base halt (top + c.step) last mem K f x.dst fun K' => ∃ p b,
      (named o ap fp).source (stackCell base halt K' aA x.op0) i.op1Addr = some p ∧
      (store base halt c K' mem).at p i.off2.val = some b ∧
      resultKind i.res (stackCell base halt K' aA x.op0).kind b.kind = some f.kind.typed := by
    intro f found
    refine ⟨?_, result_sound W wf F G t0 t1 three ap63 imm1 far O.reads value found⟩
    rcases result_held found with ⟨res, src⟩ | ⟨k, v, held⟩
    · rcases shape.2.2 with h | h
      · have := h.2.resolve_left src
        exact ignored_pos three this.1 this.2 O.reads.at0
      · rcases h.1 with h | h <;> rw [res] at h <;> cases h
    · exact held_pos wf F G O.reads.at0 held
  have there : ∀ g, e.look (key i.dstRegister i.off0) = some g → g.holds base mem K dA := by
    intro g look
    have here := look_sound wf F look
    simp only at dAt
    rwa [dAt] at here
  split at h
  case h_3 => cases h
  · -- The destination has a kind.
    rename_i f k v found look
    obtain ⟨a1, S⟩ := both f found
    have here := there _ look
    split at h
    case isFalse => cases h
    rename_i same
    cases h
    subst same
    obtain ⟨pos, y, hy, fits⟩ := G _ _ here.2.1
    cases hy.symm.trans O.valD
    refine ⟨pos, a1, K.set dA f.kind, Settled.set_grows (.inr here.2.1) (fun no => nomatch no.symm.trans here.2.1),
      put_wf wf _ _ _, ?_, (G.set pos hy fits).mono (by omega), fun K' later G' => ?_⟩
    · have := put_sound wf F look (k := f.kind) (v := f.val.or v) (.inr (by simp only [dAt]; exact here.2.1)) (by
        simp only [dAt]
        intro v' eq
        cases fv : f.val with
        | some u => rw [fv] at eq; cases eq; exact ⟨_, hy, S.val _ fv⟩
        | none => rw [fv] at eq; exact here.2.2 v' eq)
      simpa only [dAt, Int.toNat_natCast] using this
    · have kind : K' dA = some f.kind := later _ _ (by simp [Settled.set])
      obtain ⟨p, b, h1, h2, h3⟩ := S.cell K' (fun a k h => later _ _ ((Settled.set_grows (lo := 0) (.inr here.2.1) fun _ => Nat.zero_le _).1 a k h)) G'
        (Kind.fits_mono (by omega) fits)
      exact ⟨p, b, h1, h2, by rw [h3, kind_of W G' kind O.valD]⟩
  · -- It is free.
    rename_i f found look
    obtain ⟨a1, S⟩ := both f found
    have here := there _ look
    split at h
    case isFalse => cases h
    rename_i sure
    cases h
    have low := free_low wf F look
    simp only [dAt] at low
    have none : K dA = none := here.2
    have fits := S.fits sure
    refine ⟨by omega, a1, K.set dA f.kind, Settled.set_grows (.inl none) (fun _ => by omega),
      put_wf wf _ _ _, ?_, (G.mono (by omega)).set (by omega) O.valD fits, fun K' later G' => ?_⟩
    · have := put_sound wf F look (k := f.kind) (v := f.val) (.inl rfl) (by
        simp only [dAt]
        exact fun v' eq => ⟨_, O.valD, S.val _ eq⟩)
      simpa only [dAt, Int.toNat_natCast] using this
    · have kind : K' dA = some f.kind := later _ _ (by simp [Settled.set])
      obtain ⟨p, b, h1, h2, h3⟩ := S.cell K' (fun a k h => later _ _ ((Settled.set_grows (lo := 0) (.inl none) fun _ => Nat.zero_le _).1 a k h)) G'
        (Kind.fits_mono (by omega) fits)
      exact ⟨p, b, h1, h2, by rw [h3, kind_of W G' kind O.valD]⟩

/-- `[x] = [x] + n` is never true. -/
theorem fails_sound (W : World c ws base halt first last mem) (stone : i.opcodeExtension = .stone) {t : Registers} {x : Casm.Operands}
    {dA aA bA : Nat} (O : Opened mem i ⟨base + o, ap, fp⟩ t x dA aA bA) (h : fails ws o i = true) : False := by
  simp only [fails, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨eq, res⟩, src⟩, one⟩, reg⟩, off⟩, w, hw, more⟩ := h
  have val := imm_value W src one O.reads hw
  have same : dA = aA := by
    have := O.atD
    rw [reg, off, O.reads.at0] at this
    exact (Option.some.inj this).symm
  subst same
  have same := Option.some.inj (O.valD.symm.trans O.reads.val0)
  have h := O.asserts
  simp only [opcodeHolds, eq] at h
  rw [O.res, stone] at h
  simp only [vmRes, res, computeRes, Option.some.injEq] at h
  have h := congrArg Fin.val h
  rw [Felt.val_add, same, val] at h
  have l1 := x.op0.isLt
  have l2 := (Felt.ofInt w).isLt
  generalize x.op0.val = p at h l1
  generalize (Felt.ofInt w).val = q at h l2 more
  rw [PRIME_eq] at h l1 l2
  omega

end

end HairyCairoSpec.EndToEnd.Cells
