import HairyCairoSpec.EndToEnd.CellsMove

/-!
# Jumps, calls and returns

A called function settles only cells of its own frame. What its caller knew about the cells below the call is
therefore still true after the return, whatever the function did and however often it called itself.
-/

namespace HairyCairoSpec.EndToEnd.Cells

open HairyCairoSpec.Casm HairyCairoSpec.Casm.Segmented

/-! ## Frames -/

/-- What stays true of a caller's node while a called function runs: the cells below `ap`. -/
structure Kept (base : Nat) (mem : Memory) (K : Settled) (e : Env) (ap fp : Nat) : Prop where
  /-- The frame begins below `ap`. -/
  le : fp ≤ ap
  /-- The static distance. -/
  dist : ∀ d, e.dist = some d → ap = fp + d
  /-- A listed cell below `ap`. -/
  cell : ∀ x ∈ e.cells, e.from 0 x.1 = false → x.1.addr ap fp < ap ∧ x.2.holds base mem K (x.1.addr ap fp)

/-- The open calls. The first frame belongs to function `own` and starts at `bottom`. -/
inductive Frames (c : Cert) (ws : List Int) (base own bottom : Nat) (mem : Memory) (K : Settled) : Nat → Nat → Prop where
  /-- The frame of the caller of the program. -/
  | first : K (bottom - 1) = some .halt → K (bottom - 2) = some .frame → Frames c ws base own bottom mem K own bottom
  /-- A call from the node `n`. -/
  | call {n : Node} {i : Instruction} {ap fp : Nat} : c.calls ws n i = true → n.env.wf = true → n.at_ + 2 ≤ ws.length → 3 ≤ fp →
      Kept base mem K n.env ap fp → (K ap = some .frame ∧ mem ap = some (Felt.ofNat' fp)) →
      (K (ap + 1) = some .code ∧ mem (ap + 1) = some (Felt.ofNat' (base + n.at_ + 2))) →
      Frames c ws base own bottom mem K n.owner fp → Frames c ws base own bottom mem K n.callee (ap + 2)

section

variable {c : Cert} {ws : List Int} {base halt first last top own bottom : Nat} {mem : Memory} {K K' : Settled} {e : Env}
  {ap fp : Nat} {i : Instruction}

theorem Kept.grow (k : Kept base mem K e ap fp) (g : Grows ap K K') : Kept base mem K' e ap fp := by
  refine ⟨k.le, k.dist, fun x hx low => ?_⟩
  obtain ⟨lt, h⟩ := k.cell x hx low
  refine ⟨lt, ?_⟩
  obtain ⟨q, f⟩ := x
  cases f with
  | held k' v => exact Fact.holds_grows g h
  | free => exact ⟨h.1, (g.2 _ (by have := h.1; simp only at lt this ⊢; omega)).trans h.2⟩

theorem Frames.grow {w : Nat} (f : Frames c ws base own bottom mem K w fp) (g : Grows fp K K') :
    Frames c ws base own bottom mem K' w fp := by
  induction f with
  | first a b => exact .first (g.1 _ _ a) (g.1 _ _ b)
  | call calls wf lt low kept s1 s2 _ ih =>
    exact .call calls wf lt low (kept.grow (g.mono (by omega))) ⟨g.1 _ _ s1.1, s1.2⟩ ⟨g.1 _ _ s2.1, s2.2⟩
      (ih (g.mono (by have := kept.le; omega)))

theorem Facts.kept (F : Facts base mem K e ap fp) : Kept base mem K e ap fp := by
  refine ⟨F.le, F.dist, fun x hx low => ⟨?_, F.cell x hx⟩⟩
  obtain ⟨q, f⟩ := x
  cases q with
  | ap y =>
    simp only [Env.from, Env.pos, decide_eq_false_iff_not] at low
    simp only [Key.addr]; omega
  | fp y =>
    cases d : e.dist with
    | none => exact F.below d _ _ hx
    | some n =>
      have := F.dist n d
      simp [Env.from, Env.pos, d] at low
      simp only [Key.addr]; omega

/-! ## Going to a node -/

theorem node_parts {n : Node} (h : c.node ws n = true) : ∃ i, instrAt ws n.at_ = some i ∧ n.env.wf = true ∧ i.dedicated = true ∧
    i.opcodeExtension = .stone ∧ n.at_ + i.size ≤ ws.length ∧ match i.opcode with
      | .call => c.calls ws n i = true
      | .ret => c.returns n = true
      | .nop => ∃ up, c.apMove ws n.at_ i = some up ∧ c.jumps ws n i up = true
      | .assertEq => fails ws n.at_ i = true ∨ ∃ up e a, c.apMove ws n.at_ i = some up ∧ c.after ws n.at_ n.env i = some e ∧
          c.goes n.owner ⟨up, false⟩ e (·.at_ == n.at_ + i.size) a = true := by
  unfold Cert.node at h
  split at h
  · cases h
  rename_i i at1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨wf, shape⟩, stone⟩, size⟩, h⟩ := h
  refine ⟨i, at1, wf, shape, stone, size, ?_⟩
  cases op : i.opcode <;> simp only [op] at h ⊢
  · split at h
    · exact ⟨_, ‹_›, h⟩
    · cases h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact .inl h
    · split at h
      · exact .inr ⟨_, _, _, ‹_›, ‹_›, h⟩
      · cases h
  · exact h
  · exact h

/-- Every node of the certificate passes. -/
def Checked (c : Cert) (ws : List Int) : Prop := ∀ (j : Nat) n, c.nodes[j]? = some n → c.node ws n = true

/-- What holds at a node that control has reached. -/
structure Here (c : Cert) (ws : List Int) (base own bottom : Nat) (mem : Memory) (K : Settled) (n : Node) (s : Registers) : Prop where
  /-- The node is in the certificate. -/
  listed : ∃ j : Nat, c.nodes[j]? = some n
  /-- Control is there. -/
  pc : s.pc = base + n.at_
  /-- Its facts. -/
  facts : Facts base mem K n.env s.ap s.fp
  /-- The open calls. -/
  frames : Frames c ws base own bottom mem K n.owner s.fp
  /-- Both saved words have an address above 0. -/
  three : 3 ≤ s.fp

theorem goes_sound (W : World c ws base halt first last mem) (ok : Checked c ws) (t0 : first ≤ top) (wf : e.wf = true)
    (F : Facts base mem K e ap fp) (G : Good base halt c.low top mem K) (three : 3 ≤ fp) {s : Shift} {owner next : Nat}
    {to : Node → Bool} {t : Registers} (h : c.goes owner s e to next = true) (up : t.ap = ap + s.up)
    (frame : t.fp = if s.fresh then t.ap else fp) (pc : ∀ n : Node, to n = true → n.at_ ≤ ws.length → t.pc = base + n.at_)
    (given : ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first)
    (fr : ∀ K', Grows t.fp K K' → Frames c ws base own bottom mem K' owner t.fp) : ∃ n K', Grows t.fp K K' ∧
      Good base halt c.low top mem K' ∧ n.at_ < ws.length ∧ Here c ws base own bottom mem K' n t := by
  simp only [Cert.goes, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨n, listed, ⟨rfl, there⟩, arrive⟩ := h
  obtain ⟨i, at1, -⟩ := node_parts (ok _ _ listed)
  obtain ⟨lt, -⟩ := instr_lt at1
  have pc := pc n there (by omega)
  have given : Given c mem n.at_ t.ap t.fp top := fun q hq x hx => by have := given _ pc q hq x hx; omega
  obtain ⟨K', grow, F', G'⟩ := arrive_sound W.total three up frame given wf F G rfl arrive
  exact ⟨n, K', grow, G', lt, ⟨_, listed⟩, pc, F', fr _ grow, by have := F.le; split at frame <;> omega⟩

/-! ## The next state -/

/-- **What one step gives.** The typed machine accepts it in every later typed memory, and control is at a node again
or back at the caller of the program. -/
def Next (c : Cert) (ws : List Int) (base halt last top own bottom : Nat) (mem : Memory) (K : Settled) (s : State) (t : Registers) : Prop :=
  ∃ K1 t', Later K K1 ∧ Good base halt c.low (top + c.step) mem K1 ∧ t.ap ≤ top + c.step ∧
    (∀ K', Later K1 K' → Good base halt c.low last mem K' → Typed (· == .stone) (store base halt c K' mem) s t' ∧
      (home (store base halt c K' mem) s = true ∨ t'.pc = ⟨3, 0⟩)) ∧
    ((∃ n, n.at_ < ws.length ∧ Here c ws base own bottom mem K1 n t ∧ t' = named n.at_ t.ap t.fp) ∨
      (t.pc = halt ∧ 1 ≤ t.ap ∧ 1 ≤ t.fp ∧ t' = ⟨⟨3, 0⟩, t.ap - 1, t.fp - 1⟩))

theorem wide_named (W : World c ws base halt first last mem) {o : Nat} (lt : o < ws.length) (le : fp ≤ ap) (ap63 : ap ≤ last) :
    Wide (named o ap fp) := by
  have := W.code; have := W.le; have := W.last63
  simp only [Wide, named, Pointer.Small]
  omega

/-- A step to another node of the same function. -/
theorem stay (W : World c ws base halt first last mem) (ok : Checked c ws) (t0 : first ≤ top) (t1 : top + c.step ≤ last)
    {K0 : Settled} {o w up next : Nat} (grow : Grows fp K K0) (wf : e.wf = true) (F : Facts base mem K0 e ap fp)
    (G : Good base halt c.low (top + c.step) mem K0) (three : 3 ≤ fp) (fr : Frames c ws base own bottom mem K w fp) (apt : ap ≤ top)
    (small : up ≤ c.step) {to : Node → Bool} {t : Registers} (h : c.goes w ⟨up, false⟩ e to next = true)
    (hap : t.ap = ap + up) (hfp : t.fp = fp) (pc : ∀ n : Node, to n = true → n.at_ ≤ ws.length → t.pc = base + n.at_)
    (given : ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first)
    (typed : ∀ K' t', Later K0 K' → Good base halt c.low last mem K' → t'.pc.segment = 0 → t'.fp = fp - 1 → Wide t' →
      Typed (· == .stone) (store base halt c K' mem) (named o ap fp) t' ∧ home (store base halt c K' mem) (named o ap fp) = true) :
    Next c ws base halt last top own bottom mem K (named o ap fp) t := by
  obtain ⟨n, K1, grow1, G1, lt, here⟩ := goes_sound (own := own) (bottom := bottom) W ok (by omega) wf F G three h hap
    (by simpa using hfp) pc given (fun K' g => hfp ▸ (fr.grow grow).grow (hfp ▸ g))
  refine ⟨K1, named n.at_ t.ap t.fp, fun a k x => grow1.1 _ _ (grow.1 _ _ x), G1, by omega, fun K' later G' => ?_,
    .inl ⟨n, lt, here, rfl⟩⟩
  have := typed K' (named n.at_ t.ap t.fp) (fun a k x => later _ _ (grow1.1 _ _ x)) G' rfl (by rw [hfp]; rfl)
    (wide_named W lt here.facts.le (by omega))
  exact ⟨this.1, .inl this.2⟩

theorem apMove_sound (W : World c ws base halt first last mem) (t1 : top + c.step ≤ last) (apt : ap ≤ top)
    (stone : i.opcodeExtension = .stone) (res : i.apUpdate = .add → i.res = .op1) (one : i.op1Addr = .imm → i.off2.val = 1)
    {o up : Nat} {t : Registers} {x : Casm.Operands} {dA aA bA : Nat} (O : Opened mem i ⟨base + o, ap, fp⟩ t x dA aA bA)
    (h : c.apMove ws o i = some up) (step2 : 2 ≤ c.step) : t.ap = ap + up ∧ up ≤ c.step := by
  have ap' := O.ap
  have := W.last63
  have p := PRIME_eq
  unfold Cert.apMove at h
  unfold nextAp at ap'
  split at h <;> rename_i k <;> simp only [k] at ap'
  · cases h; exact ⟨(Option.some.inj ap').symm, Nat.zero_le _⟩
  · cases h; exact ⟨(Option.some.inj ap').symm, by omega⟩
  · cases h
  · split at h
    case isFalse => cases h
    rename_i src
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    case isFalse => cases h
    cases h
    have val := imm_value W src (one src) O.reads hw
    have r : x.res = some x.op1 := by rw [O.res, stone]; simp only [vmRes, res k, computeRes]
    rw [r, val] at ap'
    simp only [Option.some.injEq] at ap'
    rw [Nat.mod_eq_of_lt (by omega)] at ap'
    exact ⟨ap'.symm, by assumption⟩

/-! ## Jumps -/

theorem nop_step (W : World c ws base halt first last mem) (ok : Checked c ws) (t0 : first ≤ top) (t1 : top + c.step ≤ last)
    (step2 : 2 ≤ c.step) {n : Node} {t : Registers} (G : Good base halt c.low top mem K)
    (here : Here c ws base own bottom mem K n ⟨base + n.at_, ap, fp⟩) (apt : ap ≤ top)
    (st : Casm.Step mem ⟨base + n.at_, ap, fp⟩ t) (given : ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first)
    (at1 : instrAt ws n.at_ = some i) (wf : n.env.wf = true) (shape : i.dedicated = true) (stone : i.opcodeExtension = .stone)
    (size : n.at_ + i.size ≤ ws.length) (op : i.opcode = .nop) {up : Nat} (move : c.apMove ws n.at_ i = some up)
    (h : c.jumps ws n i up = true) : Next c ws base halt last top own bottom mem K (named n.at_ ap fp) t := by
  obtain ⟨x, dA, aA, bA, O⟩ := opened W at1 st
  have F : Facts base mem K n.env ap fp := here.facts
  have three : 3 ≤ fp := here.three
  have c0 := W.code; have c1 := W.last63
  have p := PRIME_eq
  have sh := shape
  simp only [Instruction.dedicated, stone, op, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at sh
  have one : i.op1Addr = .imm → i.off2.val = 1 := fun h => sh.1.resolve_left (fun no => no h)
  have sh := sh.2
  have res : i.apUpdate = .add → i.res = .op1 := by
    intro h
    cases k : i.pcUpdate <;> simp [k, h] at sh <;> exact sh.1.1.1
  obtain ⟨hap, small⟩ := apMove_sound W t1 apt stone res one O move step2
  have hfp : t.fp = fp := by have := O.fp; simp only [nextFp, op] at this; exact this.symm
  have hpc := O.pc
  -- The typed step, from the third operand and both other addresses.
  have typed : ∀ K0 : Settled, i.pcUpdate ≠ .jump → 1 ≤ dA → 1 ≤ aA → (∀ K', Later K0 K' → Good base halt c.low last mem K' → ∃ p b,
      (named n.at_ ap fp).source (stackCell base halt K' aA x.op0) i.op1Addr = some p ∧
      (store base halt c K' mem).at p i.off2.val = some b ∧ b.kind = none) →
      ∀ K' t', Later K0 K' → Good base halt c.low last mem K' → t'.pc.segment = 0 → t'.fp = fp - 1 → Wide t' →
      Typed (· == .stone) (store base halt c K' mem) (named n.at_ ap fp) t' ∧ home (store base halt c K' mem) (named n.at_ ap fp) = true := by
    intro K0 jump d1 a1 cells K' t' later G' seg hfp' wide
    obtain ⟨p, b, h1, h2, h3⟩ := cells K' later G'
    exact ⟨typed_build W at1 shape stone three F.le (by omega) O d1 a1 h1 h2 (plain_clauses stone op shape jump h3 seg hfp' wide),
      home_plain W at1 (by rw [op]; nofun)⟩
  have imm : ∀ K0 : Settled, i.op1Addr = .imm → ∀ K', Later K0 K' → Good base halt c.low last mem K' → ∃ p b,
      (named n.at_ ap fp).source (stackCell base halt K' aA x.op0) i.op1Addr = some p ∧
      (store base halt c K' mem).at p i.off2.val = some b ∧ b.kind = none := by
    intro K0 src K' _ _
    have := imm_cell (K := K') (ap := ap) (fp := fp) W src (one src) (o := n.at_) (by simp only [Instruction.size, src, ite_true] at size; omega)
      (stackCell base halt K' aA x.op0)
    exact ⟨_, _, this.1, this.2, rfl⟩
  have jumpTo : ∀ m : Node, (ws[n.at_ + 1]?.any fun w => target n.at_ w m.at_) = true → i.op1Addr = .imm → m.at_ ≤ ws.length →
      (base + n.at_ + x.op1.val) % PRIME = base + m.at_ := by
    intro m h src le
    obtain ⟨w, hw, h⟩ := (Option.any_eq_true _ _).mp h
    rw [imm_value W src (one src) O.reads hw]
    exact target_eq W h le
  have refl : Later K K := fun _ _ h => h
  unfold Cert.jumps at h
  split at h
  · -- `ap +=`.
    have pc : i.pcUpdate = .regular := by assumption
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [pc, Bool.and_eq_true, beq_iff_eq] at sh
    obtain ⟨⟨⟨⟨-, -⟩, ig1⟩, ig2⟩, -⟩ := sh
    refine stay (up := up) W ok t0 t1 (.refl _ _) wf F (G.mono (by omega)) three here.frames apt small h.2 hap hfp ?_ given
      (typed K (by rw [pc]; nofun) (ignored_pos three ig1.1 ig1.2 O.atD) (ignored_pos three ig2.1 ig2.2 O.reads.at0) (imm K h.1))
    intro m hm _
    simp only [nextPc, pc, Instruction.size, h.1, ite_true, Option.some.injEq] at hpc
    have := beq_iff_eq.mp hm
    omega
  · -- A jump.
    have pc : i.pcUpdate = .jumpRel := by assumption
    simp only [pc, Bool.and_eq_true, beq_iff_eq] at sh
    obtain ⟨⟨⟨⟨r1, -⟩, ig1⟩, ig2⟩, -⟩ := sh
    have r : x.res = some x.op1 := by rw [O.res, stone]; simp only [vmRes, r1, computeRes]
    simp only [nextPc, pc, r, Option.some.injEq] at hpc
    have go := fun cells => typed K (by rw [pc]; nofun) (ignored_pos three ig1.1 ig1.2 O.atD) (ignored_pos three ig2.1 ig2.2 O.reads.at0) cells
    split at h
    · rename_i src
      refine stay (up := up) W ok t0 t1 (.refl _ _) wf F (G.mono (by omega)) three here.frames apt small h hap hfp ?_ given
        (go (imm K src))
      intro m hm le
      rw [← hpc]
      exact jumpTo m hm src le
    case h_4 => cases h
    all_goals
      rename_i src
      split at h
      case h_2 => cases h
      rename_i v held
      have found : c.source ws n.at_ n.env i = some ⟨.number, some (.word v), true⟩ := by
        simp only [src, reduceCtorEq, ite_true, ite_false, key] at held
        simp only [Cert.source, src, held, Option.map_some]
      have S := source_sound W wf F G t0 (by omega) three (by omega) one O.reads found
      refine stay (up := up) W ok t0 t1 (.refl _ _) wf F (G.mono (by omega)) three here.frames apt small h hap hfp ?_ given
        (go fun K' later G' => S.cell K' later G' trivial)
      intro m hm le
      have val : x.op1.val = v := S.val _ rfl
      have := beq_iff_eq.mp hm
      rw [← hpc, val, Nat.mod_eq_of_lt (by omega)]
      omega
  · -- A branch.
    have pc : i.pcUpdate = .jnz := by assumption
    simp only [pc, Bool.and_eq_true, beq_iff_eq] at sh h
    obtain ⟨⟨⟨-, -⟩, -⟩, ig⟩ := sh
    obtain ⟨src, h⟩ := h
    split at h
    · cases h
    rename_i k v held
    rw [Bool.and_eq_true] at h
    have d1 := held_pos wf F G O.atD held
    obtain ⟨kind, val⟩ := held_cell wf F rfl rfl O.atD held
    have go := fun K0 => typed K0 (by rw [pc]; nofun) d1 (ignored_pos three ig.1 ig.2 O.reads.at0) (imm K0 src)
    simp only [nextPc, pc, Option.some.injEq] at hpc
    split at hpc
    · -- Zero.
      rename_i zero
      have h := h.1
      split at h
      · have dAt := key_addr (s := ⟨base + n.at_, ap, fp⟩) O.atD
        simp only at dAt
        obtain ⟨pos, y, hy, fits⟩ := G _ _ kind
        have F' := put_sound wf F (held_look held) (k := k) (v := some (.word 0)) (.inr (by simp only [dAt]; exact kind)) (by
          simp only [dAt]
          intro v' eq
          cases eq
          exact ⟨_, O.valD, by rw [zero]; rfl⟩)
        simp only [dAt, Int.toNat_natCast] at F'
        refine stay (up := up) W ok t0 t1 (Settled.set_grows (.inr kind) (fun no => nomatch no.symm.trans kind)) (put_wf wf _ _ _) F'
          ((G.set pos hy fits).mono (by omega)) three here.frames apt small h hap hfp ?_ given (go _)
        intro m hm _
        simp only [Instruction.size, src, ite_true] at hpc
        have := beq_iff_eq.mp hm
        omega
      · split at h
        · obtain ⟨y, hy, is⟩ := val _ rfl
          cases hy.symm.trans O.valD
          rw [zero] at is
          exact (bne_iff_ne.mp h is.symm).elim
        · cases h
    · -- Not zero.
      rename_i more
      have h := h.2
      split at h
      · refine stay (up := up) W ok t0 t1 (.refl _ _) wf F (G.mono (by omega)) three here.frames apt small h hap hfp ?_ given (go _)
        intro m hm le
        rw [← hpc]
        exact jumpTo m hm src le
      · obtain ⟨y, hy, is⟩ := val _ (beq_iff_eq.mp h)
        cases hy.symm.trans O.valD
        exact (more (Fin.ext is)).elim
  · cases h

theorem assert_step (W : World c ws base halt first last mem) (ok : Checked c ws) (t0 : first ≤ top) (t1 : top + c.step ≤ last)
    (step2 : 2 ≤ c.step) {n : Node} {t : Registers} (G : Good base halt c.low top mem K)
    (here : Here c ws base own bottom mem K n ⟨base + n.at_, ap, fp⟩) (apt : ap ≤ top)
    (st : Casm.Step mem ⟨base + n.at_, ap, fp⟩ t) (given : ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first)
    (at1 : instrAt ws n.at_ = some i) (wf : n.env.wf = true) (shape : i.dedicated = true) (stone : i.opcodeExtension = .stone)
    (op : i.opcode = .assertEq) {up a : Nat} {e : Env} (move : c.apMove ws n.at_ i = some up)
    (after : c.after ws n.at_ n.env i = some e) (h : c.goes n.owner ⟨up, false⟩ e (·.at_ == n.at_ + i.size) a = true) :
    Next c ws base halt last top own bottom mem K (named n.at_ ap fp) t := by
  obtain ⟨x, dA, aA, bA, O⟩ := opened W at1 st
  have F : Facts base mem K n.env ap fp := here.facts
  have three : 3 ≤ fp := here.three
  have sh := shape
  simp only [Instruction.dedicated, stone, op, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at sh
  have one : i.op1Addr = .imm → i.off2.val = 1 := fun h => sh.1.resolve_left (fun no => no h)
  obtain ⟨hap, small⟩ := apMove_sound W t1 apt stone (fun no => by rcases sh.2.1.2 with h | h <;> rw [h] at no <;> cases no) one O move step2
  have hfp : t.fp = fp := by have := O.fp; simp only [nextFp, op] at this; exact this.symm
  obtain ⟨d1, a1, K1, grow, wf', F', G', cells⟩ := after_sound W wf F G t0 t1 three (by omega) stone shape op O after
  refine stay (up := up) W ok t0 t1 grow wf' F' G' three here.frames apt small h hap hfp ?_ given fun K' t' later G2 seg hfp' wide => ?_
  · intro m hm _
    have hpc := O.pc
    simp only [nextPc, sh.2.1.1, Option.some.injEq] at hpc
    have := beq_iff_eq.mp hm
    omega
  · obtain ⟨p, b, h1, h2, h3⟩ := cells K' later G2
    exact ⟨typed_build W at1 shape stone three F.le (by omega) O d1 a1 h1 h2 (assert_clauses stone op shape h3 seg hfp' wide),
      home_plain W at1 (by rw [op]; nofun)⟩

/-! ## Calls -/

theorem pos_ap (y : Int) : e.pos (e.canon (.ap y)) = some y := by
  cases d : e.dist with
  | none => simp [Env.canon, Env.pos, d]
  | some n => simp only [Env.canon, Env.pos, d, Option.map_some, Option.some.injEq]; omega

theorem from_ap {k : Nat} (y : Int) : e.from k (e.canon (.ap y)) = decide ((k : Int) ≤ y) := by
  simp only [Env.from, pos_ap]

/-- Nothing has used a cell from `ap` on. -/
theorem low_free (low : e.low = true) {y : Int} (h : 0 ≤ y) : e.look (.ap y) = some .free := by
  have front : e.from 0 (e.canon (.ap y)) = true := by rw [from_ap]; exact decide_eq_true h
  unfold Env.look
  split
  · rename_i f hf
    cases f with
    | free => rfl
    | held k v =>
      have := List.all_eq_true.mp low _ (lookup_mem hf)
      simp [front] at this
  · rw [ite_eq_left front]

theorem low_unused (low : e.low = true) (F : Facts base mem K e ap fp) {a : Nat} (le : ap ≤ a) : K a = none := by
  apply Classical.byContradiction
  intro used
  obtain ⟨q, k, v, hx, eq⟩ := F.ahead a le used
  have := List.all_eq_true.mp low _ hx
  have := (F.kept.cell _ hx (by simpa using this)).1
  simp only at this
  omega

theorem lookup_filter {cells : List (Key × Fact)} {q r : Key} (ne : r ≠ q) :
    (cells.filter fun x => x.1 != q).lookup r = cells.lookup r := by
  induction cells with
  | nil => rfl
  | cons x cells ih =>
    obtain ⟨a, f⟩ := x
    rw [List.filter_cons]
    by_cases h : a = q
    · subst h
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ih, List.lookup_cons, beq_false_of_ne ne]
    · simp only [bne_iff_ne.mpr h, ite_true, List.lookup_cons, ih]

theorem look_put {q r : Key} {k : Kind} {v : Option Val} (ne : e.canon r ≠ e.canon q) : (e.put q k v).look r = e.look r := by
  have canon : ∀ r, (e.put q k v).canon r = e.canon r := fun r => rfl
  have front : ∀ n r, (e.put q k v).from n r = e.from n r := fun n r => rfl
  unfold Env.look
  rw [canon, front]
  simp only [Env.put, List.lookup_cons, beq_false_of_ne ne, lookup_filter ne]

theorem call_step (W : World c ws base halt first last mem) (ok : Checked c ws) (t0 : first ≤ top) (t1 : top + c.step ≤ last)
    (step2 : 2 ≤ c.step) {n : Node} {t : Registers} (G : Good base halt c.low top mem K)
    (here : Here c ws base own bottom mem K n ⟨base + n.at_, ap, fp⟩) (apt : ap ≤ top)
    (st : Casm.Step mem ⟨base + n.at_, ap, fp⟩ t) (given : ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first)
    (at1 : instrAt ws n.at_ = some i) (wf : n.env.wf = true) (shape : i.dedicated = true) (stone : i.opcodeExtension = .stone)
    (size : n.at_ + i.size ≤ ws.length) (op : i.opcode = .call) (h : c.calls ws n i = true) :
    Next c ws base halt last top own bottom mem K (named n.at_ ap fp) t := by
  obtain ⟨x, dA, aA, bA, O⟩ := opened W at1 st
  have F : Facts base mem K n.env ap fp := here.facts
  have three : 3 ≤ fp := here.three
  have c0 := W.code; have c1 := W.last63; have c2 := W.base0
  have le := F.le
  have p := PRIME_eq
  have calls := h
  simp only [Cert.calls, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
  obtain ⟨⟨src, low⟩, f, -, ⟨go, -⟩, -⟩ := h
  have sh := shape
  simp only [Instruction.dedicated, stone, op, src, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    not_true_eq_false, false_or, reduceCtorEq, and_false, or_false, and_true] at sh
  obtain ⟨one, ⟨⟨⟨⟨⟨r1, a2⟩, dr⟩, d0⟩, ar⟩, a0⟩, pcu⟩ := sh
  have size2 : i.size = 2 := by simp [Instruction.size, src]
  have hd : dA = ap := by
    have := O.atD
    rw [dr, d0] at this
    simp only [Registers.base] at this
    rw [addr_eq (by omega)] at this
    cases this; omega
  have ha : aA = ap + 1 := by
    have := O.reads.at0
    rw [ar, a0] at this
    simp only [Registers.base] at this
    rw [addr_eq (by omega)] at this
    cases this; omega
  subst hd ha
  have saved := O.asserts
  simp only [opcodeHolds, op, size2] at saved
  have hap : t.ap = dA + 2 := by have := O.ap; simp only [nextAp, a2, Option.some.injEq] at this; exact this.symm
  have hfp : t.fp = dA + 2 := by have := O.fp; simp only [nextFp, op] at this; exact this.symm
  have r : x.res = some x.op1 := by rw [O.res, stone]; simp only [vmRes, r1, computeRes]
  have hpc := O.pc
  simp only [nextPc, pcu, r, Option.some.injEq] at hpc
  -- Both saved words.
  have look0 := low_free low (y := 0) (by omega)
  have look1 := low_free low (y := 1) (by omega)
  have v0 : (Felt.ofNat' fp).val = fp := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have v1 : (Felt.ofNat' (base + n.at_ + 2)).val = base + n.at_ + 2 := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have F1 := put_sound wf F look0 (k := .frame) (v := none) (.inl rfl) nofun
  have wf1 := put_wf wf (.ap 0) .frame none
  have look1' : (n.env.put (.ap 0) .frame none).look (.ap 1) = some .free := by
    rw [look_put, look1]
    intro same
    have := congrArg n.env.pos same
    rw [pos_ap, pos_ap] at this
    cases this
  have e1 : ((Key.ap 1).addr dA fp).toNat = dA + 1 := by simp only [Key.addr]; omega
  have F2 := put_sound wf1 F1 look1' (k := .code) (v := some (.code (n.at_ + 2))) (.inl rfl) (by
    intro v' eq
    cases eq
    refine ⟨x.op0, by rw [e1]; exact O.reads.val0, ?_⟩
    rw [saved.2]
    exact v1.trans (Nat.add_assoc ..))
  have wf2 := put_wf wf1 (.ap 1) .code (some (.code (n.at_ + 2)))
  have e0 : ((Key.ap 0).addr dA fp).toNat = dA := by simp only [Key.addr]; omega
  rw [e0] at F1 F2
  rw [e1] at F2
  have n0 : K dA = none := low_unused low F (Nat.le_refl _)
  have n1 : (K.set dA .frame) (dA + 1) = none := by
    simp only [Settled.set, show ¬ dA + 1 = dA by omega, ite_false]
    exact low_unused low F (by omega)
  have grow : Grows dA K ((K.set dA .frame).set (dA + 1) .code) :=
    (Settled.set_grows (.inl n0) fun _ => Nat.le_refl _).trans (Settled.set_grows (.inl n1) fun _ => by omega)
  have G2 : Good base halt c.low top mem ((K.set dA .frame).set (dA + 1) .code) := by
    refine (G.set (by omega) O.valD ?_).set (by omega) O.reads.val0 ?_
    · rw [saved.1]
      change 1 ≤ (Felt.ofNat' fp).val ∧ _
      rw [v0]; omega
    · rw [saved.2]
      change base ≤ (Felt.ofNat' (base + n.at_ + 2)).val ∧ _
      rw [v1]; omega
  have cells : (((K.set dA .frame).set (dA + 1) .code) dA = some .frame) ∧ ((K.set dA .frame).set (dA + 1) .code) (dA + 1) = some .code := by
    constructor
    · simp only [Settled.set, show ¬ dA = dA + 1 by omega, ite_true, ite_false]
    · simp only [Settled.set, ite_true]
  have frames : ∀ K', Grows t.fp ((K.set dA .frame).set (dA + 1) .code) K' → Frames c ws base own bottom mem K' n.callee t.fp := by
    intro K' g
    rw [hfp] at g ⊢
    refine Frames.grow (.call calls wf (by omega) three (F.kept.grow grow) ⟨cells.1, by rw [← saved.1]; exact O.valD⟩
      ⟨cells.2, by rw [← saved.2]; exact O.reads.val0⟩ (here.frames.grow (grow.mono le))) g
  obtain ⟨m, K1, grow1, G3, lt, there⟩ := goes_sound (own := own) (bottom := bottom) W ok t0 wf2 F2 G2 three go hap (by simp only [ite_true]; omega)
    (by
      intro m hm le
      obtain ⟨w, hw, hm⟩ := (Option.any_eq_true _ _).mp hm
      rw [← hpc, imm_value W src one O.reads hw]
      exact target_eq W hm le) given frames
  refine ⟨K1, named m.at_ t.ap t.fp, fun a k x => grow1.1 _ _ (grow.1 _ _ x), G3.mono (by omega), by omega, fun K' later G' => ?_,
    .inl ⟨m, lt, there, rfl⟩⟩
  have kd := kind_of W G' (later _ _ (grow1.1 _ _ cells.1)) O.valD
  have ka := kind_of W G' (later _ _ (grow1.1 _ _ cells.2)) O.reads.val0
  have ic := imm_cell (K := K') (ap := dA) (fp := fp) W src one (o := n.at_) (by omega) (stackCell base halt K' (dA + 1) x.op0)
  refine ⟨typed_build W at1 shape stone three F.le (by omega) O (by omega) (by omega) ic.1 ic.2
    (call_clauses stone op r1 pcu a2 ⟨kd, ka⟩ rfl rfl ?_ (wide_named W lt there.facts.le (by omega))), .inl (home_plain W at1 (by rw [op]; nofun))⟩
  simp only [named]
  omega

/-! ## Returns -/

theorem back_sound {g : Option Nat} {cells : List Cell} {e' : Env} {ap' : Nat} (wf : e.wf = true)
    (kept : Kept base mem K e ap fp) (le : ap + 2 ≤ ap')
    (growth : ∀ x, g = some x → ap' = ap + 2 + x) (unused : ∀ a, ap' ≤ a → K a = none)
    (result : ∀ x ∈ cells, 1 ≤ x.1 ∧ (Fact.held x.2.1 x.2.2).holds base mem K ((ap' : Int) - x.1)) (eq : e.back g cells = e') :
    Facts base mem K e' ap' fp := by
  have old : ∀ x ∈ e.cells.filter (fun x => !e.from 0 x.1), x.1.addr ap fp < ap ∧ x.2.holds base mem K (x.1.addr ap fp) := by
    intro x hx
    obtain ⟨hx, low⟩ := List.mem_filter.mp hx
    exact kept.cell x hx (by simpa using low)
  have part : ∀ g' : Option Nat, (∀ x, g' = some x → ap' = ap + 2 + x) → Facts base mem K
      ⟨none, ((e.cells.filter fun x => !e.from 0 x.1).filterMap fun x => match x.1, g' with
        | .fp _, _ => some x
        | .ap y, some g => some (.ap (y - 2 - g), x.2)
        | .ap _, none => none) ++ cells.map fun x => (.ap (-(x.1 : Int)), .held x.2.1 x.2.2)⟩ ap' fp := by
    intro g' growth
    refine ⟨by have := kept.le; omega, nofun, ?_, ?_, fun a le used => (used (unused a le)).elim⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨z, hz, eq⟩ := List.mem_filterMap.mp hy
        have h := (old z hz).2
        obtain ⟨q, f⟩ := z
        cases q with
        | fp w => cases eq; exact h
        | ap w =>
          cases g' with
          | none => cases eq
          | some x =>
            cases eq
            have := growth x rfl
            simp only [Key.addr] at h ⊢
            rwa [show (ap' : Int) + (w - 2 - (x : Int)) = (ap : Int) + w by omega]
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        have := (result z hz).2
        simp only [Key.addr]
        rwa [show (ap' : Int) + -(z.1 : Int) = (ap' : Int) - z.1 by omega]
    · intro _ z f hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp hy
        have h := (old y hy).1
        obtain ⟨q, f'⟩ := y
        cases q with
        | fp w => cases eq; simp only [Key.addr] at h; omega
        | ap w => cases g' <;> cases eq
      · obtain ⟨y, -, eq⟩ := List.mem_map.mp hy
        cases eq
  unfold Env.back at eq
  simp only at eq
  split at eq <;> subst eq
  · rename_i d x hd
    have dist := kept.dist d hd
    have grew := growth x rfl
    refine ⟨by omega, fun d' h => by simp only [Option.some.injEq] at h; omega, ?_, nofun, fun a le used => (used (unused a le)).elim⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · have h := (old y hy).2
      obtain ⟨q, f⟩ := y
      cases q with
      | fp z => exact h
      | ap z =>
        have := (wf_ap wf (List.mem_filter.mp hy).1).1
        rw [hd] at this; cases this
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have := (result z hz).2
      simp only [Key.addr]
      rwa [show (fp : Int) + (((d + 2 + x : Nat) : Int) - (z.1 : Int)) = (ap' : Int) - z.1 by omega]
  · exact part _ growth

theorem ret_step (W : World c ws base halt first last mem) (ok : Checked c ws) (t0 : first ≤ top) (t1 : top + c.step ≤ last)
    {n : Node} {t : Registers} (G : Good base halt c.low top mem K)
    (here : Here c ws base own bottom mem K n ⟨base + n.at_, ap, fp⟩) (apt : ap ≤ top)
    (st : Casm.Step mem ⟨base + n.at_, ap, fp⟩ t) (given : ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first)
    (at1 : instrAt ws n.at_ = some i) (wf : n.env.wf = true) (shape : i.dedicated = true) (stone : i.opcodeExtension = .stone)
    (op : i.opcode = .ret) (h : c.returns n = true) :
    Next c ws base halt last top own bottom mem K (named n.at_ ap fp) t := by
  obtain ⟨x, dA, aA, bA, O⟩ := opened W at1 st
  have F : Facts base mem K n.env ap fp := here.facts
  have three : 3 ≤ fp := here.three
  have c0 := W.code; have c1 := W.last63; have c2 := W.base0; have c3 := W.halt0
  have le := F.le
  have p := PRIME_eq
  have frames : Frames c ws base own bottom mem K n.owner fp := here.frames
  simp only [Cert.returns, Bool.and_eq_true] at h
  obtain ⟨low, h⟩ := h
  have sh := shape
  simp only [Instruction.dedicated, stone, op, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at sh
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨r1, pcu⟩, apu⟩, dr⟩, d0⟩, ig⟩, src⟩, one⟩ := sh
  have hd : dA = fp - 2 := by
    have := O.atD
    rw [dr, d0] at this
    simp only [Registers.base] at this
    rw [addr_eq (by omega)] at this
    cases this; omega
  have hb : bA = fp - 1 := by
    have := O.reads.at1
    simp only [op1Address, op1AddressOf, src, one] at this
    rw [addr_eq (by omega)] at this
    cases this; omega
  subst hd hb
  have hap : t.ap = ap := by have := O.ap; simp only [nextAp, apu, Option.some.injEq] at this; exact this.symm
  have hfp : t.fp = x.dst.val := by have := O.fp; simp only [nextFp, op] at this; exact this.symm
  have r : x.res = some x.op1 := by rw [O.res, stone]; simp only [vmRes, r1, computeRes]
  have hpc : x.op1.val = t.pc := by have := O.pc; simpa only [nextPc, pcu, r, Option.some.injEq] using this
  have a1 := ignored_pos three ig.1 ig.2 O.reads.at0
  -- The typed step, from the kinds of both saved words.
  have typed : ∀ {K' : Settled} {t' : State}, Good base halt c.low last mem K' → K' (fp - 2) = some .frame →
      (stackCell base halt K' (fp - 1) x.op1).kind = some t'.pc.segment → t'.fp = t.fp - 1 → Wide t' →
      Typed (· == .stone) (store base halt c K' mem) (named n.at_ ap fp) t' ∧ home (store base halt c K' mem) (named n.at_ ap fp) = true := by
    intro K' t' G' kd kb ft wide
    obtain ⟨-, y, hy, fits⟩ := G' _ _ kd
    cases hy.symm.trans O.valD
    have cell : stackCell base halt K' (fp - 2) x.dst = .pointer ⟨1, x.dst.val - 1⟩ := by
      unfold stackCell
      rw [kd]
      exact (view_pointer W.last63 ⟨c2, by omega⟩ c3 fits (s := 1) rfl).1
    have at_ : addr ((⟨base + n.at_, ap, fp⟩ : Registers).base .fp) i.off2.val = some (fp - 1) := by
      have := O.reads.at1
      simp only [op1Address, op1AddressOf, src] at this
      exact this
    have b := stack_cell (c := c) (K := K') (base := base) (halt := halt) (by simp only [Registers.base]; omega) (by simp only [Registers.base]; omega) at_ O.reads.val1 (by omega)
    refine ⟨typed_build W at1 shape stone three F.le (by omega) O (by omega) a1 (p := ⟨1, fp - 1⟩) (by rw [src]; rfl) b
      (ret_clauses stone op r1 pcu apu kb (by rw [cell, ft, hfp]; rfl) wide), ?_⟩
    obtain ⟨lt, dec⟩ := instr_lt at1
    have d := stack_cell (c := c) (K := K') (base := base) (halt := halt) (R := fp) (A := fp - 2) (off := i.off0) (by omega) (by omega)
      (by have := O.atD; rw [dr] at this; exact this) O.valD (by omega)
    rw [d0] at d
    unfold home
    simp only [named, W.word lt, dec, d, cell]
    simp [Segmented.Cell.kind]
  generalize hw : n.owner = w at frames
  generalize hf : fp = f0 at frames
  cases frames with
  | first back caller =>
    subst hf
    obtain ⟨-, y, hy, fits⟩ := G _ _ back
    cases hy.symm.trans O.reads.val1
    obtain ⟨-, z, hz, fitz⟩ := G _ _ caller
    cases hz.symm.trans O.valD
    simp only [Kind.fits] at fits fitz
    refine ⟨K, ⟨⟨3, 0⟩, t.ap - 1, t.fp - 1⟩, fun _ _ h => h, G.mono (by omega), by omega, fun K' later G' => ?_,
      .inr ⟨by omega, by omega, by omega, rfl⟩⟩
    have kb := kind_of W G' (later _ _ back) O.reads.val1
    have := typed (t' := ⟨⟨3, 0⟩, t.ap - 1, t.fp - 1⟩) G' (later _ _ caller) kb rfl (by
      refine ⟨show (⟨3, 0⟩ : Pointer).Small by decide, ?_, ?_⟩ <;> simp only <;> omega)
    exact ⟨this.1, .inr rfl⟩
  | @call n0 i0 ap0 fp0 calls wf0 lt0 three0 kept s1 s2 rest =>
    subst hf
    have s2' : ap0 + 2 - 1 = ap0 + 1 := rfl
    simp only [Nat.add_sub_cancel, s2'] at O typed
    have w1 := Option.some.inj (s1.2.symm.trans O.valD)
    have w2 := Option.some.inj (s2.2.symm.trans O.reads.val1)
    have le0 := kept.le
    rw [← w1, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at hfp
    rw [← w2, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at hpc
    -- The case that this return belongs to.
    simp only [Cert.calls, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at calls
    obtain ⟨-, f, listed, ⟨-, len⟩, all⟩ := calls
    simp only [hw, listed, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨growth, -⟩, h⟩ := h
    simp only [List.any_eq_true, Option.any_eq_true] at h
    obtain ⟨_, -, j, -, case, found, h⟩ := h
    obtain ⟨jl, rfl⟩ := List.getElem?_eq_some_iff.mp found
    have pair : (f.cases[j], n0.next[j]'(len ▸ jl)) ∈ f.cases.zip n0.next := by
      rw [← List.getElem_zip (h := by simp [List.length_zip]; omega)]
      exact List.getElem_mem _
    have := List.all_eq_true.mp all _ pair
    obtain ⟨next, -, this⟩ := (Option.any_eq_true _ _).mp this
    rw [Bool.and_eq_true] at this
    obtain ⟨wfb, go⟩ := this
    -- What holds after the return.
    have back := back_sound (ap' := ap) (g := f.growth) (cells := f.cases[j]) wf0 kept le
      (fun d hd => by
        rcases growth with none | same
        · rw [hd] at none; cases none
        · exact F.dist d (by rw [← same]; exact hd))
      (fun a h => low_unused low F h)
      (fun y hy => by
        have := List.all_eq_true.mp h y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        obtain ⟨y1, this⟩ := this
        obtain ⟨⟨k, v⟩, held, kind, val⟩ := (Option.any_eq_true _ _).mp this |>.imp fun _ h => by
          simpa only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] using h
        have := held_sound wf F held
        simp only at kind
        subst kind
        refine ⟨y1, ?_⟩
        have at_ : (Key.ap (-(y.1 : Int))).addr ap (ap0 + 2) = (ap : Int) - y.1 := by simp only [Key.addr]; omega
        rw [at_] at this
        refine ⟨this.1, this.2.1, fun v' eq => ?_⟩
        rcases val with none | same
        · rw [eq] at none; cases none
        · exact this.2.2 v' (same.symm.trans eq)) rfl
    obtain ⟨m, K1, grow1, G1, lt, there⟩ := goes_sound (own := own) (bottom := bottom) (s := ⟨0, false⟩) W ok t0 wfb back G three0 go
      (by simp only [hap, Nat.add_zero]) (by simpa using hfp) (fun m hm _ => by
        have := beq_iff_eq.mp hm
        omega) given (fun K' g => hfp ▸ rest.grow (hfp ▸ g))
    refine ⟨K1, named m.at_ t.ap t.fp, grow1.1, G1.mono (by omega), by omega, fun K' later G' => ?_, .inl ⟨m, lt, there, rfl⟩⟩
    have kb := kind_of W G' (later _ _ (grow1.1 _ _ s2.1)) O.reads.val1
    have := typed G' (later _ _ (grow1.1 _ _ s1.1)) kb (t' := named m.at_ t.ap t.fp) rfl (wide_named W lt there.facts.le (by omega))
    exact ⟨this.1, .inl this.2⟩

end

end HairyCairoSpec.EndToEnd.Cells
