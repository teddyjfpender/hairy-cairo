import HairyCairoChecker.SierraCasm.OwnershipRun

/-! # Control flow: every live step is at a listed instruction start

`Own.verifyProgram` accepts a `[op0 + off2]` word when it is an immediate
slot, because a small immediate decodes as such an instruction. Whether a
run can jump into an immediate slot is a control-flow question that
`Own.program_sound` leaves open. This file closes it with a decidable
control-flow check and an invariant over the backend's live run.

* `Table`: for each word offset of the image, the instruction that starts
  there, if any, with the footprint of the statement it belongs to. `table`
  builds it from the checked program: the registry's code of each statement,
  the `ret` of each return statement, and the `call` of each function call.
  How it is built does not matter for soundness: `flowOk` validates every
  entry.
* `flowOk`: every entry's words are the image's words at its offset and
  its instruction is valid; every successor of an entry is an entry (the
  next instruction, the immediate target of a relative jump, `jnz` or
  `call`, and the return site of a `call`); a `call` may also target the
  runtime code after the image; a `ret` is only at a return statement or in inner code; and
  every certified function entry is an entry. Jumps through registers or to
  absolute addresses are refused.
* `FrameOk` is the frame-chain invariant: the frame pointer is the entry
  frame, or the cell below it holds a return address at an entry and the
  cell below that holds a frame pointer that is again `FrameOk`.
* `innerOk` is a second decidable check, for code that only a `call` inside a
  statement reaches (`felt252_dict_squash`). `Depth` proves that such code
  never runs in the entry frame, so its `ret` returns to its `call`.
* `Inv`: a state is at an entry (or at the runtime code after a `call`), and
  its frame pointer is `FrameOk`. `inv_step` proves that a live step keeps
  it, and `flow_trace` that every state of the live run satisfies it.
* `flow_claim`: in every run of a program that passes `flowOk` and fits,
  every first heap access is the `[[c] + k]` operand of the entry at the
  step's `pc`. No claim is at an immediate slot or in the middle of an
  instruction. `program_flow_sound` restates `Own.program_sound` this way,
  and, with `modeledOk`, puts every claim at an entry of a modeled
  statement.

The runtime code after the image is only ever a `ret` in a live state
(`programPc`), and is entered only by a `call` from an entry, so it returns
to that call's return site.
-/

namespace HairyCairoChecker.V1.Flow

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoChecker.V1.Own

/-! ## The instruction table -/

/-- Offset ↦ the instruction starting there and the footprint of its statement. -/
abbrev Table := Array (Option (Instr × Option Footprint))

/-- The entry at offset `o`. -/
def Table.at (t : Table) (o : Nat) : Option (Instr × Option Footprint) := (t[o]?).join

/-- Offset `o` is an instruction start. -/
def Table.start (t : Table) (o : Nat) : Bool := (t.at o).isSome

/-- The words `L` appear in `ws` from offset `o`. -/
def slice (ws : List Int) (o : Nat) (L : List Int) : Bool := (ws.drop o).take L.length == L

theorem loaded_slice {m : Memory} {base : Nat} {ws : List Int} (hl : Loaded m base ws) {o : Nat}
    {L : List Int} (h : slice ws o L = true) : Loaded m (base + o) L := by
  simp only [slice, beq_iff_eq] at h
  intro k hk
  have hk' : k < ((ws.drop o).take L.length).length := by rw [h]; exact hk
  have idx : o + k < ws.length := by simp at hk'; omega
  have e : L[k] = ws[o + k] := by
    have := List.getElem_take (xs := ws.drop o) (j := L.length) (i := k) (h := hk')
    simp only [h] at this
    rw [this, List.getElem_drop]
  rw [e, Nat.add_assoc]
  exact hl (o + k) idx

theorem slice_lt {ws : List Int} {o : Nat} {L : List Int} (h : slice ws o L = true) (ne : L ≠ []) :
    o < ws.length := by
  simp only [slice, beq_iff_eq] at h
  have : 0 < ((ws.drop o).take L.length).length := by rw [h]; exact List.length_pos_iff.mpr ne
  simp at this; omega

/-- A relative target `o + v`, when it is not negative. -/
def target (o : Nat) (v : Int) : Option Nat := if 0 ≤ (o : Int) + v then some ((o : Int) + v).toNat else none

/-- The successors of the entry at `o` are entries. A `call` may also target
the runtime code after the image, within `2^32` words. A `ret` must be at a
return statement. Any other control transfer is refused. -/
def succOk (ws : List Int) (t : Table) (rets : Nat → Bool) (o : Nat) (ins : Instr) : Bool :=
  match ins.body with
  | .assertEq .. | .qm31 .. | .blake .. | .addAp _ => t.start (o + ins.size)
  | .jump (.imm v) true => (target o v).any t.start
  | .jnz (.imm v) _ => t.start (o + ins.size) && (target o v).any t.start
  | .call (.imm v) true =>
    t.start (o + ins.size) &&
      (target o v).any fun x => t.start x || (decide (ws.length ≤ x) && decide (x ≤ ws.length + 2^32))
  | .ret => rets o
  | _ => false

/-- One entry is valid: loaded at its offset, valid, and closed under successors. -/
def entryOk (ws : List Int) (t : Table) (rets : Nat → Bool) (o : Nat) : Bool :=
  match t.at o with
  | none => true
  | some (ins, _) => slice ws o ins.words && ins.valid && succOk ws t rets o ins

/-- **The control-flow check.** Every entry is valid and every function entry is an entry. -/
def flowOk (ws : List Int) (t : Table) (rets : Nat → Bool) (entries : List Nat) : Bool :=
  (List.range t.size).all (entryOk ws t rets) && entries.all t.start

theorem Table.at_lt {t : Table} {o : Nat} {e : Instr × Option Footprint} (h : t.at o = some e) :
    o < t.size := by
  unfold Table.at at h
  cases h' : t[o]? with
  | none => rw [h'] at h; contradiction
  | some _ => exact (Array.getElem?_eq_some_iff.mp h').1

theorem Table.start_iff {t : Table} {o : Nat} : t.start o = true ↔ ∃ e, t.at o = some e := by
  simp [Table.start, Option.isSome_iff_exists]

theorem flowOk_entry {ws : List Int} {t : Table} {rets : Nat → Bool} {entries : List Nat}
    (ok : flowOk ws t rets entries = true) {o : Nat} {ins : Instr} {f : Option Footprint}
    (h : t.at o = some (ins, f)) :
    slice ws o ins.words = true ∧ ins.valid = true ∧ succOk ws t rets o ins = true := by
  simp only [flowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  have := ok.1 o (Table.at_lt h)
  simp only [entryOk, h, Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem flowOk_lt {ws : List Int} {t : Table} {rets : Nat → Bool} {entries : List Nat}
    (ok : flowOk ws t rets entries = true) {o : Nat} (h : t.start o = true) : o < ws.length := by
  obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp h
  have := (flowOk_entry ok e).1
  exact slice_lt this (by simp [Instr.words])

/-! ## The frame chain -/

/-- Reading `[fp + k]` for frame pointer `f`. -/
def frameRead (m : Memory) (f : Nat) (k : Int) : Option Felt := CellRef.read m ⟨0, 0, f⟩ ⟨.fp, k⟩

theorem read_fp (m : Memory) (x : Registers) (k : Int) :
    CellRef.read m x ⟨.fp, k⟩ = frameRead m x.fp k := by
  simp [frameRead, CellRef.read, CellRef.addr, Registers.base]

/-- The instruction is a `call`. -/
def isCall (ins : Instr) : Bool :=
  match ins.body with
  | .call _ _ => true
  | _ => false

/-- Offset `o` is the return site of a `call` entry: the offset right after it. -/
def Table.retSite (t : Table) (o : Nat) : Bool :=
  (List.range t.size).any fun o' =>
    match t.at o' with
    | some (ins, _) => isCall ins && o' + ins.size == o
    | none => false

theorem Table.retSite_of {t : Table} {o : Nat} {tg : DerefOrImm} {rel inc : Bool}
    {f : Option Footprint} (e : t.at o = some (⟨.call tg rel, inc⟩, f)) :
    t.retSite (o + Instr.size ⟨.call tg rel, inc⟩) = true := by
  simp only [Table.retSite, List.any_eq_true, List.mem_range]
  exact ⟨o, Table.at_lt e, by simp [e, isCall]⟩

theorem Table.retSite_call {t : Table} {o : Nat} (h : t.retSite o = true) :
    ∃ o' ins f, t.at o' = some (ins, f) ∧ isCall ins = true ∧ o' + ins.size = o := by
  simp only [Table.retSite, List.any_eq_true, List.mem_range] at h
  obtain ⟨o', _, h⟩ := h
  split at h
  · next ins f e =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨o', ins, f, e, h.1, h.2⟩
  · contradiction

/-- A value is the address of an entry that is the return site of a `call`. -/
def Good (base : Nat) (t : Table) (v : Nat) : Prop :=
  ∃ o, v = base + o ∧ t.start o = true ∧ t.retSite o = true

/-- The frame chain: the entry frame, or a saved return address at an entry
and a saved frame pointer that is again in the chain. -/
inductive FrameOk (m : Memory) (base : Nat) (t : Table) (F₀ : Nat) : Nat → Prop
  /-- The entry frame. -/
  | entry : FrameOk m base t F₀ F₀
  /-- A frame made by a `call`. -/
  | call {f : Nat} {r g : Felt} : frameRead m f (-1) = some r → Good base t r.val →
      frameRead m f (-2) = some g → FrameOk m base t F₀ g.val → FrameOk m base t F₀ f

/-- A frame made by a `call`, unfolded. -/
def Callee (m : Memory) (base : Nat) (t : Table) (F₀ f : Nat) : Prop :=
  ∃ r g, frameRead m f (-1) = some r ∧ Good base t r.val ∧ frameRead m f (-2) = some g ∧
    FrameOk m base t F₀ g.val

theorem FrameOk.callee {m : Memory} {base : Nat} {t : Table} {F₀ f : Nat}
    (h : FrameOk m base t F₀ f) (ne : f ≠ F₀) : Callee m base t F₀ f := by
  cases h with
  | entry => exact absurd rfl ne
  | call h1 h2 h3 h4 => exact ⟨_, _, h1, h2, h3, h4⟩

/-- **The invariant** of a live state. -/
structure Inv (m : Memory) (base : Nat) (ws : List Int) (t : Table) (F₀ : Nat) (x : Registers) :
    Prop where
  /-- The frame pointer is a field element. -/
  fp : x.fp < PRIME
  /-- The frame chain. -/
  frame : FrameOk m base t F₀ x.fp
  /-- At an entry, or at the runtime code after a `call`. -/
  pc : (∃ o, x.pc = base + o ∧ t.start o = true) ∨ (base + ws.length ≤ x.pc ∧ Callee m base t F₀ x.fp)

/-! ## The step -/

theorem prime_big : 2 ^ 65 < PRIME := by rw [PRIME_eq]; decide

theorem rel_target {pc : Nat} {v : Int} (h0 : 0 ≤ (pc : Int) + v) (h1 : (pc : Int) + v < 2 ^ 65) : (pc + (Felt.ofInt v).val) % PRIME = ((pc : Int) + v).toNat := by
  rw [Felt.val_ofInt, PRIME_eq]
  omega

/-- A `ret` with a `call` frame returns to an entry, in a frame of the chain. -/
theorem ret_step {m : Memory} {base : Nat} {ws : List Int} {t : Table} {F₀ : Nat} {x y : Registers}
    (cal : Callee m base t F₀ x.fp) (sem : retInstr.Sem m x y) : Inv m base ws t F₀ y := by
  obtain ⟨r, g, h1, ⟨o, ho, hs, _⟩, h3, h4⟩ := cal
  obtain ⟨r', g', e1, e2, hpc, _, hfp⟩ := sem
  rw [read_fp, h1] at e1
  rw [read_fp, h3] at e2
  cases e1; cases e2
  exact ⟨hfp ▸ g.isLt, hfp ▸ h4, .inl ⟨o, hpc ▸ ho, hs⟩⟩

/-- The registers move to the next instruction and keep `fp`. -/
theorem next_step {m : Memory} {base : Nat} {ws : List Int} {t : Table} {F₀ : Nat} {x y : Registers}
    (inv : Inv m base ws t F₀ x) {o : Nat} {ins : Instr} (pc : x.pc = base + o)
    (st : t.start (o + ins.size) = true) (hpc : y.pc = x.pc + ins.size) (hfp : y.fp = x.fp) :
    Inv m base ws t F₀ y :=
  ⟨hfp ▸ inv.fp, hfp ▸ inv.frame, .inl ⟨o + ins.size, by rw [hpc, pc]; omega, st⟩⟩

/-- **A live step keeps the invariant.** -/
theorem inv_step {m : Memory} {base : Nat} {ws : List Int} {t : Table} {rets : Nat → Bool}
    {entries : List Nat} (ok : flowOk ws t rets entries = true) (hl : Loaded m base ws)
    (hb : base + ws.length < 2 ^ 64) {F₀ : Nat}
    {x y : Registers} (retPc : ∀ o, rets o = true → x.pc = base + o → x.fp ≠ F₀)
    (runtime : base + ws.length ≤ x.pc → Loaded m x.pc retInstr.words)
    (inv : Inv m base ws t F₀ x) (hap : x.ap < 2 ^ 64)
    (step : Step m x y) : Inv m base ws t F₀ y := by
  rcases inv.pc with ⟨o, pc, st⟩ | ⟨rt, cal⟩
  · obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp st
    obtain ⟨sl, hv, so⟩ := flowOk_entry ok e
    have hlo : o < ws.length := flowOk_lt ok st
    have hl' : Loaded m x.pc ins.words := pc ▸ loaded_slice hl sl
    have sem := Instr.sem_of_step hv hl' step
    have hsz : ins.size ≤ 2 := by unfold Instr.size; split <;> omega
    rcases ins with ⟨body, inc⟩
    cases body with
    | assertEq a r =>
      obtain ⟨_, hpc, _, hfp⟩ := sem
      exact next_step inv pc so hpc hfp
    | qm31 d op a b =>
      obtain ⟨_, hpc, _, hfp⟩ := sem
      exact next_step inv pc so hpc hfp
    | blake s c b l =>
      obtain ⟨_, hpc, _, hfp⟩ := sem
      exact next_step inv pc so hpc hfp
    | addAp r =>
      obtain ⟨_, _, hpc, _, hfp⟩ := sem
      exact next_step inv pc so hpc hfp
    | jump tg rel =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        cases rel
        · simp [succOk] at so
        · obtain ⟨w, hw, hpc, _, hfp⟩ := sem
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          simp only [succOk, target] at so
          split at so
          · next h0 =>
            simp only [Option.any_some] at so
            have lt := flowOk_lt ok so
            refine ⟨hfp ▸ inv.fp, hfp ▸ inv.frame, .inl ⟨_, ?_, so⟩⟩
            rw [hpc]; simp only [jumpTarget, ↓reduceIte]; rw [rel_target (by omega) (by omega), pc]
            omega
          · simp at so
    | jnz tg c =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        obtain ⟨xv, _, z, nz, _, hfp⟩ := sem
        simp only [succOk, target, Bool.and_eq_true] at so
        obtain ⟨s1, s2⟩ := so
        by_cases h : xv = 0
        · exact next_step inv pc s1 (z h) hfp
        · obtain ⟨w, hw, hpc⟩ := nz h
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          split at s2
          · next h0 =>
            simp only [Option.any_some] at s2
            have lt := flowOk_lt ok s2
            refine ⟨hfp ▸ inv.fp, hfp ▸ inv.frame, .inl ⟨_, ?_, s2⟩⟩
            rw [hpc, rel_target (by omega) (by omega), pc]
            omega
          · simp at s2
    | call tg rel =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        cases rel
        · simp [succOk] at so
        · obtain ⟨w, hw, m0, m1, hpc, _, hfp⟩ := sem
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          simp only [succOk, target, Bool.and_eq_true] at so
          obtain ⟨s1, s2⟩ := so
          have lt1 := flowOk_lt ok s1
          have big := prime_big
          have r1 : frameRead m y.fp (-1) = some (Felt.ofNat' (x.pc + Instr.size ⟨.call (.imm v) true, inc⟩)) := by
            simp only [frameRead, CellRef.read, CellRef.addr, Registers.base, hfp]
            rw [addr_eq (by omega)]
            simpa [show ((x.ap : Int) + 2 + -1).toNat = x.ap + 1 by omega] using m1
          have r2 : frameRead m y.fp (-2) = some (Felt.ofNat' x.fp) := by
            simp only [frameRead, CellRef.read, CellRef.addr, Registers.base, hfp]
            rw [addr_eq (by omega)]
            simpa [show ((x.ap : Int) + 2 + -2).toNat = x.ap by omega] using m0
          have g1 : Good base t (Felt.ofNat' (x.pc + Instr.size ⟨.call (.imm v) true, inc⟩)).val := by
            refine ⟨o + Instr.size ⟨.call (.imm v) true, inc⟩, ?_, s1, Table.retSite_of e⟩
            rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
            omega
          have v2 : (Felt.ofNat' x.fp).val = x.fp := by
            rw [Felt.val_ofNat', Nat.mod_eq_of_lt inv.fp]
          have fr0 : FrameOk m base t F₀ (Felt.ofNat' x.fp).val := by rw [v2]; exact inv.frame
          have cal : Callee m base t F₀ y.fp := ⟨_, _, r1, g1, r2, fr0⟩
          have fr : FrameOk m base t F₀ y.fp := .call r1 g1 r2 fr0
          have fpl : y.fp < PRIME := by omega
          split at s2
          · next h0 =>
            simp only [Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at s2
            have e : y.pc = base + ((o : Int) + v).toNat := by
              rcases s2 with s2 | ⟨_, s3⟩
              · have := flowOk_lt ok s2
                rw [hpc]; simp only [jumpTarget, ↓reduceIte]; rw [rel_target (by omega) (by omega), pc]
                omega
              · rw [hpc]; simp only [jumpTarget, ↓reduceIte]; rw [rel_target (by omega) (by omega), pc]
                omega
            rcases s2 with s2 | ⟨s3, _⟩
            · exact ⟨fpl, fr, .inl ⟨_, e, s2⟩⟩
            · exact ⟨fpl, fr, .inr ⟨by omega, cal⟩⟩
          · simp at s2
    | ret =>
      have hr : rets o = true := by simpa [succOk] using so
      have ne := retPc o hr pc
      have hi : (⟨.ret, inc⟩ : Instr) = retInstr := by
        cases inc
        · rfl
        · simp [Instr.valid, Instr.rawOffsets] at hv
      rw [hi] at sem
      exact ret_step (inv.frame.callee ne) sem
  · exact ret_step cal (Instr.sem_of_step (by decide) (runtime rt) step)

/-! ## Code only a `call` reaches

`felt252_dict_squash` is one statement whose code contains functions of its
own, with their own `call` and `ret` instructions. Such a `ret` is not at a
return statement, so the live run does not say that its frame is not the entry
frame. `innerOk` proves it instead: a set of offsets is `inner` when control
enters it only through a `call`, and a `call` always makes a frame above the
entry frame, because `ap` never goes below it. -/

/-- Moving along the edge from `o` to `a` does not enter inner code. -/
def stays (inner : Nat → Bool) (o a : Nat) : Bool := !inner a || inner o

/-- The entry at `o` never lowers `ap` and enters inner code only by a `call`. -/
def innerEdge (inner : Nat → Bool) (o : Nat) (ins : Instr) : Bool :=
  match ins.body with
  | .assertEq .. | .qm31 .. | .blake .. => stays inner o (o + ins.size)
  | .addAp (.imm v) => decide (0 ≤ v) && decide (v < 2 ^ 64) && stays inner o (o + ins.size)
  | .jump (.imm v) _ => (target o v).all (stays inner o)
  | .jnz (.imm v) _ => stays inner o (o + ins.size) && (target o v).all (stays inner o)
  | .call (.imm _) _ => stays inner o (o + ins.size)
  | .ret => true
  | _ => false

/-- **The check of the inner offsets.** -/
def innerOk (t : Table) (inner : Nat → Bool) (entries : List Nat) : Bool :=
  entries.all (fun e => !inner e) && (List.range t.size).all fun o =>
    match t.at o with
    | some (ins, _) => innerEdge inner o ins
    | none => true

theorem innerOk_edge {t : Table} {inner : Nat → Bool} {entries : List Nat}
    (ok : innerOk t inner entries = true) {o : Nat} {ins : Instr} {f : Option Footprint}
    (e : t.at o = some (ins, f)) : innerEdge inner o ins = true := by
  simp only [innerOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  simpa [e] using ok.2 o (Table.at_lt e)

/-- Inner code, or past the code of the program. -/
def outside (ws : List Int) (inner : Nat → Bool) (o : Nat) : Bool := inner o || decide (ws.length ≤ o)

/-- The frame chain, with every saved frame that returns to inner code above
the entry frame. -/
inductive FrameIn (m : Memory) (base : Nat) (inner : Nat → Bool) (F₀ : Nat) : Nat → Prop
  /-- The entry frame. -/
  | entry : FrameIn m base inner F₀ F₀
  /-- A frame made by a `call`. -/
  | call {f : Nat} {r g : Felt} : frameRead m f (-1) = some r → frameRead m f (-2) = some g →
      (∀ o, r.val = base + o → inner o = true → g.val ≠ F₀) → FrameIn m base inner F₀ g.val →
      FrameIn m base inner F₀ f

/-- **The invariant of inner code.** -/
structure Depth (m : Memory) (base : Nat) (inner : Nat → Bool) (F₀ : Nat) (x : Registers) : Prop where
  /-- `ap` is at or above the entry frame. -/
  ap : F₀ ≤ x.ap
  /-- The frame chain. -/
  frame : FrameIn m base inner F₀ x.fp
  /-- Inner code never runs in the entry frame. -/
  inner : ∀ o, x.pc = base + o → inner o = true → x.fp ≠ F₀

/-- A `ret` outside the entry frame keeps the invariant. -/
theorem Depth.ret {m : Memory} {base : Nat} {inner : Nat → Bool} {F₀ : Nat} {x y : Registers}
    (d : Depth m base inner F₀ x) (ne : x.fp ≠ F₀) (sem : retInstr.Sem m x y) :
    Depth m base inner F₀ y := by
  obtain ⟨r', g', e1, e2, hpc, hap, hfp⟩ := sem
  obtain ⟨ap, frame, _⟩ := d
  generalize hf : x.fp = f at frame ne
  cases frame with
  | entry => exact absurd rfl ne
  | call h1 h2 h3 h4 =>
    rw [read_fp, hf, h1] at e1
    rw [read_fp, hf, h2] at e2
    cases e1; cases e2
    exact ⟨hap ▸ ap, hfp ▸ h4, fun o ho i => hfp ▸ h3 o (hpc ▸ ho) i⟩

/-- **A live step keeps the invariant of inner code.** -/
theorem depth_step {m : Memory} {base : Nat} {ws : List Int} {t : Table} {rets : Nat → Bool}
    {inner : Nat → Bool} {entries : List Nat} (ok : flowOk ws t rets entries = true)
    (io : innerOk t inner entries = true) (hl : Loaded m base ws) (hb : base + ws.length < 2 ^ 64)
    {F₀ : Nat} {x y : Registers} (retPc : ∀ o, rets o = true → x.pc = base + o → x.fp ≠ F₀)
    (runtime : base + ws.length ≤ x.pc → Loaded m x.pc retInstr.words)
    (inv : Inv m base ws t F₀ x) (hap : x.ap < 2 ^ 64)
    (d : Depth m base (outside ws inner) F₀ x) (step : Step m x y) :
    Depth m base (outside ws inner) F₀ y := by
  have big := prime_big
  rcases inv.pc with ⟨o, pc, st⟩ | ⟨rt, _⟩
  · obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp st
    obtain ⟨sl, hv, so⟩ := flowOk_entry ok e
    have ie := innerOk_edge io e
    have hlo : o < ws.length := flowOk_lt ok st
    have hl' : Loaded m x.pc ins.words := pc ▸ loaded_slice hl sl
    have sem := Instr.sem_of_step hv hl' step
    -- Along an edge in the same frame, inner code is entered from inner code only.
    have back : ∀ {a}, t.start a = true → stays inner o a = true → outside ws inner a = true →
        x.fp ≠ F₀ := by
      intro a sa h i
      have := flowOk_lt ok sa
      simp only [outside, Bool.or_eq_true, decide_eq_true_eq] at i
      have ia : inner a = true := i.resolve_right (by omega)
      simp only [stays, ia, Bool.not_true, Bool.false_or] at h
      exact d.inner o pc (by simp [outside, h])
    have same : ∀ {a}, y.pc = base + a → t.start a = true → stays inner o a = true → y.fp = x.fp →
        ∀ o', y.pc = base + o' → outside ws inner o' = true → y.fp ≠ F₀ := by
      intro a ha sa h hfp o' ho' i
      have : o' = a := by omega
      subst this
      exact hfp ▸ back sa h i
    -- A relative target is the offset `target` computes.
    have far : ∀ {v : Int}, (target o v).any t.start = true →
        (target o v).all (stays inner o) = true → y.pc = (x.pc + (Felt.ofInt v).val) % PRIME →
        ∃ a, y.pc = base + a ∧ t.start a = true ∧ stays inner o a = true := by
      intro v h h' hpc
      unfold target at h h'
      split at h
      · next h0 =>
        rw [ite_eq_left h0] at h'
        simp only [Option.any_some] at h
        simp only [Option.all_some] at h'
        have lt := flowOk_lt ok h
        refine ⟨_, ?_, h, h'⟩
        rw [hpc, rel_target (by omega) (by omega), pc]
        omega
      · simp at h
    rcases ins with ⟨body, inc⟩
    cases body with
    | assertEq a r =>
      obtain ⟨_, hpc, h3, hfp⟩ := sem
      exact ⟨by have := d.ap; omega, hfp ▸ d.frame, same (by omega) so ie hfp⟩
    | qm31 dst op a b =>
      obtain ⟨_, hpc, h3, hfp⟩ := sem
      exact ⟨by have := d.ap; omega, hfp ▸ d.frame, same (by omega) so ie hfp⟩
    | blake s c b l =>
      obtain ⟨_, hpc, h3, hfp⟩ := sem
      exact ⟨by have := d.ap; omega, hfp ▸ d.frame, same (by omega) so ie hfp⟩
    | addAp r =>
      cases r with
      | imm v =>
        obtain ⟨w, hw, hpc, h3, hfp⟩ := sem
        simp only [ResOperand.eval, Option.some.injEq] at hw
        subst hw
        simp only [innerEdge, Bool.and_eq_true, decide_eq_true_eq] at ie
        obtain ⟨⟨v0, v1⟩, ie⟩ := ie
        refine ⟨?_, hfp ▸ d.frame, same (by omega) so ie hfp⟩
        have := d.ap
        rw [h3, rel_target (by omega) (by omega)]
        omega
      | _ => simp [innerEdge] at ie
    | jump tg rel =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        cases rel
        · simp [succOk] at so
        · obtain ⟨w, hw, hpc, h3, hfp⟩ := sem
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          obtain ⟨a, ha, ta, sa⟩ := far (by simpa [succOk] using so) ie hpc
          exact ⟨by have := d.ap; omega, hfp ▸ d.frame, same ha ta sa hfp⟩
    | jnz tg c =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        obtain ⟨xv, _, z, nz, h3, hfp⟩ := sem
        simp only [succOk, Bool.and_eq_true] at so
        simp only [innerEdge, Bool.and_eq_true] at ie
        refine ⟨by have := d.ap; omega, hfp ▸ d.frame, ?_⟩
        by_cases h : xv = 0
        · have := z h
          exact same (by omega) so.1 ie.1 hfp
        · obtain ⟨w, hw, hpc⟩ := nz h
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          obtain ⟨a, ha, ta, sa⟩ := far so.2 ie.2 hpc
          exact same ha ta sa hfp
    | call tg rel =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        obtain ⟨w, hw, m0, m1, hpc, h3, hfp⟩ := sem
        have da := d.ap
        have v2 : (Felt.ofNat' x.fp).val = x.fp := by
          rw [Felt.val_ofNat', Nat.mod_eq_of_lt inv.fp]
        have hs : Instr.size ⟨.call (.imm v) rel, inc⟩ ≤ 2 := by unfold Instr.size; split <;> omega
        have r1 : frameRead m y.fp (-1) =
            some (Felt.ofNat' (x.pc + Instr.size ⟨.call (.imm v) rel, inc⟩)) := by
          simp only [frameRead, CellRef.read, CellRef.addr, Registers.base, hfp]
          rw [addr_eq (by omega)]
          simpa [show ((x.ap : Int) + 2 + -1).toNat = x.ap + 1 by omega] using m1
        have r2 : frameRead m y.fp (-2) = some (Felt.ofNat' x.fp) := by
          simp only [frameRead, CellRef.read, CellRef.addr, Registers.base, hfp]
          rw [addr_eq (by omega)]
          simpa [show ((x.ap : Int) + 2 + -2).toNat = x.ap by omega] using m0
        refine ⟨by omega, .call r1 r2 (fun o' ho i => ?_) (by rw [v2]; exact d.frame),
          fun _ _ _ => by omega⟩
        rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at ho
        have : o' = o + Instr.size ⟨.call (.imm v) rel, inc⟩ := by omega
        subst this
        have s1 : t.start (o + Instr.size ⟨.call (.imm v) rel, inc⟩) = true := by
          cases rel
          · simp [succOk] at so
          · simp only [succOk, Bool.and_eq_true] at so; exact so.1
        rw [v2]
        exact back s1 ie i
    | ret =>
      have hr : rets o = true := by simpa [succOk] using so
      have hi : (⟨.ret, inc⟩ : Instr) = retInstr := by
        cases inc
        · rfl
        · simp [Instr.valid, Instr.rawOffsets] at hv
      rw [hi] at sem
      exact d.ret (retPc o hr pc) sem
  · refine d.ret (d.inner (x.pc - base) (by omega) ?_) (Instr.sem_of_step (by decide) (runtime rt) step)
    simp only [outside, Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- Propose the inner offsets: the entries no path from a function entry
reaches without following a `call`. Untrusted: `innerOk` checks the result. -/
def innerOf (t : Table) (entries : List Nat) : Nat → Bool :=
  let outer := Id.run do
    let mut seen := Array.replicate t.size false
    let mut work := entries
    let mut fuel := 4 * t.size + entries.length
    while fuel > 0 do
      fuel := fuel - 1
      let o :: rest := work | break
      work := rest
      if t.start o && !(seen[o]?.getD true) then
        seen := seen.setIfInBounds o true
        if let some (ins, _) := t.at o then
          work := match ins.body with
            | .jump (.imm v) _ => (target o v).toList ++ work
            | .jnz (.imm v) _ => (o + ins.size) :: (target o v).toList ++ work
            | .ret => work
            | _ => (o + ins.size) :: work
    return seen
  fun o => t.start o && !(outer[o]?.getD true)

/-! ## The table of a checked program -/

/-- Statement `i` is a `return`. -/
def isRetStmt (p : Sierra) (i : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.ret _) => true
  | _ => false

/-- Offset `o` is the word of a return statement. -/
def retAt (p : Sierra) (cert : Cert) (o : Nat) : Bool :=
  (List.range p.stmts.size).any fun r => isRetStmt p r && pcOfCert cert r == o

theorem retAt_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {o : Nat} (h : retAt p cert o = true) (base : Nat) :
    (annotOf p c cert md envs).RetPc base (base + o) := by
  simp only [retAt, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, hr, hret, e⟩ := h
  refine ⟨r, hr, ?_, by simp [annotOf, e]⟩
  unfold isRetStmt at hret
  split at hret
  · next args heq => exact ⟨args, by simp [annotOf, meaning, heq]⟩
  · contradiction

/-- The instructions of statement `i`: its `ret`, the registry's code, or the
`call` of a function call. -/
def stmtEntries (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (i : Nat) : List (Nat × Instr × Option Footprint) :=
  let pc := pcOfCert cert i
  if isRetStmt p i then [(pc, retInstr, none)] else
  match instAt p c cert md i, compAt p c cert md envs i with
  | some (impl, _, _), some comp =>
    (List.range comp.code.length).filterMap fun j =>
      comp.code[j]?.map fun ins => (pc + codeSize (comp.code.take j), ins, some (Footprint.classify impl))
  | _, _ =>
    match c.bytecode[pc + 1]? with
    | some k => [(pc, callInstr k, none)]
    | none => []

/-- The instruction table of a checked program. -/
def table (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Table :=
  (List.range p.stmts.size).foldl (fun t i =>
    (stmtEntries p c cert md envs i).foldl (fun t (o, e) => t.setIfInBounds o (some e)) t)
    (Array.replicate c.bytecode.size none)

/-- The certified function entries. -/
def entriesOf (cert : Cert) : List Nat := cert.entries.filterMap id

/-- The inner offsets of a checked program. -/
def innerAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) :
    Nat → Bool := innerOf (table p c cert md envs) (entriesOf cert)

/-- A `ret` may be at a return statement or in inner code. -/
def retsOf (p : Sierra) (cert : Cert) (inner : Nat → Bool) (o : Nat) : Bool := retAt p cert o || inner o

/-- Every entry with a `[[c] + k]` operand belongs to a modeled statement. -/
def modeledOk (t : Table) : Bool :=
  (List.range t.size).all fun o =>
    match t.at o with
    | some (ins, f) => !ins.through.isSome || f.any fun g => g != .unmodeled
    | none => true

theorem modeledOk_at {t : Table} (h : modeledOk t = true) {o : Nat} {ins : Instr}
    {f : Option Footprint} (e : t.at o = some (ins, f)) (th : ins.through.isSome = true) :
    ∃ g, f = some g ∧ g ≠ .unmodeled := by
  have := List.all_eq_true.mp h o (List.mem_range.mpr (Table.at_lt e))
  simp only [e, th, Bool.not_true, Bool.false_or] at this
  cases f with
  | none => simp at this
  | some g => exact ⟨g, rfl, by simpa using this⟩

/-- **The control-flow check of a program**, for the inner offsets `inner`. -/
def controlOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (inner : Nat → Bool) : Bool :=
  decide (pcOfCert cert p.stmts.size ≤ c.bytecode.size) &&
    flowOk (codeWords p c cert) (table p c cert md envs) (retsOf p cert inner) (entriesOf cert) &&
    innerOk (table p c cert md envs) inner (entriesOf cert)

theorem controlOk_flow {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {inner : Nat → Bool} (ok : controlOk p c cert md envs inner = true) :
    flowOk (codeWords p c cert) (table p c cert md envs) (retsOf p cert inner) (entriesOf cert) = true := by
  simp only [controlOk, Bool.and_eq_true] at ok
  exact ok.1.2

/-- The control-flow check, and every pointer access belongs to a modeled statement. -/
def verifyFlow (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  controlOk p c cert md envs (innerAt p c cert md envs) && modeledOk (table p c cert md envs)

/-! ## Every live state satisfies the invariant -/

theorem RunS.snoc {m : Memory} {live : Registers → Prop} :
    ∀ {k : Nat} {s u v : Registers}, RunS m live k s u → live u → Step m u v → RunS m live (k + 1) s v
  | _, _, _, _, .done _, hl, hs => .step hl hs (.done _)
  | _, _, _, _, .step hin hst hr, hl, hs => .step hin hst (RunS.snoc hr hl hs)

theorem RunS.of_trace {m : Memory} {live : Registers → Prop} {tr : Nat → Registers} {N : Nat}
    (ht : Trace m N tr) (hl : ∀ j, j < N → live (tr j)) : ∀ j, j ≤ N → RunS m live j (tr 0) (tr j)
  | 0, _ => .done _
  | j + 1, h => RunS.snoc (RunS.of_trace ht hl j (by omega)) (hl j (by omega)) (ht j (by omega))

/-- **The invariant along the live run of the backend theorem.** -/
theorem flow_trace {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report} {inner : Nat → Bool}
    {f : SFunc} {args : List Sierra.Value} {m : Memory} {base : Nat} {s₀ t : Registers}
    (ctl : controlOk p c cert md r.envs inner = true)
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      (∀ j, j < N → base + (codeWords p c cert).length ≤ (tr j).pc →
        Loaded m (tr j).pc retInstr.words) ∧
      (∀ j, j ≤ N → Inv m base (codeWords p c cert) (table p c cert md r.envs) s₀.fp (tr j)) ∧
      (∀ j, j < N → ∀ o, retsOf p cert inner o = true → (tr j).pc = base + o → (tr j).fp ≠ s₀.fp) ∧
      (∀ j, j ≤ N → (tr j).ap < 2 ^ 64) ∧
      ∃ e ∈ entriesOf cert, s₀.pc = base + e := by
  simp only [controlOk, Bool.and_eq_true, decide_eq_true_eq] at ctl
  obtain ⟨⟨fits, ok⟩, io⟩ := ctl
  have len := codeWords_length fits
  have hl := loaded_take run.loaded (pcOfCert cert p.stmts.size)
  obtain ⟨enabled, N, hr, hap, _⟩ := run.trace
  obtain ⟨tr, h0, hn, ht, hlive⟩ := RunS.trace hr
  have pre := RunS.of_trace ht hlive
  have rt : ∀ j, j < N → base + (codeWords p c cert).length ≤ (tr j).pc →
      Loaded m (tr j).pc retInstr.words := by
    intro j hj ge
    rcases (hlive j hj).1 with ⟨_, b2⟩ | ⟨_, _, _, ret⟩
    · have : (annotOf p c cert md r.envs).pcOf (annotOf p c cert md r.envs).n =
          pcOfCert cert p.stmts.size := rfl
      omega
    · exact ret
  have bd : base + (codeWords p c cert).length < 2 ^ 64 := by have := run.bound; omega
  have en : ∃ e ∈ entriesOf cert, s₀.pc = base + e := by
    obtain ⟨e, hfe, pc⟩ := run.entry
    exact ⟨e, List.mem_filterMap.mpr ⟨some e, (List.of_mem_zip hfe).2, rfl⟩, pc⟩
  -- A `ret` at a return statement is live only outside the entry frame; inner code is always outside it.
  have rp : ∀ j, j < N → Depth m base (outside (codeWords p c cert) inner) s₀.fp (tr j) →
      ∀ o, retsOf p cert inner o = true → (tr j).pc = base + o → (tr j).fp ≠ s₀.fp := by
    intro j hj d o h pc
    simp only [retsOf, Bool.or_eq_true] at h
    rcases h with h | h
    · exact fun e => (hlive j hj).2 ⟨pc ▸ retAt_sound h base, h0 ▸ e⟩
    · exact d.inner o pc (by simp [outside, h])
  have both : ∀ j, j ≤ N → Inv m base (codeWords p c cert) (table p c cert md r.envs) s₀.fp (tr j) ∧
      Depth m base (outside (codeWords p c cert) inner) s₀.fp (tr j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0]
      obtain ⟨e, mem, pc⟩ := en
      have a0 := hap 0 s₀ (.done _)
      have big := prime_big
      have st : (table p c cert md r.envs).start e = true := by
        simp only [flowOk, Bool.and_eq_true, List.all_eq_true] at ok
        exact ok.2 e mem
      refine ⟨⟨by rw [← run.frame]; omega, .entry, .inl ⟨e, pc, st⟩⟩,
        ⟨Nat.le_of_eq run.frame.symm, .entry, fun o ho i => ?_⟩⟩
      have : o = e := by omega
      subst this
      have := flowOk_lt ok st
      simp only [innerOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at io
      simp only [outside, io.1 o mem, Bool.false_or, decide_eq_true_eq] at i
      omega
    | succ j ih =>
      intro hj
      obtain ⟨iv, d⟩ := ih (by omega)
      have ru := pre j (by omega)
      rw [h0] at ru
      exact ⟨inv_step ok hl bd (rp j (by omega) d) (rt j (by omega)) iv (hap _ _ ru) (ht j (by omega)),
        depth_step ok io hl bd (rp j (by omega) d) (rt j (by omega)) iv (hap _ _ ru) d
          (ht j (by omega))⟩
  exact ⟨N, tr, h0, hn, ht, rt, fun j hj => (both j hj).1,
    fun j hj => rp j hj (both j (by omega)).2, fun j hj => hap _ _ (h0 ▸ pre j hj), en⟩

/-- The live run of a program that passes `controlOk`: every state satisfies the
control-flow invariant, starting at a certified entry. -/
structure LiveTrace (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (inner : Nat → Bool) (m : Memory) (base : Nat) (tr : Nat → Registers) (N : Nat) : Prop where
  /-- A run of the machine. -/
  trace : Trace m N tr
  /-- The whole image is loaded. -/
  image : Loaded m base c.bytecode.toList
  /-- The code is loaded. -/
  code : Loaded m base (codeWords p c cert)
  /-- The code is at valid addresses. -/
  bound : base + (codeWords p c cert).length < 2 ^ 64
  /-- Past the code the run executes a runtime `ret`. -/
  runtime : ∀ j, j < N → base + (codeWords p c cert).length ≤ (tr j).pc →
    Loaded m (tr j).pc retInstr.words
  /-- Every state is at an instruction start, in a frame of the chain. -/
  inv : ∀ j, j ≤ N → Inv m base (codeWords p c cert) (table p c cert md envs) (tr 0).fp (tr j)
  /-- A live `ret` is outside the entry frame. -/
  rets : ∀ j, j < N → ∀ o, retsOf p cert inner o = true → (tr j).pc = base + o →
    (tr j).fp ≠ (tr 0).fp
  /-- `ap` is a valid pointer. -/
  ap : ∀ j, j ≤ N → (tr j).ap < 2 ^ 64
  /-- The run starts at a certified entry. -/
  entry : ∃ e ∈ entriesOf cert, (tr 0).pc = base + e

theorem live_trace {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report} {inner : Nat → Bool}
    {f : SFunc} {args : List Sierra.Value} {m : Memory} {base : Nat} {s₀ t : Registers}
    (ctl : controlOk p c cert md r.envs inner = true)
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ LiveTrace p c cert md r.envs inner m base tr N := by
  obtain ⟨N, tr, h0, hn, ht, rt, inv, rp, ap, en⟩ := flow_trace ctl run
  refine ⟨N, tr, h0, hn, ht, run.loaded, loaded_take run.loaded _, ?_, rt, h0 ▸ inv, h0 ▸ rp, ap, h0 ▸ en⟩
  have := run.bound
  simp only [codeWords, List.length_take, Array.length_toList]
  omega

/-- **No claim at an immediate slot.** For a program that passes
`verifyFlow`, every first heap access of the live run, under any layout of
its trace, is the `[[c] + k]` operand of the table entry at the step's `pc`,
and that entry belongs to a modeled statement. -/
theorem program_flow_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (ok : verifyFlow p c cert md r.envs = true) {f : SFunc} {args : List Sierra.Value}
    {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      ∀ Lay, SegHyp m tr N Lay → ∀ cell k, HeapFirst m tr N Lay cell k →
        ∃ o ins g, (tr k).pc = base + o ∧ (table p c cert md r.envs).at o = some (ins, some g) ∧
          g ≠ .unmodeled ∧ ins.throughCell m (tr k) = some cell := by
  simp only [verifyFlow, Bool.and_eq_true] at ok
  obtain ⟨ctl, modeled⟩ := ok
  obtain ⟨N, tr, h0, hn, ht, rt, inv, _⟩ := flow_trace ctl run
  have flow := controlOk_flow ctl
  have hl := loaded_take run.loaded (pcOfCert cert p.stmts.size)
  refine ⟨N, tr, h0, hn, ht, fun Lay seg cell k hf => ?_⟩
  obtain ⟨hk, lo, acc, _⟩ := hf
  rcases (inv k (by omega)).pc with ⟨o, pc, st⟩ | ⟨rtk, _⟩
  · obtain ⟨⟨ins, fo⟩, e⟩ := Table.start_iff.mp st
    obtain ⟨sl, hv, _⟩ := flowOk_entry flow e
    have hl' : Loaded m (tr k).pc ins.words := pc ▸ loaded_slice hl sl
    rcases Accesses.of_instr hl' hv acc with d | th
    · exact absurd (seg.ordered.below (seg.direct_runner hk d)) (Nat.not_lt.mpr lo)
    · have isS : ins.through.isSome = true := by
        cases h : ins.through with
        | none => rw [Instr.throughCell_none h] at th; contradiction
        | some _ => rfl
      obtain ⟨g, rfl, ne⟩ := modeledOk_at modeled e isS
      exact ⟨o, ins, g, pc, e, ne, th⟩
  · rcases Accesses.of_instr (ins := retInstr) (rt k hk rtk) (by decide) acc with d | th
    · exact absurd (seg.ordered.below (seg.direct_runner hk d)) (Nat.not_lt.mpr lo)
    · rw [Instr.throughCell_none rfl] at th; contradiction

/-! ## Non-vacuity and a negative control -/

/-- Two `array_append` stores followed by `ret`. -/
def demoCode : List Instr := demoAppend.code ++ [retInstr]

/-- The table of `demoCode`: the stores at 0 and 1, the `ret` at 2. -/
def demoTable : Table :=
  #[some (demoStore 0, some .extend), some (demoStore 1, some .extend), some (retInstr, none)]

/-- **Non-vacuity.** The demo table passes the control-flow check. -/
theorem demo_flow : flowOk (wordsOf demoCode) demoTable (· == 2) [0] = true ∧ modeledOk demoTable = true := by
  decide

/-- `jmp rel 1`: a jump into its own immediate slot, then `ret`. -/
def immJump : List Instr := [⟨.jump (.imm 1) true, false⟩, retInstr]

/-- **Negative control.** A jump into an immediate slot is refused, whether
the slot is left out of the table or listed as an instruction it is not. -/
theorem demo_imm_jump :
    flowOk (wordsOf immJump) #[some (⟨.jump (.imm 1) true, false⟩, none), none, some (retInstr, none)]
        (· == 2) [0] = false ∧
      flowOk (wordsOf immJump)
        #[some (⟨.jump (.imm 1) true, false⟩, none), some (retInstr, none), some (retInstr, none)]
        (· == 2) [0] = false := by
  decide

/-- `call rel 3; ret; ret`: the statement's `ret` is at 2, a function's own `ret` at 3. -/
def innerCall : List Instr := [⟨.call (.imm 3) true, false⟩, retInstr, retInstr]

/-- The table of `innerCall`. -/
def innerTable : Table :=
  #[some (⟨.call (.imm 3) true, false⟩, some .dict), none, some (retInstr, none), some (retInstr, some .dict)]

/-- **Inner code.** The `ret` at 3 is not a return statement. It is accepted
because only the `call` reaches it, which `innerOf` finds and `innerOk` checks. -/
theorem demo_inner :
    flowOk (wordsOf innerCall) innerTable (· == 2) [0] = false ∧
      flowOk (wordsOf innerCall) innerTable (fun o => o == 2 || o == 3) [0] = true ∧
      innerOk innerTable (· == 3) [0] = true := by
  decide

/-- **Negative controls.** Inner code that a function entry, a jump or the
return site of an outer `call` reaches is refused, and so is a step that may lower `ap`. -/
theorem demo_inner_refused :
    innerOk innerTable (· == 3) [0, 3] = false ∧
      innerOk innerTable (· == 2) [0] = false ∧
      innerOk #[some (⟨.jump (.imm 2) true, false⟩, none), none, some (retInstr, none)] (· == 2) [0] = false ∧
      innerOk #[some (⟨.addAp (.imm (-1)), false⟩, none), none, some (retInstr, none)] (fun _ => false) [0] =
        false := by
  decide

end HairyCairoChecker.V1.Flow
