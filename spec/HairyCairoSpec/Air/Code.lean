import HairyCairoSpec.Air.Run
import HairyCairoSpec.EndToEnd.Forward

/-!
# Checked code: every allowed run is a run of `Casm.Step`

`Layout.check` is a check of the bytecode alone. It covers calls, recursion and loops, but no jump
whose target is read from memory. `Layout.covers` then holds for **every** field memory that contains
the code and the two saved words of the entry frame: a run up to the first arrival at the return
address stays in the code, no register wraps, and every transition is a `Casm.Step`.

Where each fact comes from:

* **Placement.** The code, the frame and the return address lie below `2^63`, the return address is
  outside the code, and the frame starts at least `low` cells above zero.
* **Code.** Instructions decode and are `Determined`, static jumps stay in the listed starts, `ap` grows
  by less than `2^32` per step, and register offsets are at least `-low`.
* **The run itself.** `call` asserts both saved words of the new frame, and memory never changes, so each
  `ret` goes back to its caller. No assumption about the prover is needed.
* **The length of the trace.** At an extended instruction the registers must be `Narrow`. `Fits` asks for
  it as arithmetic on the entry frame, the number of steps and the growth of `ap` in the code. Code
  without such instructions does not need it.
* **Neither.** A pointer read from a cell may hold any value. With an offset of zero or more its use
  cannot lie below zero. With a negative offset it can. Such uses must be listed in `deep`, and the
  theorem then has the premise `Deep`. `needs_deep`, in the checker's `EndToEnd/FieldControls`, shows that
  the premise is necessary.
-/

namespace HairyCairoSpec.Air

open HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.EndToEnd (instrAt)

/-- Proposals of an untrusted tool. A wrong one makes the check fail. -/
structure Layout where
  /-- Offsets of the instructions that a run may reach. -/
  starts : List Nat
  /-- No operand lies further below its register. -/
  low : Nat
  /-- Offsets of instructions that use a pointer with a negative offset. -/
  deep : List Nat
  deriving DecidableEq, Repr

/-- The immediate of an instruction. -/
def immediate (ws : List Int) (i : Instruction) (o : Nat) : Option Int :=
  if i.op1Addr = .imm ∧ i.off2.val = 1 then ws[o + 1]? else none

namespace Layout

variable (c : Layout) (ws : List Int) (i : Instruction) (o : Nat)

/-- A jump target. -/
def goes (x : Int) : Bool := decide (0 ≤ x) && c.starts.contains x.toNat

/-- A register offset that the frame leaves room for. -/
def near (off : Offset) : Bool := decide (-(c.low : Int) ≤ off.val)

/-- No operand lies below zero, except perhaps the listed pointer uses. -/
def reads : Bool :=
  c.near i.off0 && c.near i.off1 &&
    match i.op1Addr with
    | .imm => decide (0 ≤ i.off2.val)
    | .ap | .fp => c.near i.off2
    | .op0 => decide (0 ≤ i.off2.val) || c.deep.contains o

/-- A static target relative to the instruction. -/
def jumps : Bool :=
  i.opcodeExtension == .stone && (immediate ws i o).any fun v => c.goes (o + v)

/-- `ap` grows by a small static amount. -/
def grows : Bool :=
  match i.apUpdate with
  | .regular | .add1 => true
  | .add => i.opcodeExtension == .stone && i.res == .op1 &&
      (immediate ws i o).any fun v => decide (0 ≤ v ∧ v < 2 ^ 32)
  | .add2 => false

/-- `ap` grows by at most this much here. The cap changes nothing for code that passes the check. -/
def growth : Nat :=
  match i.apUpdate with
  | .add => min (2 ^ 32) (((immediate ws i o).getD 0).toNat)
  | _ => 2

/-- `ap` grows by at most this much in one step of the code. -/
def rise : Nat :=
  c.starts.foldr (fun o n => max (((instrAt ws o).map fun i => growth ws i o).getD 0) n) 0

/-- No listed instruction is an extended one. -/
def plain : Bool := c.starts.all fun o => (instrAt ws o).all fun i => i.opcodeExtension == .stone

/-- In `n` steps from an entry frame at `bottom` no extended instruction meets a wide register. -/
def Fits (bottom n : Nat) : Prop := c.plain ws = true ∨ bottom + n * c.rise ws < 2 ^ 29

instance (bottom n : Nat) : Decidable (c.Fits ws bottom n) := by unfold Fits; infer_instance

/-- All successors are listed. A `call` writes the two saved words, and a `ret` is the standard word. -/
def next : Bool :=
  match i.opcode with
  | .ret => ws[o]? == retInstr.words[0]?
  | .call => i.pcUpdate == .jumpRel && i.res == .op1 && c.jumps ws i o && c.goes (o + i.size) &&
      i.dstRegister == .ap && i.off0.val == 0 && i.op0Register == .ap && i.off1.val == 1
  | .nop | .assertEq => grows ws i o &&
      match i.pcUpdate with
      | .regular => c.goes (o + i.size)
      | .jump => false
      | .jumpRel => i.res == .op1 && c.jumps ws i o
      | .jnz => c.goes (o + i.size) && c.jumps ws i o

/-- The check of one instruction. -/
def ok (o : Nat) : Bool :=
  match instrAt ws o with
  | none => false
  | some i => decide (Determined i) && c.reads i o && c.next ws i o

/-- **The check.** Every listed instruction is fine and leads to listed instructions only. -/
def check : Bool := c.starts.all (c.ok ws)

variable {c ws}

theorem Fits.mono {bottom n k : Nat} (h : c.Fits ws bottom n) (le : k ≤ n) : c.Fits ws bottom k :=
  h.imp id fun h => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) h

theorem growth_le : growth ws i o ≤ 2 ^ 32 := by
  unfold growth
  split
  · exact Nat.min_le_left _ _
  · decide

theorem rise_le : c.rise ws ≤ 2 ^ 32 := by
  unfold rise
  induction c.starts with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    refine Nat.max_le.mpr ⟨?_, ih⟩
    cases instrAt ws o
    · exact Nat.zero_le _
    · exact growth_le _ _

theorem le_rise {i : Instruction} {o : Nat} (h : o ∈ c.starts) (hi : instrAt ws o = some i) :
    growth ws i o ≤ c.rise ws := by
  unfold rise
  generalize c.starts = os at h
  induction os with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.foldr_cons, hi, Option.map_some, Option.getD_some]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

end Layout

/-- The two saved words of a frame. -/
def Saved (m : Casm.Memory) (fp : Nat) (old ret : Nat) : Prop :=
  m (fp - 2) = some (Felt.ofNat' old) ∧ m (fp - 1) = some (Felt.ofNat' ret)

/-- The entry frame at `bottom`, or a frame that a `call` in the code opened. -/
inductive Frame (m : Casm.Memory) (c : Layout) (base bottom : Nat) : Nat → Prop where
  /-- The entry frame. -/
  | entry : Frame m c base bottom bottom
  /-- The frame of a callee. -/
  | call {old fp r : Nat} : Frame m c base bottom old → bottom ≤ old → old ≤ fp →
      r ∈ c.starts → Saved m fp old (base + r) → Frame m c base bottom fp

/-- Where code, entry frame and return address lie. All four are public. -/
structure Placed (c : Layout) (words base bottom halt : Nat) : Prop where
  /-- The code ends in the address range. -/
  code : base + words < 2 ^ 63
  /-- So does the frame. -/
  frame : bottom < 2 ^ 63
  /-- The saved words are above zero. -/
  two : 2 ≤ bottom
  /-- So is every operand of the entry frame. -/
  low : c.low ≤ bottom
  /-- The return address is not in the code. -/
  outside : halt < base ∨ base + words ≤ halt
  /-- It is an address. -/
  halt : halt < 2 ^ 63

/-- Before the return: in the code, with registers that did not wrap. -/
structure Within (words base bottom halt : Nat) (s : Registers) : Prop where
  /-- Not yet at the return address. -/
  running : s.pc ≠ halt
  /-- In the loaded code. -/
  code : InRange base words s.pc
  /-- `ap` is above the entry frame and far below `PRIME`. -/
  ap : bottom ≤ s.ap ∧ s.ap < 2 ^ 100
  /-- So is `fp`. -/
  fp : bottom ≤ s.fp ∧ s.fp < 2 ^ 100

/-- **What the code cannot give.** At every listed instruction that a run of `Casm.Step` reaches, the
pointer cell holds a value large enough for the negative offset. Nothing is asked if `deep` is empty. -/
def Deep (m : Memory) (c : Layout) (ws : List Int) (base bottom halt : Nat) (s : Registers) : Prop :=
  ∀ k o i ap fp, o ∈ c.deep → instrAt ws o = some i → i.op1Addr = .op0 →
    Casm.RunS m.lower (Within ws.length base bottom halt) k s ⟨base + o, ap, fp⟩ →
    0 ≤ ((m.at ((State.of ⟨base + o, ap, fp⟩).base i.op0Register) i.off1).val : Int) + i.off2.val

theorem Deep.nil {m : Memory} {c : Layout} {ws : List Int} {base bottom halt : Nat} {s : Registers}
    (h : c.deep = []) : Deep m c ws base bottom halt s := by
  intro _ _ _ _ _ listed
  rw [h] at listed
  cases listed

/-- After `k` steps. -/
structure At (m : Casm.Memory) (c : Layout) (rise base bottom halt saved k : Nat) (s : Registers) : Prop where
  /-- In the code in a known frame, or returned from the entry frame. -/
  pc : (∃ o ∈ c.starts, s.pc = base + o ∧ Frame m c base bottom s.fp ∧
      bottom ≤ s.fp ∧ s.fp ≤ s.ap) ∨ (s.pc = halt ∧ s.fp = (Felt.ofNat' saved).val)
  /-- `ap` grew by a bounded amount. -/
  ap : bottom ≤ s.ap ∧ s.ap ≤ bottom + k * rise

variable {m : Memory} {c : Layout} {ws : List Int} {base bottom halt saved : Nat}

private theorem listed (ok : c.check ws = true) {o : Nat} (h : o ∈ c.starts) :
    ∃ i, instrAt ws o = some i ∧ o < ws.length ∧ Determined i ∧ c.reads i o = true ∧
      c.next ws i o = true := by
  have h := List.all_eq_true.mp ok o h
  unfold Layout.ok at h
  split at h
  · cases h
  · rename_i i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨i, hi, ?_, h.1.1, h.1.2, h.2⟩
    obtain ⟨w, hw, -⟩ := Option.bind_eq_some_iff.mp hi
    exact (List.getElem?_eq_some_iff.mp hw).1

private theorem goes_iff {x : Int} (h : c.goes x = true) : 0 ≤ x ∧ x.toNat ∈ c.starts := by
  simpa [Layout.goes] using h

private theorem word_at (load : Loaded m.lower base ws) {o : Nat} {i : Instruction}
    (hi : instrAt ws o = some i) : decode (m (Felt.ofNat' (base + o))).val = some i := by
  obtain ⟨w, hw, dec⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have := Option.some.inj (load o lt)
  rwa [this]

private theorem conditions (load : Loaded m.lower base ws) (ok : c.check ws = true) {s : Registers}
    {o : Nat} (mem : o ∈ c.starts) (pc : s.pc = base + o) (ap : c.low ≤ s.ap) (fp : c.low ≤ s.fp)
    (deep : ∀ i, o ∈ c.deep → instrAt ws o = some i → i.op1Addr = .op0 →
      0 ≤ ((m.at ((State.of s).base i.op0Register) i.off1).val : Int) + i.off2.val)
    (near : c.plain ws = true ∨ s.ap < 2 ^ 29 ∧ s.fp < 2 ^ 29) :
    ∃ i, decode (m (State.of s).pc).val = some i ∧ Determined i ∧ Above m i s ∧ Near i s := by
  obtain ⟨i, hi, -, det, reads, -⟩ := listed ok mem
  refine ⟨i, by simpa only [State.of, pc] using word_at load hi, det, ?_, ?_⟩
  case refine_2 =>
    rcases near with stone | low
    · have := List.all_eq_true.mp stone o mem
      simp only [hi, Option.all_some, beq_iff_eq] at this
      exact fun h => (h this).elim
    · exact .of_lt low.1 low.2
  have base_le : ∀ r, c.low ≤ s.base r := by intro r; cases r <;> assumption
  simp only [Layout.reads, Layout.near, Bool.and_eq_true, decide_eq_true_eq] at reads
  obtain ⟨⟨h0, h1⟩, h2⟩ := reads
  have b0 := base_le i.dstRegister
  have b1 := base_le i.op0Register
  refine ⟨by omega, by omega, ?_⟩
  split at h2 <;> rename_i e <;> simp only [e]
  · have := of_decide_eq_true h2; omega
  · have := of_decide_eq_true h2; omega
  · have := of_decide_eq_true h2; omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h2
    rcases h2 with h2 | h2
    · omega
    · exact deep i h2 hi e

private theorem small : (2 : Nat) ^ 101 < PRIME := by rw [PRIME_eq]; decide

private theorem address {a : Nat} (h : a < 2 ^ 101) : (Felt.ofNat' a).val = a := by
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h small)]

-- The value of an immediate in a step.
private theorem immediate_val (load : Loaded m.lower base ws) {i : Instruction} {s : Registers}
    {o a : Nat} {v : Int} (pc : s.pc = base + o) (h : immediate ws i o = some v) {x y : Felt}
    (at1 : op1Address i s x = some a) (val : m.lower a = some y) : y = Felt.ofInt v := by
  unfold immediate at h
  split at h
  · rename_i e
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
    have cell := load (o + 1) lt
    simp only [op1Address, op1AddressOf, e.1, e.2, pc] at at1
    rw [addr_eq (by omega)] at at1
    cases at1
    rw [show ((base + o : Nat) + (1 : Int)).toNat = base + (o + 1) by omega, cell] at val
    rw [← eq]
    exact (Option.some.inj val).symm
  · cases h

private theorem target {o : Nat} {v : Int} (pos : 0 ≤ (o : Int) + v)
    (lt : base + ((o : Int) + v).toNat < 2 ^ 63) (code : base + o < 2 ^ 63) :
    (base + o + (Felt.ofInt v).val) % PRIME = base + ((o : Int) + v).toNat := by
  rw [Felt.val_ofInt]
  simp only [PRIME_eq]
  omega

/-- One step of `Casm.Step` keeps the invariant. -/
private theorem keep (load : Loaded m.lower base ws) (ok : c.check ws = true)
    (place : Placed c ws.length base bottom halt) (frame : Saved m.lower bottom saved halt)
    {k : Nat} (short : k * c.rise ws ≤ 2 ^ 96) {s t : Registers}
    (inv : At m.lower c (c.rise ws) base bottom halt saved k s)
    (inside : s.pc ≠ halt) (st : Casm.Step m.lower s t) :
    At m.lower c (c.rise ws) base bottom halt saved (k + 1) t := by
  have big := small
  obtain ⟨here | here, aplo, aphi⟩ := inv
  case inr => exact (inside here.1).elim
  obtain ⟨o, mem, pc, fr, fplo, fphi⟩ := here
  obtain ⟨i, hi, lt, -, -, next⟩ := listed ok mem
  have most := Layout.le_rise mem hi
  have cap := Layout.rise_le (c := c) (ws := ws)
  have more : (k + 1) * c.rise ws = k * c.rise ws + c.rise ws := Nat.succ_mul _ _
  have code := place.code
  have bound := place.frame
  have lands : ∀ x ∈ c.starts, base + x < 2 ^ 63 := by
    intro x hx
    obtain ⟨_, _, lt', _⟩ := listed ok hx
    omega
  have fetched : ∀ {w j}, m.lower s.pc = some w → decode w.val = some j → j = i := by
    intro w j hw dec
    cases (Option.some.inj hw : m (Felt.ofNat' s.pc) = w)
    rw [pc] at dec
    exact Option.some.inj (dec.symm.trans (word_at load hi))
  by_cases ret : i.opcode = .ret
  · -- Back to the caller, whose registers are in the frame.
    simp only [Layout.next, ret, beq_iff_eq] at next
    have word : Loaded m.lower s.pc retInstr.words := by
      intro j hj
      have j0 : j = 0 := by have : retInstr.words.length = 1 := rfl; omega
      subst j0
      obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp (next.trans (List.getElem?_eq_getElem hj))
      rw [← eq, pc]
      exact load o lt
    have two : 2 ≤ s.fp := Nat.le_trans place.two fplo
    cases fr with
    | entry =>
      obtain ⟨r, f, hr, hf, tpc, tap, tfp⟩ := Instr.sem_of_step (ins := retInstr) rfl word st
      simp only [CellRef.read, CellRef.addr, Registers.base] at hr hf
      rw [addr_eq (by omega), Option.bind_some,
        show ((s.fp : Int) + -1).toNat = s.fp - 1 by omega, frame.2] at hr
      rw [addr_eq (by omega), Option.bind_some,
        show ((s.fp : Int) + -2).toNat = s.fp - 2 by omega, frame.1] at hf
      cases hr
      cases hf
      refine ⟨.inr ⟨by rw [tpc, address (by have := place.halt; omega)], tfp⟩, ?_⟩
      have : t.ap = s.ap := tap
      omega
    | @call old _ r up above le hr cells =>
      obtain ⟨tpc, tfp, tap⟩ := ret_step word st two cells.1 cells.2 (by omega)
        (by have := lands r hr; omega)
      exact ⟨.inl ⟨r, hr, tpc, tfp ▸ up, by omega, by omega⟩, by omega⟩
  cases st with
  | @mk w j op dstA op0A op1A fetch dec _ dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts
      hpc hap hfp =>
  cases fetched fetch dec
  have go : ∀ v, immediate ws i o = some v → c.goes (o + v) = true →
      ∃ x ∈ c.starts, (s.pc + op.op1.val) % PRIME = base + x := by
    intro v hv h
    obtain ⟨pos, hx⟩ := goes_iff h
    refine ⟨_, hx, ?_⟩
    rw [immediate_val load pc hv op1Addr op1Val, pc]
    exact target pos (lands _ hx) (by omega)
  have jump : c.jumps ws i o = true → i.opcodeExtension = .stone ∧
      ∃ x ∈ c.starts, (s.pc + op.op1.val) % PRIME = base + x := by
    intro h
    simp only [Layout.jumps, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
    obtain ⟨stone, v, hv, h⟩ := h
    exact ⟨stone, go v hv h⟩
  have on : c.goes (o + i.size) = true → ∃ x ∈ c.starts, s.pc + i.size = base + x := by
    intro h
    exact ⟨_, (goes_iff h).2, by omega⟩
  by_cases call : i.opcode = .call
  · -- A new frame, whose saved words the instruction asserts.
    simp only [Layout.next, call, Bool.and_eq_true, beq_iff_eq] at next
    obtain ⟨⟨⟨⟨⟨⟨⟨rel, res⟩, jumps⟩, back⟩, dr⟩, d0⟩, pr⟩, d1⟩ := next
    obtain ⟨stone, x, hx, tpc⟩ := jump jumps
    obtain ⟨y, hy, ret'⟩ := on back
    have add2 : i.apUpdate = .add2 := (encode_decode dec).2.2.mpr call
    simp only [Layout.growth, add2] at most
    simp only [vmRes, stone, computeRes, res] at resDef
    simp only [nextPc, rel, resDef, Option.some.injEq] at hpc
    simp only [nextAp, add2, Option.some.injEq] at hap
    simp only [nextFp, call] at hfp
    simp only [opcodeHolds, call] at asserts
    simp only [dr, d0, Registers.base] at dstAddr
    simp only [pr, d1, Registers.base] at op0Addr
    rw [addr_eq (by omega)] at dstAddr op0Addr
    cases dstAddr
    cases op0Addr
    refine ⟨.inl ⟨x, hx, hpc.symm.trans tpc, .call (old := s.fp) (r := y) fr fplo (by omega) hy
      ⟨?_, ?_⟩, by omega, by omega⟩, by omega⟩
    · rw [show t.fp - 2 = ((s.ap : Int) + 0).toNat by omega, dstVal, asserts.1]
    · rw [show t.fp - 1 = ((s.ap : Int) + 1).toNat by omega, op0Val, asserts.2, ret']
  · -- The same frame.
    have same : t.fp = s.fp := by
      rw [← hfp]; unfold nextFp; cases h : i.opcode <;> simp_all
    have next : Layout.grows ws i o = true ∧ (match i.pcUpdate with
        | .regular => c.goes (o + i.size)
        | .jump => false
        | .jumpRel => i.res == .op1 && c.jumps ws i o
        | .jnz => c.goes (o + i.size) && c.jumps ws i o) = true := by
      unfold Layout.next at next
      cases h : i.opcode <;> simp_all
    obtain ⟨grow, next⟩ := next
    have ap : s.ap ≤ t.ap ∧ t.ap ≤ s.ap + c.rise ws := by
      unfold Layout.growth at most
      unfold Layout.grows at grow
      split at grow <;> rename_i e
      · simp only [nextAp, e, Option.some.injEq] at hap most; omega
      · simp only [nextAp, e, Option.some.injEq] at hap most; omega
      · simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at grow
        obtain ⟨⟨stone, res⟩, v, hv, v0, v1⟩ := grow
        simp only [vmRes, stone, computeRes, res] at resDef
        simp only [nextAp, e, resDef, Option.some.injEq,
          immediate_val load pc hv op1Addr op1Val] at hap
        rw [Felt.val_ofInt_of_nonneg v0 (by omega), Nat.mod_eq_of_lt (by omega)] at hap
        simp only [e, hv, Option.getD_some] at most
        omega
      · cases grow
    have to : ∃ x ∈ c.starts, t.pc = base + x := by
      split at next <;> rename_i e
      · simp only [nextPc, e, Option.some.injEq] at hpc
        exact hpc ▸ on next
      · cases next
      · simp only [Bool.and_eq_true, beq_iff_eq] at next
        obtain ⟨stone, h⟩ := jump next.2
        simp only [vmRes, stone, computeRes, next.1] at resDef
        simp only [nextPc, e, resDef, Option.some.injEq] at hpc
        exact hpc ▸ h
      · simp only [Bool.and_eq_true] at next
        simp only [nextPc, e, Option.some.injEq] at hpc
        split at hpc
        · exact hpc ▸ on next.1
        · exact hpc ▸ (jump next.2).2
    obtain ⟨x, hx, tpc⟩ := to
    exact ⟨.inl ⟨x, hx, tpc, same ▸ fr, by omega, by omega⟩, by omega⟩

/-- **Every allowed run of checked code is a run of `Casm.Step`.** Take any field memory with the code
and the saved words of the entry frame, and any run of at most `2^64` transitions from an instruction in
`starts` up to the first arrival at the return address, or a part of one. If the code has extended
instructions, `Fits` bounds its length further. Then `Casm.Step` has the same run, every state before the
end is `Within` the code, and the last registers are below `PRIME`. -/
theorem Layout.covers (ok : c.check ws = true) (place : Placed c ws.length base bottom halt)
    (load : Loaded m.lower base ws) (frame : Saved m.lower bottom saved halt) {o : Nat}
    (start : o ∈ c.starts) (deep : Deep m c ws base bottom halt ⟨base + o, bottom, bottom⟩)
    {n : Nat} (short : n ≤ 2 ^ 64) (fits : c.Fits ws bottom n) {t : State}
    (run : RunS m (fun x => x.pc ≠ Felt.ofNat' halt) n (.of ⟨base + o, bottom, bottom⟩) t) :
    Casm.RunS m.lower (Within ws.length base bottom halt) n ⟨base + o, bottom, bottom⟩ t.regs ∧
      ((t.pc ≠ Felt.ofNat' halt ∧ InRange base ws.length t.regs.pc) ∨
        (t.regs.pc = halt ∧ t.regs.fp = (Felt.ofNat' saved).val)) := by
  have big := small
  have ends := place.halt
  have code := place.code
  have bound := place.frame
  have low := place.low
  have cap := Layout.rise_le (c := c) (ws := ws)
  have grown : ∀ {k}, k ≤ n → k * c.rise ws ≤ n * c.rise ws ∧ k * c.rise ws ≤ 2 ^ 96 :=
    fun le => ⟨Nat.mul_le_mul_right _ le,
      Nat.le_trans (Nat.mul_le_mul (Nat.le_trans le short) cap) (by decide)⟩
  -- What the invariant says about one state.
  have within : ∀ {k s}, k ≤ n → At m.lower c (c.rise ws) base bottom halt saved k s → s.pc ≠ halt →
      Within ws.length base bottom halt s := by
    intro k s le inv ne
    have := (grown le).2
    obtain ⟨here | here, lo, hi⟩ := inv
    · obtain ⟨x, hx, pc, -, h1, h2⟩ := here
      obtain ⟨_, _, lt, _⟩ := listed ok hx
      exact ⟨ne, ⟨by omega, by omega⟩, ⟨lo, by omega⟩, ⟨h1, by omega⟩⟩
    · exact (ne here.1).elim
  have pc_lt : ∀ {k s}, At m.lower c (c.rise ws) base bottom halt saved k s → s.pc < 2 ^ 63 := by
    intro k s inv
    rcases inv.pc with ⟨x, hx, pc, -⟩ | ⟨pc, -⟩
    · obtain ⟨_, _, lt, _⟩ := listed ok hx
      omega
    · omega
  let Inv (k : Nat) (s : Registers) : Prop := k ≤ n ∧ At m.lower c (c.rise ws) base bottom halt saved k s ∧
    Casm.RunS m.lower (Within ws.length base bottom halt) k ⟨base + o, bottom, bottom⟩ s
  obtain ⟨u, steps, rfl, -, last, -⟩ := run.to_casm (N := n) (Inv := Inv)
    (inside := Within ws.length base bottom halt)
    (fun {k s} inv out => within inv.1 inv.2.1 fun e => out (by simp only [State.of, e]))
    (by
      rintro k ⟨pc, ap, fp⟩ ⟨le, inv, past⟩ inside
      have at_ := inv.pc.resolve_right fun h => inside.running h.1
      obtain ⟨x, hx, rfl, -⟩ := at_
      exact conditions load ok hx rfl (Nat.le_trans low inside.ap.1) (Nat.le_trans low inside.fp.1)
        (fun i d hi e => deep k x i ap fp d hi e past) (fits.imp id fun low => by
          have := (grown le).1
          obtain ⟨-, hi⟩ := inv.ap
          obtain ⟨_, _, _, _, _, h⟩ | h := inv.pc
          · simp only at h hi ⊢; omega
          · exact (inside.running h.1).elim))
    (by
      rintro k s t lt ⟨-, inv, past⟩ inside st
      exact ⟨lt, keep load ok place frame (grown (Nat.le_of_lt lt)).2 inv inside.running st,
        past.append (.step inside st (.done t))⟩)
    (k := 0) (s := ⟨base + o, bottom, bottom⟩) (by omega) rfl
    ⟨by omega, ⟨.inl ⟨o, start, rfl, .entry, Nat.le_refl _, Nat.le_refl _⟩,
      Nat.le_refl _, by simp only; omega⟩, .done _⟩
  have pc := pc_lt last
  have far : (0 + n) * c.rise ws ≤ 2 ^ 96 := (grown (by omega)).2
  have fp : u.fp < PRIME := by
    have := last.ap
    rcases last.pc with ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩
    · omega
    · rw [h]; exact Fin.isLt _
  have same : (State.of u).regs = u := by
    have := last.ap
    cases u
    simp only [State.regs, State.of, Felt.val_ofNat'] at *
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt fp]
  rw [same]
  refine ⟨steps, ?_⟩
  rcases last.pc with ⟨x, hx, pc, -⟩ | h
  · obtain ⟨_, _, lt, _⟩ := listed ok hx
    refine .inl ⟨fun h => ?_, by simp only [InRange]; omega⟩
    have := congrArg Fin.val h
    simp only [State.of] at this
    rw [address (by omega), address (by omega)] at this
    have := place.outside
    omega
  · exact .inr h

/-- **A trace that ends outside the code went back to the caller first.** Take any trace that enters the
code in such a frame, for example the whole run of a caller. It has a first arrival at the return
address, with the saved `fp`, and `covers` applies to the part before it. -/
theorem Layout.returns (ok : c.check ws = true) (place : Placed c ws.length base bottom halt)
    (load : Loaded m.lower base ws) (frame : Saved m.lower bottom saved halt) {o : Nat}
    (start : o ∈ c.starts) (deep : Deep m c ws base bottom halt ⟨base + o, bottom, bottom⟩)
    {P : State → Prop} {n : Nat} (short : n ≤ 2 ^ 64) (fits : c.Fits ws bottom n) {u : State}
    (trace : RunS m P n (.of ⟨base + o, bottom, bottom⟩) u)
    (out : ¬ InRange base ws.length u.pc.val) :
    ∃ k t, k ≤ n ∧ t.pc = Felt.ofNat' halt ∧ t.fp = Felt.ofNat' saved ∧
      RunS m (fun x => x.pc ≠ Felt.ofNat' halt) k (.of ⟨base + o, bottom, bottom⟩) t ∧
      RunS m P (n - k) t u := by
  rcases trace.meets (Felt.ofNat' halt) with ⟨k, t, le, pc, first, rest⟩ | ⟨-, all⟩
  · refine ⟨k, t, le, pc, ?_, first, rest⟩
    rcases (c.covers ok place load frame start deep (Nat.le_trans le short) (fits.mono le) first).2 with h | h
    · exact (h.1 pc).elim
    · exact Fin.ext h.2
  · rcases (c.covers ok place load frame start deep short fits all).2 with h | h
    · exact (out h.2).elim
    · refine ⟨n, u, Nat.le_refl _, ?_, Fin.ext h.2, all, Nat.sub_self n ▸ .done u⟩
      have := place.halt
      have big := small
      exact Fin.ext ((show u.pc.val = halt from h.1).trans (address (by omega)).symm)

end HairyCairoSpec.Air
