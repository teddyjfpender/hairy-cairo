import HairyCairoSpec.Casm.Access
import HairyCairoSpec.Refine.Dynamic
import HairyCairoSpec.Refine.Glue

/-!
# Control flow of forward code

For code without calls and without backward jumps, a table lookup decides where every accepted
run can go. `forward` follows both sides of each branch from an entry and checks that all paths
end in the listed `ret` words, that `ap` stays within a fixed distance of `fp`, and that every
operand lies in the frame or behind a listed pointer. The theorems hold for every memory that
contains the code: no hint, range check or honest prover is assumed.

This covers one function without loops. Programs with calls, loops, jump tables or helper calls
are refused here and need the whole-program argument of chapter 21.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- What the check may assume about one function, in words from its load address and in cells
from `fp`. All entries are proposals: a wrong one makes the check fail. -/
structure Bounds where
  /-- Size of the instructions. Constants may follow them. -/
  size : Nat
  /-- Offsets of the `ret` words. -/
  rets : List Nat
  /-- Cells below `fp` that operands may use. -/
  low : Nat
  /-- `ap - fp` never exceeds this, and no operand reaches it. -/
  room : Nat
  /-- Allowed uses `[[fp + a] + k]` of a pointer. -/
  pointers : List (Int × Int)

/-- The instruction at an offset. -/
def instrAt (ws : List Int) (o : Nat) : Option Instruction :=
  ws[o]?.bind fun w => decode (Felt.ofInt w).val

/-- A nonnegative immediate after the instruction at an offset. -/
def immediateAt (ws : List Int) (i : Instruction) (o : Nat) : Option Nat :=
  if i.op1Addr = .imm ∧ i.off2.val = 1 then
    ws[o + 1]?.bind fun w => if 0 ≤ w then some w.toNat else none
  else none

/-- Whether an operand cell, relative to `fp`, lies in the frame window. -/
def Bounds.inFrame (b : Bounds) (d : Nat) (r : Register) (off : Int) : Bool :=
  let x := (match r with | .ap => (d : Int) | .fp => 0) + off
  decide (-(b.low : Int) ≤ x ∧ x < b.room)

/-- All cells that an instruction reads are code, frame cells or listed pointer uses. -/
def Bounds.reads (b : Bounds) (ws : List Int) (i : Instruction) (o d : Nat) : Bool :=
  b.inFrame d i.dstRegister i.off0.val && b.inFrame d i.op0Register i.off1.val &&
    match i.op1Addr with
    | .imm => i.off2.val == 1 && decide (o + 1 < ws.length)
    | .ap => b.inFrame d .ap i.off2.val
    | .fp => b.inFrame d .fp i.off2.val
    | .op0 => i.op0Register == .fp && b.pointers.contains (i.off1.val, i.off2.val)

/-- The change of `ap - fp`, if it is static. -/
def apAfter (ws : List Int) (i : Instruction) (o d : Nat) : Option Nat :=
  match i.apUpdate with
  | .regular => some d
  | .add1 => some (d + 1)
  | .add2 => none
  | .add => if i.res = .op1 then (immediateAt ws i o).map (d + ·) else none

/-- Both successors of a conditional jump, and the only one of every other instruction. -/
def offsetsAfter (ws : List Int) (i : Instruction) (o : Nat) : Option (List Nat) :=
  match i.pcUpdate with
  | .regular => some [o + i.size]
  | .jump => none
  | .jumpRel => if i.res = .op1 then (immediateAt ws i o).map fun v => [o + v] else none
  | .jnz => (immediateAt ws i o).map fun v => [o + i.size, o + v]

/-- Every path from offset `o` with `ap = fp + d` reaches a listed `ret` within `n` steps, that
`ret` included. -/
def forward (b : Bounds) (ws : List Int) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, o, d => decide (o < b.size ∧ d ≤ b.room) &&
    match instrAt ws o with
    | none => false
    | some i => i.opcodeExtension == .stone && b.reads ws i o d &&
      if ws[o]? = retInstr.words[0]? then b.rets.contains o
      else !b.rets.contains o && (i.opcode == .nop || i.opcode == .assertEq) &&
        match apAfter ws i o d, offsetsAfter ws i o with
        | some d', some os => os.all fun o' => forward b ws n o' d'
        | _, _ => false

/-- Before the return: in the code, and not at a listed `ret` in the entry frame. -/
def Bounds.Inside (b : Bounds) (base fp : Nat) (x : Registers) : Prop :=
  InRange base b.size x.pc ∧ ¬ (x.pc - base ∈ b.rets ∧ x.fp = fp)

variable {b : Bounds} {ws : List Int} {mem : Memory} {base fp : Nat}

theorem forward_here {n o d : Nat} (h : forward b ws n o d = true) :
    ∃ k, n = k + 1 ∧ o < b.size ∧ d ≤ b.room := by
  cases n with
  | zero => cases h
  | succ k =>
    simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k, rfl, h.1⟩

private theorem fetched (load : Loaded mem base ws) {o : Nat} {w : Felt} {i : Instruction}
    (fetch : mem (base + o) = some w) (dec : decode w.val = some i) (lt : o < ws.length) :
    instrAt ws o = some i := by
  have := load o lt
  rw [fetch] at this
  cases this
  simp [instrAt, lt, dec]

private theorem immediate (load : Loaded mem base ws) {i : Instruction} {s : Registers} {o v : Nat}
    (pc : s.pc = base + o) (h : immediateAt ws i o = some v) {x y : Felt} {a : Nat}
    (at1 : op1Address i s x = some a) (val : mem a = some y) (small : v < PRIME) : y.val = v := by
  unfold immediateAt at h
  split at h
  · rename_i c
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.mp h
    split at hv
    · rename_i pos
      cases hv
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hw
      have cell := load (o + 1) lt
      simp only [op1Address, op1AddressOf, c.1, c.2, addr] at at1
      split at at1
      · omega
      · cases at1
        rw [show ((s.pc : Int) + 1).toNat = base + (o + 1) by omega, cell] at val
        cases val
        rw [eq, Felt.val_ofInt_of_nonneg pos (by omega)]
    · cases hv
  · cases h

/-- One instruction of checked code leads to a checked state, whatever memory holds. -/
theorem forward_step (load : Loaded mem base ws) (long : b.size ≤ ws.length)
    (code : base + ws.length < PRIME) (frame : fp + b.room < PRIME) {n o d : Nat} {t : Registers}
    (h : forward b ws (n + 1) o d = true) (more : ws[o]? ≠ retInstr.words[0]?)
    (st : Step mem ⟨base + o, fp + d, fp⟩ t) :
    ∃ o' d', t = ⟨base + o', fp + d', fp⟩ ∧ forward b ws n o' d' = true := by
  simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨lt, -⟩, h⟩ := h
  cases st with
  | @mk w i op _ _ _ fetch dec _ _ _ _ _ op1Addr op1Val resDef _ pc ap hfp =>
  rw [fetched load fetch dec (by omega)] at h
  simp only [more, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨stone, -⟩, ⟨⟨-, plain⟩, h⟩⟩ := h
  split at h
  case h_2 => cases h
  rename_i d' os hd ho
  have fp' : t.fp = fp := by
    rw [← hfp]
    rcases plain with e | e <;> simp [nextFp, e]
  have good : ∀ o' ∈ os, forward b ws n o' d' = true := List.all_eq_true.mp h
  have some_os : ∃ o', o' ∈ os := by
    unfold offsetsAfter at ho
    split at ho
    · cases ho; exact ⟨_, List.mem_cons_self⟩
    · cases ho
    · split at ho
      · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp ho
        exact ⟨_, List.mem_cons_self⟩
      · cases ho
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp ho
      exact ⟨_, List.mem_cons_self⟩
  have dsmall : d' ≤ b.room := by
    obtain ⟨o', m⟩ := some_os
    obtain ⟨_, _, _, le⟩ := forward_here (good o' m)
    exact le
  have ap' : t.ap = fp + d' := by
    unfold apAfter at hd
    split at hd <;> rename_i e
    · cases hd; simp only [nextAp, e, Option.some.injEq] at ap; exact ap.symm
    · cases hd; simp only [nextAp, e, Option.some.injEq] at ap; omega
    · cases hd
    · split at hd
      · rename_i r
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hd
        have val := immediate load rfl hv op1Addr op1Val (by omega)
        simp only [vmRes, stone, r, computeRes] at resDef
        simp only [nextAp, e, resDef, Option.some.injEq, val] at ap
        rw [← ap, Nat.mod_eq_of_lt (by omega)]
        omega
      · cases hd
  have jump : ∀ v, immediateAt ws i o = some v → o + v ∈ os →
      (base + o + op.op1.val) % PRIME = base + (o + v) := by
    intro v hv m
    obtain ⟨_, _, lt', _⟩ := forward_here (good _ m)
    rw [immediate load rfl hv op1Addr op1Val (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have finish : ∀ o' ∈ os, t.pc = base + o' →
      ∃ o' d', t = ⟨base + o', fp + d', fp⟩ ∧ forward b ws n o' d' = true := by
    intro o' m e
    refine ⟨o', d', ?_, good o' m⟩
    cases t
    simp only at e ap' fp'
    rw [e, ap', fp']
  unfold offsetsAfter at ho
  split at ho <;> rename_i e
  · cases ho
    simp only [nextPc, e, Option.some.injEq] at pc
    exact finish _ List.mem_cons_self (by omega)
  · cases ho
  · split at ho
    · rename_i r
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ho
      simp only [vmRes, stone, r, computeRes] at resDef
      simp only [nextPc, e, resDef, Option.some.injEq] at pc
      exact finish _ List.mem_cons_self (pc.symm.trans (jump v hv List.mem_cons_self))
    · cases ho
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ho
    simp only [nextPc, e, Option.some.injEq] at pc
    split at pc
    · exact finish _ List.mem_cons_self (by omega)
    · exact finish _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (pc.symm.trans (jump v hv (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Being inside means not being at a `ret`. -/
theorem forward_inside {n o d : Nat} (h : forward b ws n o d = true) :
    b.Inside base fp ⟨base + o, fp + d, fp⟩ ↔ ws[o]? ≠ retInstr.words[0]? := by
  obtain ⟨k, rfl, lt, -⟩ := forward_here h
  have mem_iff : o ∈ b.rets ↔ ws[o]? = retInstr.words[0]? := by
    simp only [forward, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · cases h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      split at h
      · rename_i e; exact ⟨fun _ => e, fun _ => by simpa using h⟩
      · rename_i e
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at h
        exact ⟨fun m => (h.1.1 m).elim, fun x => (e x).elim⟩
  simp only [Bounds.Inside, InRange, Nat.add_sub_cancel_left, and_true]
  exact ⟨fun x => fun e => x.2 (mem_iff.mpr e), fun x => ⟨⟨by omega, by omega⟩, fun m => x (mem_iff.mp m)⟩⟩

/-- Every prefix of every run stays in checked states, and it is shorter than the bound. -/
theorem forward_run (load : Loaded mem base ws) (long : b.size ≤ ws.length)
    (code : base + ws.length < PRIME) (frame : fp + b.room < PRIME) {k : Nat} {s u : Registers}
    (run : RunS mem (b.Inside base fp) k s u) : ∀ {n o d : Nat}, s = ⟨base + o, fp + d, fp⟩ →
      forward b ws n o d = true →
      ∃ m o' d', n = m + k ∧ u = ⟨base + o', fp + d', fp⟩ ∧ forward b ws m o' d' = true := by
  induction run with
  | done s => exact fun {n o d} e h => ⟨n, o, d, rfl, e, h⟩
  | step inside st _ ih =>
    intro n o d e h
    subst e
    obtain ⟨m, rfl, -⟩ := forward_here h
    obtain ⟨o', d', e', h'⟩ := forward_step load long code frame h ((forward_inside h).mp inside) st
    obtain ⟨m', o'', d'', rfl, e'', h''⟩ := ih e' h'
    exact ⟨m', o'', d'', by omega, e'', h''⟩

/-- **Every run of checked code that ends outside it left through a listed `ret` in the entry
frame.** This holds for every memory that contains the code. The run up to the `ret` is shorter
than the bound `n`, and `ap` is unchanged by the `ret`. -/
theorem forward_leaves (load : Loaded mem base ws) (long : b.size ≤ ws.length)
    (code : base + ws.length < PRIME) (frame : fp + b.room < PRIME) {n o d k : Nat}
    {Q : Registers → Prop} {u : Registers} (h : forward b ws n o d = true)
    (run : RunS mem Q k ⟨base + o, fp + d, fp⟩ u) (out : ¬ InRange base b.size u.pc) :
    ∃ j o' d', j < n ∧ j ≤ k ∧ o' ∈ b.rets ∧ d' ≤ b.room ∧ ws[o']? = retInstr.words[0]? ∧
      RunS mem (b.Inside base fp) j ⟨base + o, fp + d, fp⟩ ⟨base + o', fp + d', fp⟩ ∧
      RunS mem Q (k - j) ⟨base + o', fp + d', fp⟩ u := by
  obtain ⟨j, w, le, head, tail, last⟩ := run.split (b.Inside base fp)
  have head := head.mono fun _ x => x.1
  obtain ⟨m, o', d', rfl, rfl, h'⟩ := forward_run load long code frame head rfl h
  have stop : ¬ b.Inside base fp ⟨base + o', fp + d', fp⟩ := by
    rcases last with x | ⟨rfl, -⟩
    · exact x
    · exact fun x => out x.1
  have ret := Classical.byContradiction fun x => stop ((forward_inside h').mpr x)
  obtain ⟨i, rfl, lt, room⟩ := forward_here h'
  have listed : o' ∈ b.rets := Classical.byContradiction fun x =>
    stop ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left lt _⟩, by simpa using x⟩
  exact ⟨j, o', d', by omega, le, listed, room, ret, head, tail⟩

/-! ## What checked code can read -/

/-- A step reads only what it accesses, so hiding other cells keeps it. Hash steps are left
out, because they read buffers. -/
theorem Step.hide {S : Nat → Bool} {s t : Registers} (h : Step mem s t)
    (stone : ∀ w i, mem s.pc = some w → decode w.val = some i → i.opcodeExtension = .stone)
    (away : ∀ c, Accesses mem s c → S c = false) : Step (mem.hide S) s t := by
  have keep : ∀ {c v}, Accesses mem s c → mem c = some v → mem.hide S c = some v := by
    intro c v acc e
    simp [Memory.hide, away c acc, e]
  cases h with
  | mk fetch dec ext dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts pc ap fp =>
    refine .mk (keep .fetch fetch) dec ?_ dstAddr op0Addr (keep (.dst fetch dec dstAddr) dstVal)
      (keep (.op0 fetch dec op0Addr) op0Val) op1Addr
      (keep (.op1 fetch dec op0Addr op0Val op1Addr) op1Val) resDef asserts pc ap fp
    simp [extensionHolds, stone _ _ fetch dec]

private theorem inFrame_cell {d c : Nat} {r : Register} {off : Int} (low : b.low ≤ fp)
    (ok : b.inFrame d r off = true)
    (at1 : addr (Registers.base ⟨base, fp + d, fp⟩ r) off = some c) :
    fp ≤ c + b.low ∧ c < fp + b.room := by
  simp only [Bounds.inFrame, decide_eq_true_eq] at ok
  unfold addr at at1
  simp only at at1
  split at at1
  · cases at1
  · cases at1
    cases r <;> simp only [Registers.base] at * <;> omega

/-- The cells that checked code reads: its own words, its frame window, and listed uses of
pointers in the frame. -/
theorem forward_reads (load : Loaded mem base ws) (long : b.size ≤ ws.length) (low : b.low ≤ fp)
    {n o d c : Nat} (h : forward b ws n o d = true)
    (acc : Accesses mem ⟨base + o, fp + d, fp⟩ c) :
    (base ≤ c ∧ c < base + ws.length) ∨ (fp ≤ c + b.low ∧ c < fp + b.room) ∨
      ∃ p ∈ b.pointers, ∃ a y, addr fp p.1 = some a ∧ mem a = some y ∧ addr y.val p.2 = some c := by
  obtain ⟨k, rfl, lt, -⟩ := forward_here h
  simp only [forward, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  have decoded : ∀ {w i}, mem (base + o) = some w → decode w.val = some i →
      b.reads ws i o d = true := by
    intro w i hw hi
    rw [fetched load hw hi (by omega)] at h
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  cases acc with
  | fetch => exact .inl ⟨by simp, by simp only; omega⟩
  | dst hw hi hd =>
    have r := decoded hw hi
    simp only [Bounds.reads, Bool.and_eq_true] at r
    exact .inr (.inl (inFrame_cell low r.1.1 hd))
  | op0 hw hi ha =>
    have r := decoded hw hi
    simp only [Bounds.reads, Bool.and_eq_true] at r
    exact .inr (.inl (inFrame_cell low r.1.2 ha))
  | @op1 w i a _ y hw hi ha hy hb =>
    have r := decoded hw hi
    simp only [Bounds.reads, Bool.and_eq_true] at r
    obtain ⟨-, r⟩ := r
    unfold op1Address op1AddressOf at hb
    split at r <;> rename_i e <;> simp only [e] at hb
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at r
      rw [r.1] at hb
      unfold addr at hb
      simp only at hb
      split at hb
      · cases hb
      · cases hb; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl (inFrame_cell (base := base) (r := .ap) low r hb))
    · exact .inr (.inl (inFrame_cell (base := base) (d := d) (r := .fp) low r hb))
    · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at r
      rw [r.1] at ha
      exact .inr (.inr ⟨_, r.2, a, y, ha, hy, hb⟩)

/-- Checked code runs the same way when other cells change. -/
theorem forward_patch {mem' : Memory} (S : Nat → Bool) (load : Loaded mem base ws)
    (long : b.size ≤ ws.length) (code : base + ws.length < PRIME) (frame : fp + b.room < PRIME)
    (low : b.low ≤ fp) (same : (mem.hide S).Le mem')
    (away : ∀ c, S c = true → ¬ (base ≤ c ∧ c < base + ws.length) ∧
      ¬ (fp ≤ c + b.low ∧ c < fp + b.room))
    (ptrs : ∀ p ∈ b.pointers, ∀ a y c, addr fp p.1 = some a → mem a = some y →
      addr y.val p.2 = some c → S c = false) {k : Nat} {s u : Registers}
    (run : RunS mem (b.Inside base fp) k s u) {n o d : Nat} (e : s = ⟨base + o, fp + d, fp⟩)
    (h : forward b ws n o d = true) :
    RunS mem' (b.Inside base fp) k s u ∧ ∀ t, Step mem u t → Step mem' u t := by
  have move : ∀ {n o d t}, forward b ws n o d = true → Step mem ⟨base + o, fp + d, fp⟩ t →
      Step mem' ⟨base + o, fp + d, fp⟩ t := by
    intro n o d t h st
    refine (Step.hide st ?_ ?_).mono same
    · intro w i hw hi
      obtain ⟨k, rfl, lt, -⟩ := forward_here h
      simp only [forward, Bool.and_eq_true, fetched load hw hi (by omega), beq_iff_eq] at h
      exact h.2.1.1
    · intro c acc
      cases hc : S c with
      | false => rfl
      | true =>
        rcases forward_reads load long low h acc with x | x | ⟨p, m, a, y, ha, hy, hc'⟩
        · exact ((away c hc).1 x).elim
        · exact ((away c hc).2 x).elim
        · exact hc.symm.trans (ptrs p m a y c ha hy hc')
  induction run generalizing n o d with
  | done s => subst e; exact ⟨.done _, fun t st => move h st⟩
  | step inside st rest ih =>
    subst e
    obtain ⟨m, rfl, -⟩ := forward_here h
    obtain ⟨o', d', e', h'⟩ := forward_step load long code frame h ((forward_inside h).mp inside) st
    obtain ⟨tail, last⟩ := ih e' h'
    exact ⟨.step inside (move h st) tail, last⟩

end HairyCairoSpec.EndToEnd
