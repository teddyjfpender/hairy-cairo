import HairyCairoSpec.Casm.SegmentedRun
import HairyCairoSpec.EndToEnd.Direct

/-!
# Accepted runs of checked code are runs of typed cells

`Casm.Segmented` says what a machine with segments and typed cells asks of a step beyond `Casm.Step`.
This file derives all of it, for **every** accepted run of one function, from a check of its code.

`kinds` follows both sides of each branch, as `forward` does, and settles for each cell of the frame
whether it holds a number, a range-check pointer or a saved word of the frame. A prover may put any
numbers in memory. The typed memory of `Accepts.typed` is built from the flat one afterwards, and no
honest prover is assumed.

Like `forward` it covers one function without calls and loops. The only premise beyond those of
`Accepts` is `Above`: address 0 belongs to no segment. `Realizable.above` shows why.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Casm.Segmented

/-! ## The check -/

/-- What a cell of the frame holds. -/
inductive Kind where
  /-- A number. -/
  | number
  /-- The received range-check pointer, moved by this many cells. -/
  | cursor (c : Nat)
  /-- The saved `fp` of the caller. -/
  | caller
  /-- The return address. -/
  | back
  deriving DecidableEq, Repr

/-- The settled cells, by their distance from `fp`. -/
abbrev Kinds := List (Int × Kind)

/-- Settle one cell. A cell that is settled otherwise makes the check fail. -/
def Kinds.settle (g : Kinds) (x : Int) (k : Kind) : Option Kinds :=
  match g.lookup x with
  | none => some ((x, k) :: g)
  | some k' => if k' = k then some g else none

/-- The distance of an operand from `fp`. -/
def distance (d : Nat) (r : Register) (off : Offset) : Int :=
  (match r with | .ap => (d : Int) | .fp => 0) + off.val

/-- What an instruction settles. Only an assertion settles anything. A pointer may be copied, moved by a
nonnegative immediate, or read at a cell below `width`. -/
def kindsAfter (ws : List Int) (width : Nat) (i : Instruction) (o d : Nat) (g : Kinds) : Option Kinds :=
  let x := distance d i.dstRegister i.off0
  let y := distance d i.op0Register i.off1
  let copy (z : Int) : Option Kinds :=
    let k := ((g.lookup z).or (g.lookup x)).getD .number
    (g.settle z k).bind (·.settle x k)
  let numbers (z : Option Int) : Option Kinds :=
    (g.settle x .number).bind fun g => (g.settle y .number).bind fun g =>
      match z with
      | some z => g.settle z .number
      | none => some g
  if i.opcode ≠ .assertEq then some g else
  match i.res, i.op1Addr with
  | .op1, .imm => g.settle x .number
  | .op1, .ap => copy (distance d .ap i.off2)
  | .op1, .fp => copy (distance d .fp i.off2)
  | .op1, .op0 =>
    match g.lookup y with
    | some (.cursor c) =>
      if 0 ≤ i.off2.val ∧ (c : Int) + i.off2.val < width then g.settle x .number else none
    | _ => none
  | .add, .imm =>
    match g.lookup y, immediateAt ws i o with
    | some (.cursor c), some v => if c + v < 2 ^ 32 then g.settle x (.cursor (c + v)) else none
    | _, _ => numbers none
  | .mul, .imm => numbers none
  | .add, .ap | .mul, .ap => numbers (some (distance d .ap i.off2))
  | .add, .fp | .mul, .fp => numbers (some (distance d .fp i.off2))
  | _, _ => none

/-- A pointer to a range-check cell stays small. -/
def Kind.fits : Kind → Bool
  | .cursor c => decide (c < 2 ^ 32)
  | _ => true

/-- Every path from offset `o` with `ap = fp + d` keeps its cells apart. -/
def kinds (ws : List Int) (width : Nat) : Nat → Nat → Nat → Kinds → Bool
  | 0, _, _, _ => false
  | n + 1, o, d, g =>
    match instrAt ws o with
    | none => false
    | some i => i.dedicated && g.all (·.2.fits) && (decide (ws[o]? = retInstr.words[0]?) ||
      match kindsAfter ws width i o d g, apAfter ws i o d, offsetsAfter ws i o with
      | some g', some d', some os => os.all fun o' => kinds ws width n o' d' g'
      | _, _, _ => false)

/-- The cells that the caller has settled: both saved words and the range-check pointers. -/
def entryKinds (args : List Arg) : Kinds :=
  (-1, .back) :: (-2, .caller) :: (List.range args.length).filterMap fun j : Nat =>
    if args[j]? = some Arg.rangeCheck then some ((j : Int) - args.length - 2, .cursor 0) else none

/-- **The check of one function.** The code passes `forward`, its cells pass `kinds`, and the window of
`f` holds the frame of the caller. -/
def sorted (f : Bounds) (width : Nat) (ws : List Int) (args : List Arg) (fuel o : Nat) : Bool :=
  decide (args.length + 2 ≤ f.low ∧ f.low ≤ ws.length + args.length + 2 ∧ width ≤ 2 ^ 32) &&
    forward f ws fuel o 0 && kinds ws width fuel o 0 (entryKinds args)

/-! ## The typed memory -/

/-- Address 0 belongs to no segment, so none of these four is 0. -/
structure Above (l : Placement) : Prop where
  /-- The code. -/
  base : 0 < l.base
  /-- The frame of the caller. -/
  saved : 0 < l.saved
  /-- The return address. -/
  halt : 0 < l.halt

/-- The code is segment 0, the stack segment 1, the range-check cells segment 2, and the caller's code
segment 3. The stack segment starts at address 1, so its address range contains the code. The proof may choose
this, but a loader that puts segments one after the other does not. -/
def bases (l : Placement) : Bases := fun s =>
  if s = 0 then l.base else if s = 2 then l.cursor else if s = 3 then l.halt else 1

/-- A typed cell of this kind. -/
def Kind.cell (l : Placement) : Kind → Felt → Cell
  | .number, v => .number v
  | .cursor c, _ => .pointer ⟨2, c⟩
  | .caller, _ => .pointer ⟨1, l.saved - 1⟩
  | .back, _ => .pointer ⟨3, 0⟩

/-- The typed memory: the code, the window of the frame and the first `width` range-check cells. -/
def typedMemory (l : Placement) (size : Nat) (f : Bounds) (width : Nat) (g : Kinds) (mem : Memory) :
    Store := fun p =>
  if p.segment = 0 then
    if p.offset < size then (mem (l.base + p.offset)).map .number else none
  else if p.segment = 1 then
    let x : Int := 1 + (p.offset : Int) - l.fp
    if -(f.low : Int) ≤ x ∧ x < f.room then
      (mem (1 + p.offset)).map (((g.lookup x).getD .number).cell l) else none
  else if p.segment = 2 then
    if p.offset < width then (mem (l.cursor + p.offset)).map .number else none
  else none

/-- A state in the entry frame. -/
def at_ (l : Placement) (o d : Nat) : State := ⟨⟨0, o⟩, l.fp + d - 1, l.fp - 1⟩

/-- Settled cells hold what their kind says. -/
def Holds (l : Placement) (f : Bounds) (mem : Memory) (g : Kinds) : Prop :=
  ∀ x k, g.lookup x = some k → (-(f.low : Int) ≤ x ∧ x < f.room) ∧
    ∃ v, mem ((l.fp : Int) + x).toNat = some v ∧ (k.cell l v).flat (bases l) = v

/-- No settled cell changes. -/
def Grows (g g' : Kinds) : Prop := ∀ x k, g.lookup x = some k → g'.lookup x = some k

theorem Grows.refl (g : Kinds) : Grows g g := fun _ _ h => h

theorem Grows.trans {a b c : Kinds} (h : Grows a b) (g : Grows b c) : Grows a c :=
  fun x k e => g x k (h x k e)

theorem settle_spec {g g' : Kinds} {x : Int} {k : Kind} (h : g.settle x k = some g') :
    Grows g g' ∧ g'.lookup x = some k ∧
      ∀ y k', g'.lookup y = some k' → g.lookup y = some k' ∨ (y = x ∧ k' = k) := by
  unfold Kinds.settle at h
  split at h
  · rename_i free
    cases h
    refine ⟨fun y k' e => ?_, by simp, fun y k' e => ?_⟩
    · rw [List.lookup_cons]
      split
      · rename_i eq; rw [beq_iff_eq.mp eq, free] at e; cases e
      · exact e
    · rw [List.lookup_cons] at e
      split at e
      · rename_i eq; cases e; exact .inr ⟨beq_iff_eq.mp eq, rfl⟩
      · exact .inl e
  · rename_i k' found
    split at h
    · rename_i eq
      cases h
      exact ⟨.refl _, eq ▸ found, fun _ _ e => .inl e⟩
    · cases h

theorem Holds.settle {l : Placement} {f : Bounds} {mem : Memory} {g g' : Kinds} {x : Int} {k : Kind}
    (hold : Holds l f mem g) (h : g.settle x k = some g') (window : -(f.low : Int) ≤ x ∧ x < f.room)
    {v : Felt} (cell : mem ((l.fp : Int) + x).toNat = some v) (flat : (k.cell l v).flat (bases l) = v) :
    Holds l f mem g' := by
  intro y k' e
  rcases (settle_spec h).2.2 y k' e with old | ⟨rfl, rfl⟩
  · exact hold y k' old
  · exact ⟨window, v, cell, flat⟩

/-! ## One instruction -/

section Step

variable {l : Placement} {f : Bounds} {ws : List Int} {width : Nat} {mem : Memory} {g g' : Kinds}

/-- A cell of the frame in the typed memory. -/
theorem frame_cell (low : f.low < l.fp) {o d A : Nat} {r : Register} {off : Offset} {v : Felt}
    (window : f.inFrame d r off.val = true)
    (address : addr (Registers.base ⟨l.base + o, l.fp + d, l.fp⟩ r) off.val = some A)
    (value : mem A = some v) :
    (typedMemory l ws.length f width g mem).at ((at_ l o d).base r) off.val =
        some (((g.lookup (distance d r off)).getD .number).cell l v) ∧
      (-(f.low : Int) ≤ distance d r off ∧ distance d r off < f.room) ∧
      mem ((l.fp : Int) + distance d r off).toNat = some v := by
  have win : -(f.low : Int) ≤ distance d r off ∧ distance d r off < f.room := by
    cases r <;> exact of_decide_eq_true window
  have eq : A = ((l.fp : Int) + distance d r off).toNat := by
    unfold addr at address
    simp only at address
    split at address
    · cases address
    · cases address
      cases r <;> simp only [Registers.base, distance] <;> congr 1 <;> omega
  refine ⟨?_, win, eq ▸ value⟩
  obtain ⟨j, hj⟩ : ∃ j : Nat, (l.fp : Int) + distance d r off = 1 + j :=
    ⟨((l.fp : Int) + distance d r off - 1).toNat, by omega⟩
  have move : ((at_ l o d).base r).move off.val = some ⟨1, j⟩ := by
    have : (((at_ l o d).base r).offset : Int) + off.val = j := by
      cases r <;> simp only [at_, State.base, distance] at hj ⊢ <;> omega
    have seg : ((at_ l o d).base r).segment = 1 := by cases r <;> rfl
    unfold Pointer.move
    rw [ite_eq_left (by omega), this, seg]
    rfl
  have x : (1 : Int) + j - l.fp = distance d r off := by omega
  have a : 1 + j = A := by omega
  simp only [Store.at, move, Option.bind_some, typedMemory, x, win, and_self, a, value]
  rfl

/-- A cell of the code. -/
theorem code_cell {p : Nat} (lt : p < ws.length) (load : Loaded mem l.base ws) :
    typedMemory l ws.length f width g mem ⟨0, p⟩ = some (.number (Felt.ofInt ws[p])) := by
  simp [typedMemory, lt, load p lt]

private theorem need_ok {b : Bool} {c : Clause} (h : b = true) : need b c = [] := need_nil.mpr h

private theorem next_width {o' d' : Nat} (small : l.fp + f.room < 2 ^ 63) (code : ws.length < 2 ^ 63)
    (dle' : d' ≤ f.room) (olt : o' < ws.length) :
    (at_ l o' d').pc.Small ∧ (at_ l o' d').ap < 2 ^ 64 ∧ (at_ l o' d').fp < 2 ^ 64 := by
  simp only [at_, Pointer.Small]
  omega

-- Jumps and `ap +=` with an immediate.
private theorem plain_clauses {m : Store} {i : Instruction} {o d o' d' : Nat} {x y b : Cell}
    (stone : i.opcodeExtension = .stone) (nop : i.opcode = .nop) (shape : i.dedicated = true)
    (notJump : i.pcUpdate ≠ .jump) (number : b.kind = none)
    (width : (at_ l o' d').pc.Small ∧ (at_ l o' d').ap < 2 ^ 64 ∧ (at_ l o' d').fp < 2 ^ 64) :
    operandClauses m i (at_ l o d) (at_ l o' d') x y b = [] := by
  have same : (at_ l o' d').pc.segment = (at_ l o d).pc.segment ∧ (at_ l o' d').fp = (at_ l o d).fp := ⟨rfl, rfl⟩
  simp only [Instruction.dedicated, stone, nop] at shape
  cases pc : i.pcUpdate <;> cases ap : i.apUpdate <;>
    simp only [pc, ap, Bool.and_eq_true, beq_iff_eq, ne_eq, not_true_eq_false, reduceCtorEq, and_false,
      false_and, Bool.or_eq_true, or_self] at shape notJump
  all_goals
    simp [operandClauses, stone, nop, pc, ap, same, need, number, resultKind, shape]
    exact width

-- An assertion whose sides have one kind.
private theorem assert_clauses {m : Store} {i : Instruction} {o d o' d' : Nat} {x y b : Cell}
    (stone : i.opcodeExtension = .stone) (eq : i.opcode = .assertEq) (shape : i.dedicated = true)
    (kinds : resultKind i.res y.kind b.kind = some x.kind)
    (width : (at_ l o' d').pc.Small ∧ (at_ l o' d').ap < 2 ^ 64 ∧ (at_ l o' d').fp < 2 ^ 64) :
    operandClauses m i (at_ l o d) (at_ l o' d') x y b = [] := by
  have same : (at_ l o' d').pc.segment = (at_ l o d).pc.segment ∧ (at_ l o' d').fp = (at_ l o d).fp := ⟨rfl, rfl⟩
  simp only [Instruction.dedicated, stone, eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at shape
  have ap : i.apUpdate ≠ .add := by rcases shape.2.1.2 with h | h <;> simp [h]
  simp [operandClauses, stone, eq, shape.2.1.1, same, need, kinds, ap]
  exact width

/-- `g'` settles what instruction `j` with operands `c` needs, and the third cell exists. -/
private def Settled (l : Placement) (f : Bounds) (ws : List Int) (width : Nat) (mem : Memory)
    (o d : Nat) (j : Instruction) (c : Casm.Operands) (g g' : Kinds) : Prop :=
  Holds l f mem g' ∧ Grows g g' ∧ ∀ g'', Grows g' g'' → ∃ p b,
    (at_ l o d).source (((g''.lookup (distance d j.op0Register j.off1)).getD .number).cell l c.op0)
      j.op1Addr = some p ∧
    (typedMemory l ws.length f width g'' mem).at p j.off2.val = some b ∧
    resultKind j.res (((g''.lookup (distance d j.op0Register j.off1)).getD .number).cell l c.op0).kind
      b.kind = some (((g''.lookup (distance d j.dstRegister j.off0)).getD .number).cell l c.dst).kind

/-- **One instruction of checked code is a step of typed cells**, in every typed memory that keeps what
the instruction settles. -/
theorem typed_step (load : Loaded mem l.base ws) (total : ∀ a, (mem a).isSome) (low : f.low < l.fp)
    (small : l.fp + f.room < 2 ^ 63) (code : ws.length < 2 ^ 63)
    {i : Instruction} {o d o' d' : Nat} {os : List Nat} (at1 : instrAt ws o = some i) (lt : o < ws.length)
    (stone : i.opcodeExtension = .stone) (shape : i.dedicated = true)
    (plain : i.opcode = .nop ∨ i.opcode = .assertEq) (reads : f.reads ws i o d = true)
    (hold : Holds l f mem g) (after : kindsAfter ws width i o d g = some g')
    (ap : apAfter ws i o d = some d') (pc : offsetsAfter ws i o = some os)
    (dle' : d' ≤ f.room) (olt : o' < ws.length)
    (st : Casm.Step mem ⟨l.base + o, l.fp + d, l.fp⟩ ⟨l.base + o', l.fp + d', l.fp⟩) :
    Holds l f mem g' ∧ Grows g g' ∧ ∀ g'', Grows g' g'' →
      Typed (· == .stone) (typedMemory l ws.length f width g'' mem) (at_ l o d) (at_ l o' d') := by
  have next := next_width (l := l) (f := f) small code dle' olt
  cases st with
  | @mk w j c dA aA bA fetch dec _ dAt aAt dV aV bAt bV res eqs _ _ _ =>
  have word : some w = some (Felt.ofInt ws[o]) := fetch.symm.trans (load o lt)
  cases word
  have same : j = i := by
    simp only [instrAt, List.getElem?_eq_getElem lt, Option.bind_some] at at1
    exact Option.some.inj (dec.symm.trans at1)
  subst same
  simp only [Bounds.reads, Bool.and_eq_true] at reads
  obtain ⟨⟨inD, inA⟩, inB⟩ := reads
  -- The cells of both frame operands, for any settled kinds.
  have cellD := fun g => frame_cell (ws := ws) (width := width) (g := g) low (o := o) inD dAt dV
  have cellA := fun g => frame_cell (ws := ws) (width := width) (g := g) low (o := o) inA aAt aV
  have on : (j.opcodeExtension == .stone) = true := beq_iff_eq.mpr stone
  have build : ∀ {g'' p b}, (at_ l o d).source
        (((g''.lookup (distance d j.op0Register j.off1)).getD .number).cell l c.op0) j.op1Addr = some p →
      (typedMemory l ws.length f width g'' mem).at p j.off2.val = some b →
      operandClauses (typedMemory l ws.length f width g'' mem) j (at_ l o d) (at_ l o' d')
        (((g''.lookup (distance d j.dstRegister j.off0)).getD .number).cell l c.dst)
        (((g''.lookup (distance d j.op0Register j.off1)).getD .number).cell l c.op0) b = [] →
      Typed (· == .stone) (typedMemory l ws.length f width g'' mem) (at_ l o d) (at_ l o' d') :=
    fun hp hb h => typed_iff.mpr ⟨_, j, _, _, _, _, code_cell lt load, dec, shape, on, (cellD _).1,
      (cellA _).1, hp, hb, h⟩
  -- An immediate is a number in the code.
  have immediate : j.op1Addr = .imm → c.op1 = Felt.ofInt (ws[o + 1]?.getD 0) ∧ ∀ g'' a,
      (at_ l o d).source a j.op1Addr = some ⟨0, o⟩ ∧
      (typedMemory l ws.length f width g'' mem).at ⟨0, o⟩ j.off2.val = some (.number c.op1) := by
    intro imm
    simp only [imm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at inB
    obtain ⟨one, lt1⟩ := inB
    have val : c.op1 = Felt.ofInt ws[o + 1] := by
      simp only [op1Address, op1AddressOf, imm, one] at bAt
      rw [addr_eq (by omega)] at bAt
      cases bAt
      rw [show ((l.base + o : Nat) + (1 : Int)).toNat = l.base + (o + 1) by omega, load _ lt1] at bV
      exact (Option.some.inj bV).symm
    refine ⟨by simp [lt1, val], fun g'' a => ⟨by rw [imm]; rfl, ?_⟩⟩
    rw [one, val, ← code_cell (f := f) (width := width) (g := g'') lt1 load]
    simp [Store.at, Pointer.move, show (0 : Int) ≤ (o : Int) + 1 by omega]
  rcases plain with nop | eq
  · -- Jumps and `ap +=`. The static successors ask for an immediate.
    have imm : j.op1Addr = .imm ∧ j.pcUpdate ≠ .jump := by
      have sh := shape
      simp only [Instruction.dedicated, stone, nop] at sh
      have of_some : ∀ {v}, immediateAt ws j o = some v → j.op1Addr = .imm := by
        intro v h
        unfold immediateAt at h
        split at h
        · rename_i c; exact c.1
        · cases h
      cases k : j.pcUpdate <;> simp only [k, Bool.and_eq_true, beq_iff_eq] at sh
      · refine ⟨?_, nofun⟩
        simp only [apAfter, sh.2.1.1.1.2, sh.2.1.1.1.1, ite_true] at ap
        obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.mp ap
        exact of_some hv
      · simp [offsetsAfter, k] at pc
      · refine ⟨?_, nofun⟩
        simp only [offsetsAfter, k, sh.2.1.1.1.1, ite_true] at pc
        obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.mp pc
        exact of_some hv
      · exact ⟨sh.2.1.2, nofun⟩
    simp only [kindsAfter, nop, ne_eq, reduceCtorEq, not_false_eq_true, ite_true, Option.some.injEq] at after
    subst after
    refine ⟨hold, .refl _, fun g'' _ => ?_⟩
    have cells := (immediate imm.1).2 g''
    exact build (cells _).1 (cells (.number 0)).2 (plain_clauses stone nop shape imm.2 rfl next)
  · -- Assertions. The third cell of the frame, if there is one.
    have cellB := fun g (r : Register) (h : j.op1Addr = r.toOp1Addr) =>
      frame_cell (ws := ws) (width := width) (g := g) (r := r) (off := j.off2) low (o := o)
        (by cases r <;> simpa [h, Register.toOp1Addr] using inB)
        (by cases r <;> simpa [op1Address, op1AddressOf, h, Register.toOp1Addr, Registers.base] using bAt) bV
    have dst : computeRes j.res c.op0 c.op1 = some c.dst := by
      simp only [opcodeHolds, eq] at eqs
      simpa only [vmRes, stone, eqs] using res.symm
    obtain ⟨-, winD, memD⟩ := cellD g
    obtain ⟨-, winA, memA⟩ := cellA g
    -- It is enough to settle the cells, and to find the third one.
    suffices main : Settled l f ws width mem o d j c g g' by
      refine ⟨main.1, main.2.1, fun g'' more => ?_⟩
      obtain ⟨p, b, hp, hb, kinds⟩ := main.2.2 g'' more
      exact build hp hb (assert_clauses stone eq shape kinds next)
    -- Three numbers.
    have two : ∀ {g2}, ((g.settle (distance d j.dstRegister j.off0) .number).bind fun g =>
        g.settle (distance d j.op0Register j.off1) .number) = some g2 →
        Holds l f mem g2 ∧ Grows g g2 ∧ g2.lookup (distance d j.dstRegister j.off0) = some .number ∧
          g2.lookup (distance d j.op0Register j.off1) = some .number := by
      intro g2 h
      obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have s1 := settle_spec h1
      have s2 := settle_spec h2
      exact ⟨(hold.settle h1 winD memD rfl).settle h2 winA memA rfl, s1.1.trans s2.1,
        s2.1 _ _ s1.2.1, s2.2.1⟩
    have numbers_imm : j.op1Addr = .imm → (j.res = .add ∨ j.res = .mul) →
        ((g.settle (distance d j.dstRegister j.off0) .number).bind fun g =>
          (g.settle (distance d j.op0Register j.off1) .number).bind some) = some g' →
        Settled l f ws width mem o d j c g g' :=
      fun imm kind h => by
        obtain ⟨hold', more, hx, hy⟩ := two (by simpa using h)
        refine ⟨hold', more, fun g'' grow => ?_⟩
        refine ⟨_, _, ((immediate imm).2 g'' _).1, ((immediate imm).2 g'' (.number 0)).2, ?_⟩
        rw [grow _ _ hx, grow _ _ hy]
        rcases kind with e | e <;> rw [e] <;> rfl
    have numbers_cell : ∀ r : Register, j.op1Addr = r.toOp1Addr → (j.res = .add ∨ j.res = .mul) →
        ((g.settle (distance d j.dstRegister j.off0) .number).bind fun g =>
          (g.settle (distance d j.op0Register j.off1) .number).bind fun g =>
            g.settle (distance d r j.off2) .number) = some g' →
        Settled l f ws width mem o d j c g g' :=
      fun r cell kind h => by
        obtain ⟨g1, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨g2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hold', more, hx, hy⟩ := two (g2 := g2) (by simp [h1, h2])
        have s3 := settle_spec h3
        obtain ⟨-, winB, memB⟩ := cellB g r cell
        refine ⟨hold'.settle h3 winB memB rfl, more.trans s3.1, fun g'' grow => ?_⟩
        refine ⟨(at_ l o d).base r, _, by rw [cell]; cases r <;> rfl, (cellB g'' r cell).1, ?_⟩
        rw [grow _ _ (s3.1 _ _ hx), grow _ _ (s3.1 _ _ hy), grow _ _ s3.2.1]
        rcases kind with e | e <;> rw [e] <;> rfl
    have copies : ∀ r : Register, j.op1Addr = r.toOp1Addr → j.res = .op1 →
        ((g.settle (distance d r j.off2) (((g.lookup (distance d r j.off2)).or
          (g.lookup (distance d j.dstRegister j.off0))).getD .number)).bind fun g' =>
            g'.settle (distance d j.dstRegister j.off0) (((g.lookup (distance d r j.off2)).or
              (g.lookup (distance d j.dstRegister j.off0))).getD .number)) = some g' →
        Settled l f ws width mem o d j c g g' :=
      fun r cell kind h => by
        obtain ⟨-, winB, memB⟩ := cellB g r cell
        have same : c.op1 = c.dst := by rw [kind] at dst; exact Option.some.inj dst
        have flat : ((((g.lookup (distance d r j.off2)).or
            (g.lookup (distance d j.dstRegister j.off0))).getD .number).cell l c.dst).flat (bases l) = c.dst := by
          cases e : g.lookup (distance d r j.off2) with
          | some k =>
            obtain ⟨-, v, hv, eq⟩ := hold _ _ e
            rw [memB] at hv
            cases hv
            rw [same] at eq
            exact eq
          | none =>
            cases e' : g.lookup (distance d j.dstRegister j.off0) with
            | some k =>
              obtain ⟨-, v, hv, eq⟩ := hold _ _ e'
              rw [memD] at hv
              cases hv
              exact eq
            | none => rfl
        generalize ((g.lookup (distance d r j.off2)).or
            (g.lookup (distance d j.dstRegister j.off0))).getD .number = k at h flat
        obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        have s1 := settle_spec h1
        have s2 := settle_spec h2
        refine ⟨(hold.settle h1 winB memB (same ▸ flat)).settle h2 winD memD flat, s1.1.trans s2.1, fun g'' grow => ?_⟩
        refine ⟨(at_ l o d).base r, _, by rw [cell]; cases r <;> rfl, (cellB g'' r cell).1, ?_⟩
        rw [grow _ _ (s2.1 _ _ s1.2.1), grow _ _ s2.2.1, kind, same]
        rfl
    simp only [kindsAfter, eq, ne_eq, not_true_eq_false, ite_false] at after
    split at after <;> rename_i kind addr_
    · -- A constant.
      have s1 := settle_spec after
      refine ⟨hold.settle after winD memD rfl, s1.1, fun g'' grow => ?_⟩
      refine ⟨_, _, ((immediate addr_).2 g'' _).1, ((immediate addr_).2 g'' (.number 0)).2, ?_⟩
      rw [grow _ _ s1.2.1, kind]
      rfl
    · exact copies .ap addr_ kind after
    · exact copies .fp addr_ kind after
    · -- A range-check cell.
      split at after
      case h_2 => cases after
      rename_i n found
      split at after
      case isFalse => cases after
      rename_i inside
      have s1 := settle_spec after
      refine ⟨hold.settle after winD memD rfl, s1.1, fun g'' grow => ?_⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (total (l.cursor + (n + j.off2.val.toNat)))
      refine ⟨⟨2, n⟩, .number v, by rw [grow _ _ (s1.1 _ _ found), addr_]; rfl, ?_, ?_⟩
      · have move : (⟨2, n⟩ : Pointer).move j.off2.val = some ⟨2, n + j.off2.val.toNat⟩ := by
          unfold Pointer.move
          simp only
          rw [ite_eq_left (by omega)]
          congr 2
          omega
        simp only [Store.at, move, Option.bind_some, typedMemory]
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          ite_eq_left (by omega), hv]
        rfl
      · rw [grow _ _ s1.2.1, kind]
        rfl
    · -- A pointer or a number plus a constant.
      split at after
      case h_2 => exact numbers_imm addr_ (.inl kind) after
      rename_i n v found moved
      split at after
      case isFalse => cases after
      rename_i bound
      have s1 := settle_spec after
      have flat : ((Kind.cursor (n + v)).cell l c.dst).flat (bases l) = c.dst := by
        obtain ⟨-, u, hu, eq⟩ := hold _ _ found
        rw [memA] at hu
        cases hu
        have value : c.op1.val = v := by
          rw [((immediate addr_).1)]
          unfold immediateAt at moved
          split at moved
          case isFalse => cases moved
          obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.mp moved
          split at hv
          case isFalse => cases hv
          cases hv
          rw [hw, Option.getD_some, Felt.val_ofInt_of_nonneg (by assumption) (by rw [PRIME_eq]; omega)]
        rw [kind] at dst
        have dst : c.op0 + c.op1 = c.dst := Option.some.inj dst
        rw [← dst, ← eq]
        apply Fin.ext
        change (Felt.ofNat' (l.cursor + (n + v))).val = (Felt.ofNat' (l.cursor + n) + c.op1).val
        rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', value, Nat.mod_add_mod, Nat.add_assoc]
      refine ⟨hold.settle after winD memD flat, s1.1, fun g'' grow => ?_⟩
      refine ⟨_, _, ((immediate addr_).2 g'' _).1, ((immediate addr_).2 g'' (.number 0)).2, ?_⟩
      rw [grow _ _ s1.2.1, grow _ _ (s1.1 _ _ found), kind]
      rfl
    · exact numbers_imm addr_ (.inr kind) after
    · exact numbers_cell .ap addr_ (.inl kind) after
    · exact numbers_cell .ap addr_ (.inr kind) after
    · exact numbers_cell .fp addr_ (.inl kind) after
    · exact numbers_cell .fp addr_ (.inr kind) after
    · cases after

end Step

/-! ## Whole runs -/

section Run

variable {l : Placement} {f : Bounds} {ws : List Int} {width : Nat} {mem : Memory}

private theorem prime : (2 : Nat) ^ 65 < PRIME := by rw [PRIME_eq]; decide

private theorem kinds_here {n o d : Nat} {g : Kinds} (h : kinds ws width n o d g = true) :
    ∃ k i, n = k + 1 ∧ instrAt ws o = some i ∧ i.dedicated = true ∧ g.all (·.2.fits) = true ∧
      (ws[o]? ≠ retInstr.words[0]? → ∃ g' d' os, kindsAfter ws width i o d g = some g' ∧
        apAfter ws i o d = some d' ∧ offsetsAfter ws i o = some os ∧
        ∀ o' ∈ os, kinds ws width k o' d' g' = true) := by
  cases n with
  | zero => cases h
  | succ k =>
    unfold kinds at h
    split at h
    · cases h
    · rename_i i hi
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      refine ⟨k, i, rfl, hi, h.1.1, h.1.2, fun more => ?_⟩
      have h := h.2.resolve_left more
      split at h
      · rename_i g' d' os a b c
        exact ⟨g', d', os, a, b, c, List.all_eq_true.mp h⟩
      · cases h

private theorem at_flat (pos : 0 < l.fp) {o d : Nat} :
    (at_ l o d).flat (bases l) = ⟨l.base + o, l.fp + d, l.fp⟩ := by
  change (⟨l.base + o, 1 + (l.fp + d - 1), 1 + (l.fp - 1)⟩ : Registers) = _
  congr 1 <;> omega

-- A settled cell of the frame.
private theorem settled_cell {g : Kinds} {x : Int} {j a : Nat} {k : Kind} {v : Felt}
    (at_ : 1 + (j : Int) - l.fp = x) (eq : 1 + j = a) (window : -(f.low : Int) ≤ x ∧ x < f.room)
    (kind : g.lookup x = some k) (value : mem a = some v) :
    typedMemory l ws.length f width g mem ⟨1, j⟩ = some (k.cell l v) := by
  subst at_ eq
  simp only [typedMemory]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left window, kind, value]
  rfl

private theorem back_by {x k : Nat} (h : k ≤ x) (m : Store) :
    m.at ⟨1, x⟩ (-(k : Int)) = m ⟨1, x - k⟩ := by
  have : (⟨1, x⟩ : Pointer).move (-(k : Int)) = some ⟨1, x - k⟩ := by
    unfold Pointer.move
    rw [ite_eq_left (by simp only; omega)]
    congr 2
    simp only
    omega
  simp only [Store.at, this, Option.bind_some]

-- The last step: the only `ret` of the function.
private theorem last_step (above : Above l) (small : l.fp + f.room < 2 ^ 63) (three : 3 ≤ l.fp)
    (low : 2 ≤ f.low) (saved : l.saved < 2 ^ 63) (load : Loaded mem l.base ws) {o d : Nat} {g : Kinds}
    (lt : o < ws.length) (word : ws[o]? = retInstr.words[0]?) (dle : d ≤ f.room)
    (frame : mem (l.fp - 2) = some (Felt.ofNat' l.saved) ∧ mem (l.fp - 1) = some (Felt.ofNat' l.halt))
    (st : Casm.Step mem ⟨l.base + o, l.fp + d, l.fp⟩ ⟨l.halt, l.fp + d, l.saved⟩)
    (back : g.lookup (-1) = some .back) (caller : g.lookup (-2) = some .caller) :
    TypedRun (· == .stone) (bases l) (typedMemory l ws.length f width g mem) mem ⟨3, 0⟩ 1 (at_ l o d)
      ⟨⟨3, 0⟩, l.fp + d - 1, l.saved - 1⟩ := by
  have := above.saved
  have at1 : ws[o] = 2345108766317314046 := by
    rw [List.getElem?_eq_getElem lt] at word
    exact Option.some.inj word
  have code := code_cell (l := l) (f := f) (width := width) (mem := mem) (g := g) lt load
  have cell1 : (typedMemory l ws.length f width g mem).at ⟨1, l.fp - 1⟩ (-1) = some (.pointer ⟨3, 0⟩) :=
    (back_by (k := 1) (by omega) _).trans
      (settled_cell (by omega) (by omega) (by omega) back frame.2)
  have cell2 : (typedMemory l ws.length f width g mem).at ⟨1, l.fp - 1⟩ (-2) =
      some (.pointer ⟨1, l.saved - 1⟩) :=
    (back_by (k := 2) (by omega) _).trans
      (settled_cell (by omega) (by omega) (by omega) caller frame.1)
  refine .step (x := l.saved) (by simp [at_]) ?_ ?_ (.inr rfl) (.done rfl)
  case refine_2 =>
    have e1 : (⟨3, 0⟩ : Pointer).flat (bases l) = l.halt := by simp [Pointer.flat, bases]
    have e2 : bases l 1 + (l.fp + d - 1) = l.fp + d := by
      change 1 + _ = _
      omega
    rw [at_flat (by omega)]
    simp only [e1, e2]
    exact st
  refine typed_iff.mpr ⟨_, retInstr.repr.1, .pointer ⟨1, l.saved - 1⟩, .pointer ⟨3, 0⟩, .pointer ⟨3, 0⟩,
    ⟨1, l.fp - 1⟩, code, by rw [at1]; decide +kernel, by decide +kernel, by decide +kernel, cell2, cell1,
    rfl, cell1, ?_⟩
  have width : (⟨3, 0⟩ : Pointer).Small ∧ l.fp + d - 1 < 2 ^ 64 ∧ l.saved - 1 < 2 ^ 64 := by
    simp only [Pointer.Small]
    omega
  have ret : retInstr.repr.1.res = .op1 ∧ retInstr.repr.1.opcodeExtension = .stone ∧
      retInstr.repr.1.opcode = .ret ∧ retInstr.repr.1.pcUpdate = .jump ∧
      retInstr.repr.1.apUpdate = .regular := by decide +kernel
  have w := decide_eq_true width
  simp only [operandClauses, ret, w]
  simp [need, resultKind, Cell.kind, Cell.low]

-- The steps before it, in front of any typed run from there.
private theorem body (low : f.low < l.fp) (small : l.fp + f.room < 2 ^ 63) (code : ws.length < 2 ^ 63)
    (long : f.size ≤ ws.length) (start : l.base < 2 ^ 63) (load : Loaded mem l.base ws)
    (total : ∀ a, (mem a).isSome) {k : Nat} {s u : Registers}
    (run : RunS mem (f.Inside l.base l.fp) k s u) : ∀ {n o d : Nat} {g : Kinds},
      s = ⟨l.base + o, l.fp + d, l.fp⟩ → forward f ws n o d = true → kinds ws width n o d g = true →
      Holds l f mem g → ∃ o' d' g', u = ⟨l.base + o', l.fp + d', l.fp⟩ ∧ Holds l f mem g' ∧ Grows g g' ∧
        g'.all (·.2.fits) = true ∧ ∀ g'', Grows g' g'' → ∀ m v,
          TypedRun (· == .stone) (bases l) (typedMemory l ws.length f width g'' mem) mem ⟨3, 0⟩ m (at_ l o' d') v →
          TypedRun (· == .stone) (bases l) (typedMemory l ws.length f width g'' mem) mem ⟨3, 0⟩ (k + m) (at_ l o d) v := by
  have big := prime
  induction run with
  | done s =>
    intro n o d g e _ kd hold
    obtain ⟨_, _, _, _, _, fit, _⟩ := kinds_here kd
    exact ⟨o, d, g, e, hold, .refl _, fit, fun _ _ m v r => by rw [Nat.zero_add]; exact r⟩
  | step inside st _ ih =>
    intro n o d g e fw kd hold
    subst e
    obtain ⟨n, i, rfl, at1, shape, -, next⟩ := kinds_here kd
    have more := (forward_inside fw).mp inside
    obtain ⟨g1, d1, os, after, ap, pc, all⟩ := next more
    obtain ⟨i', os', o', d', at1', ap', pc', mem', rfl, fw'⟩ :=
      forward_next load long (by omega) (by omega) fw more st
    cases at1.symm.trans at1'
    cases ap.symm.trans ap'
    cases pc.symm.trans pc'
    obtain ⟨_, _, lt, _⟩ := forward_here fw
    obtain ⟨_, _, lt', dle'⟩ := forward_here fw'
    have parts : i.opcodeExtension = .stone ∧ f.reads ws i o d = true ∧
        (i.opcode = .nop ∨ i.opcode = .assertEq) := by
      simp only [forward, at1, more, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at fw
      exact ⟨fw.2.1.1, fw.2.1.2, fw.2.2.1.2⟩
    obtain ⟨hold1, grow1, step1⟩ := typed_step load total low small code at1 (by omega) parts.1 shape
      parts.2.2 parts.2.1 hold after ap pc dle' (by omega) st
    obtain ⟨o2, d2, g2, eq, hold2, grow2, fit, rest⟩ := ih rfl fw' (all _ mem') hold1
    refine ⟨o2, d2, g2, eq, hold2, grow1.trans grow2, fit, fun g'' grow m v r => ?_⟩
    rw [Nat.add_right_comm]
    have flat : Casm.Step mem ((at_ l o d).flat (bases l))
        ⟨(at_ l o' d1).pc.flat (bases l), bases l 1 + (at_ l o' d1).ap, l.fp⟩ := by
      have e : bases l 1 + (l.fp + d1 - 1) = l.fp + d1 := by
        change 1 + _ = _
        omega
      rw [at_flat (by omega)]
      simp only [at_, e]
      exact st
    refine .step (by simp [at_]) (step1 _ (grow2.trans grow)) flat (.inl ?_) (rest _ grow _ _ r)
    have lt : o < ws.length := by omega
    simp only [instrAt, List.getElem?_eq_getElem lt, Option.bind_some] at at1
    have cell := code_cell (l := l) (f := f) (width := width) (mem := mem) (g := g'') lt load
    unfold home
    simp only [at_, cell, at1]
    rcases parts.2.2 with e | e <;> simp [e]

private theorem lookup_mem {g : Kinds} {x : Int} {k : Kind} (h : g.lookup x = some k) : (x, k) ∈ g := by
  induction g with
  | nil => cases h
  | cons e g ih =>
    obtain ⟨y, k'⟩ := e
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq; cases h; rw [beq_iff_eq.mp eq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

-- The flat memory agrees with the typed one.
private theorem typed_covers {g : Kinds} (hold : Holds l f mem g) : Covers (bases l) (typedMemory l ws.length f width g mem) mem := by
  rintro ⟨seg, j⟩ c h
  simp only [typedMemory] at h
  split at h
  · rename_i z; subst z
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h; exact hv
    · cases h
  split at h
  · rename_i z; subst z
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      cases e : g.lookup (1 + (j : Int) - l.fp) with
      | none => exact hv
      | some k =>
        obtain ⟨-, w, hw, flat⟩ := hold _ _ e
        rw [show ((l.fp : Int) + (1 + (j : Int) - l.fp)).toNat = 1 + j by omega, hv] at hw
        cases hw
        change mem (1 + j) = some ((k.cell l v).flat (bases l))
        rw [flat, hv]
    · cases h
  split at h
  · rename_i z; subst z
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h; exact hv
    · cases h
  · cases h

-- Finitely many small cells.
private theorem typed_real {g : Kinds} (small : l.fp + f.room < 2 ^ 63) (code : ws.length < 2 ^ 63)
    (cap : width ≤ 2 ^ 32) (saved : l.saved < 2 ^ 63) (fit : g.all (·.2.fits) = true) :
    (typedMemory l ws.length f width g mem).Real := by
  refine ⟨(List.range (2 ^ 63)).flatMap fun j => [⟨0, j⟩, ⟨1, j⟩, ⟨2, j⟩], ?_⟩
  rintro ⟨seg, j⟩ c h
  have listed : ∀ z : Int, (z = 0 ∨ z = 1 ∨ z = 2) → j < 2 ^ 63 →
      (⟨z, j⟩ : Pointer) ∈ (List.range (2 ^ 63)).flatMap (fun j => [⟨0, j⟩, ⟨1, j⟩, ⟨2, j⟩]) ∧
        (⟨z, j⟩ : Pointer).Small := by
    intro z hz lt
    refine ⟨List.mem_flatMap.mpr ⟨j, List.mem_range.mpr lt, ?_⟩, ?_⟩
    · rcases hz with rfl | rfl | rfl <;> simp
    · simp only [Pointer.Small]; omega
  simp only [typedMemory] at h
  split at h
  · rename_i z; subst z
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨(listed 0 (by simp) (by omega)).1, (listed 0 (by simp) (by omega)).2, trivial⟩
    · cases h
  split at h
  · rename_i z; subst z
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨(listed 1 (by simp) (by omega)).1, (listed 1 (by simp) (by omega)).2, ?_⟩
      cases e : g.lookup (1 + (j : Int) - l.fp) with
      | none => trivial
      | some k =>
        have := List.all_eq_true.mp fit _ (lookup_mem e)
        cases k with
        | number => trivial
        | cursor c =>
          have := of_decide_eq_true this
          change Pointer.Small ⟨2, c⟩
          simp only [Pointer.Small]; omega
        | caller => change Pointer.Small ⟨1, l.saved - 1⟩; simp only [Pointer.Small]; omega
        | back => change Pointer.Small ⟨3, 0⟩; decide
    · cases h
  split at h
  · rename_i z; subst z
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨(listed 2 (by simp) (by omega)).1, (listed 2 (by simp) (by omega)).2, trivial⟩
    · cases h
  · cases h

-- Every cell lies between the start of the code and the end of the first `width` range-check cells.
private theorem typed_inside {args room : Nat} {g : Kinds} (legal : l.Legal ws.length args room)
    (low : f.low ≤ ws.length + args + 2) (fr : f.room ≤ room) {p : Pointer} {c : Cell}
    (h : typedMemory l ws.length f width g mem p = some c) :
    l.base ≤ p.flat (bases l) ∧ p.flat (bases l) < l.cursor + width := by
  obtain ⟨-, over, -, stack, -⟩ := legal
  obtain ⟨seg, j⟩ := p
  simp only [typedMemory] at h
  split at h
  · rename_i z; subst z
    split at h
    · simp only [Pointer.flat, bases, ite_true]; omega
    · cases h
  split at h
  · rename_i z; subst z
    split at h
    · change l.base ≤ 1 + j ∧ 1 + j < _; omega
    · cases h
  split at h
  · rename_i z; subst z
    split at h
    · change l.base ≤ l.cursor + j ∧ l.cursor + j < _; omega
    · cases h
  · cases h

/-- `Accepts.typed` with the names that its proof gives. No named cell lies below the code, or behind the
`width` range-check cells that the check allows. So a return address there is shared with no named cell. -/
theorem Accepts.names {I : Type} {e : Entry I} {b : Artifact} {i : I} {n fuel : Nat} {t : Registers}
    (acc : Accepts (direct e) b i l mem n t)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (above : Above l)
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i)
    (check : sorted f width b.words (e.args i) fuel (b.offset (e.index i)) = true) :
    ∃ β m target s u, Realizes (· == .stone) mem n (e.start b i l) t l.halt β m target s u ∧
      ∀ p c, m p = some c → l.base ≤ p.flat β ∧ p.flat β < l.cursor + width := by
  simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨args, low, cap⟩, fwd⟩, kd⟩ := check
  obtain ⟨code, over, outside, stack, hh, hs, hc⟩ := id legal
  have b0 := above.base
  have s0 := above.saved
  have frame := acc.frame
  have big := prime
  obtain ⟨k, o, d, le, -, listed, inside, dle, run, st, tail⟩ :=
    leaves legal long room fwd acc.code acc.frame acc.run (by
      have := acc.halted
      simp only [direct, InRange] at *
      omega)
  obtain ⟨rfl, rfl⟩ : n = k + 1 ∧ t = ⟨l.halt, l.fp + d, l.saved⟩ := by
    generalize hr : n - (k + 1) = r at tail
    cases tail with
    | done => exact ⟨by omega, rfl⟩
    | step more => exact (more rfl).elim
  -- What the caller has settled.
  have hold : Holds l f mem (entryKinds (e.args i)) := by
    intro x k h
    have h := lookup_mem h
    simp only [entryKinds, List.mem_cons, Prod.mk.injEq, List.mem_filterMap, List.mem_range] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, lt, h⟩
    · refine ⟨by omega, _, by rw [show ((l.fp : Int) + -1).toNat = l.fp - 1 by omega]; exact frame.2, ?_⟩
      rfl
    · refine ⟨by omega, _, by rw [show ((l.fp : Int) + -2).toNat = l.fp - 2 by omega]; exact frame.1, ?_⟩
      change Felt.ofNat' (1 + (l.saved - 1)) = _
      rw [show 1 + (l.saved - 1) = l.saved by omega]
    · split at h
      · rename_i arg
        cases h
        have len : (e.cells i l).length = (e.args i).length := List.length_map _
        have cell := acc.loaded _
          (by simp only [direct, List.append_assoc, List.mem_append]
              exact .inr (.inl (block_cell (len ▸ lt))))
        refine ⟨by omega, Felt.ofNat' l.cursor, ?_, rfl⟩
        rw [show ((l.fp : Int) + ((j : Int) - (e.args i).length - 2)).toNat =
          l.fp - 2 - (e.args i).length + j by omega]
        refine cell.trans (congrArg some ?_)
        rw [List.getElem?_eq_getElem lt] at arg
        simp only [Entry.cells, List.getElem_map, Option.some.inj arg, Arg.cell]
      · cases h
  obtain ⟨o', d', g, eq, hold', grow, fit, before⟩ :=
    body (f := f) (width := width) (by omega) (by omega) (by omega) long (by omega) acc.code acc.total run
      (d := 0) rfl fwd kd hold
  have eqs : o' = o ∧ d' = d := by simp only [Registers.mk.injEq] at eq; omega
  obtain ⟨rfl, rfl⟩ := eqs
  have word : b.words[o']? = retInstr.words[0]? := by
    obtain ⟨_, o2, d2, _, x, h⟩ := forward_run (d := 0) acc.code long (by omega) (by omega) run rfl fwd
    simp only [Registers.mk.injEq] at x
    obtain rfl : o' = o2 := by omega
    exact Classical.byContradiction fun no =>
      ((forward_inside (base := l.base) (fp := l.fp) h).mpr no).2 ⟨by simpa using listed, rfl⟩
  have last := last_step (f := f) (width := width) above (by omega) (by omega) (by omega) (by omega) acc.code
    (by omega) word dle frame st (grow _ _ rfl) (grow _ _ (by simp [entryKinds, List.lookup_cons]))
  have whole := before g (.refl _) _ _ last
  have saved1 := grow (-1) .back rfl
  have saved2 := grow (-2) .caller (by simp [entryKinds, List.lookup_cons])
  refine ⟨bases l, typedMemory l b.words.length f width g mem, ⟨3, 0⟩, at_ l (b.offset (e.index i)) 0,
    ⟨⟨3, 0⟩, l.fp + d' - 1, l.saved - 1⟩, ?_, fun _ _ => typed_inside legal (by omega) room⟩
  constructor
  · constructor
    · intro s
      have := above.halt
      unfold bases
      split
      · omega
      split
      · omega
      split <;> omega
    · intro s
      unfold bases
      split
      · omega
      split
      · omega
      split <;> omega
  · exact typed_real (by omega) (by omega) cap hs fit
  · exact typed_covers hold'
  · simp only [State.flat, Pointer.flat, at_, bases, Entry.start]
    simp only [ite_true, Registers.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩ <;> simp <;> omega
  · simp only [State.flat, Pointer.flat, bases]
    simp
    omega
  · simp [Pointer.flat, bases]
  · simp only [at_, Pointer.Small]
    have : b.offset (e.index i) < 2 ^ 63 := by
      obtain ⟨_, _, lt, _⟩ := forward_here fwd
      omega
    omega
  · exact settled_cell (by simp only [at_]; omega) (by simp only [at_]; omega) (by omega) saved1 frame.2
  · exact ⟨l.saved - 1,
      settled_cell (by simp only [at_]; omega) (by simp only [at_]; omega) (by omega) saved2 frame.1⟩
  · exact whole

/-- **Every accepted run of checked code is a run of typed cells**, with the same memory, registers and
number of steps. All premises are computed on the code, except `legal` and `above`, which speak about
where the loader puts it. Nothing is assumed about the prover. -/
theorem Accepts.typed {I : Type} {e : Entry I} {b : Artifact} {i : I} {n fuel : Nat} {t : Registers}
    (acc : Accepts (direct e) b i l mem n t)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (above : Above l)
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i)
    (check : sorted f width b.words (e.args i) fuel (b.offset (e.index i)) = true) :
    Realizable (· == .stone) mem n (e.start b i l) t l.halt :=
  let ⟨β, m, target, s, u, r, _⟩ := acc.names legal above long room check
  ⟨β, m, target, s, u, r⟩

-- `TypedRun.run`, with no arrival before the end.
private theorem first_arrival {on : OpcodeExtension → Bool} {β : Bases} {m : Store} {n base : Nat}
    {s u : State} {target : Pointer} (typed : TypedRun on β m mem target n s u) (placed : Placed β)
    (real : ∀ p c, m p = some c → c.Small) (cover : Covers β m mem) (fp64 : s.fp < 2 ^ 64)
    (framed : Framed m base s.fp) (back : m ⟨1, base - 1⟩ = some (.pointer target))
    (caller : ∃ c, m ⟨1, base - 2⟩ = some (.pointer ⟨1, c⟩))
    (apart : ∀ p c, m p = some c → p.flat β = target.flat β → p = target) :
    RunS mem (fun x => x.pc ≠ target.flat β) n (s.flat β) (u.flat β) := by
  induction typed with
  | done => exact .done _
  | @step n s t u x running one flat _ rest ih =>
    have inside : (s.flat β).pc ≠ target.flat β := fun h => by
      obtain ⟨_, _, _, _, _, _, code, -⟩ := typed_iff.mp one
      exact running (apart _ _ code h)
    have go : x = β 1 + t.fp → Casm.Step mem (s.flat β) (t.flat β) := fun h => by subst h; exact flat
    rcases framed_step one placed real cover fp64 flat framed back with ⟨-, eq, framed'⟩ | ⟨stop, last⟩
    · exact .step inside (go eq) (ih (typed_width one).2.2 framed')
    · cases rest with
      | step more => exact (more stop).elim
      | done => exact .step inside (go (last caller).2) (.done _)

/-- **The way back.** A run with names for its addresses is accepted, if every cell has a value, the memory
holds the public cells, the range rule holds, and no other named cell has the flat address of the return
address (`apart`). Chapter 23 gives such runs from cairo-vm-lean. -/
theorem Accepts.of_typed {I : Type} {e : Entry I} {b : Artifact} {i : I} {n : Nat} {t : Registers}
    {on : OpcodeExtension → Bool} {β : Bases} {m : Store} {target : Pointer} {s u : State}
    (r : Realizes on mem n (e.start b i l) t l.halt β m target s u)
    (apart : ∀ p c, m p = some c → p.flat β = l.halt → p = target) (total : ∀ a, (mem a).isSome)
    (cells : ∀ c ∈ (direct e).cells b i l, mem c.1 = some c.2)
    (rule : RangeRule mem (e.pointer i) (e.start b i l) t) : Accepts (direct e) b i l mem n t := by
  obtain ⟨-, stop⟩ := r.flat_run
  obtain ⟨_, fin⟩ := r.real
  have run := first_arrival r.run r.placed (fun p c h => (fin p c h).2.2) r.covers r.small.2.2 .base r.back
    r.caller (by rw [r.halt]; exact apart)
  rw [r.start, r.stop, r.halt] at run
  exact ⟨total, cells, run, stop, rule⟩

/-- **A certificate speaks about these runs too.** If `Correct` holds, then the result that such a run shows is a
settled behaviour of the source, at an allowed cost. `e.index i` must be a function of the artifact. -/
theorem Correct.named {I P : Type} {e : Entry I} {A : Interface I Request Reply}
    {rel : I → Usage Counter → Usage Counter → Prop} {fine : Outcome → Prop}
    {c : Component P I Request Reply Outcome} {src : Meter c (Usage Counter)} {a : P} {b : Artifact}
    (correct : Correct A rel fine src (direct e) a b) {i : I} {n : Nat} {t : Registers}
    {on : OpcodeExtension → Bool} {β : Bases} {m : Store} {target : Pointer} {s u : State}
    {tr : Trace Request Reply} {o : Outcome} {k : Usage Counter}
    (fits : (direct e).fits b i l) (known : (direct e).refuses b i = none)
    (r : Realizes on mem n (e.start b i l) t l.halt β m target s u)
    (apart : ∀ p c, m p = some c → p.flat β = l.halt → p = target) (total : ∀ a, (mem a).isSome)
    (cells : ∀ c ∈ (direct e).cells b i l, mem c.1 = some c.2)
    (rule : RangeRule mem (e.pointer i) (e.start b i l) t)
    (shown : (direct e).read b i l mem n t = (tr, o, k)) (conforms : A.Conforms i [] tr) :
    fine o ∧ ∃ j, src.cost a i tr o j ∧ rel i k j :=
  correct.sound conforms fits (.ran known (.of_typed r apart total cells rule) shown)

end Run

end HairyCairoSpec.EndToEnd
