import HairyCairoSpec.Casm.Step

/-!
# Runs with segments and typed cells

`Casm.Step` reads one flat memory, in which nothing marks a cell as an address. A virtual machine that
executes programs keeps segments, and each of its cells holds either a number or a pointer. It refuses
steps that flat memory allows, for example a jump to a number.

`Typed` names every such refusal. Its clauses look only at the *kind* of each cell, at the segment of
each pointer and at 64-bit widths. They never compare numbers: that is the part of `Casm.Step`.
Chapter 23 proves, in a separate build, that `Typed` and `Casm.Step` together are exactly a step of
cairo-vm-lean. `EndToEnd/Typed` derives `Typed` for every accepted run of checked code.

Nothing here is used by the checker or occurs in a claim.
-/

namespace HairyCairoSpec.Casm

/-- The sixteen instruction classes that cairo-vm 4.0.0 executes. It decodes more words, and refuses the
others when it meets them. An operand that the class ignores must be `[fp - 1]`. -/
def Instruction.dedicated (i : Instruction) : Bool :=
  let ignored (r : Register) (o : Offset) := r == .fp && o.val == -1
  let near := i.op1Addr == .ap || i.op1Addr == .fp
  let counts := i.apUpdate == .regular || i.apUpdate == .add1
  (i.op1Addr != .imm || i.off2.val == 1) &&
  match i.opcodeExtension, i.opcode with
  | .stone, .assertEq => i.pcUpdate == .regular && counts &&
      ((i.res == .op1 && (i.op1Addr == .op0 || ignored i.op0Register i.off1)) ||
        ((i.res == .add || i.res == .mul) && i.op1Addr != .op0))
  | .stone, .nop =>
      match i.pcUpdate with
      | .jnz => i.res == .unconstrained && counts && i.op1Addr == .imm && ignored i.op0Register i.off1
      | .regular => i.res == .op1 && i.apUpdate == .add && ignored i.dstRegister i.off0 &&
          ignored i.op0Register i.off1 && i.op1Addr != .op0
      | .jumpRel => i.res == .op1 && counts && ignored i.dstRegister i.off0 &&
          ignored i.op0Register i.off1 && i.op1Addr != .op0
      | .jump => i.res == .op1 && counts && ignored i.dstRegister i.off0 &&
          (i.op1Addr == .op0 || (near && ignored i.op0Register i.off1))
  | .stone, .call => i.res == .op1 && i.apUpdate == .add2 &&
      i.dstRegister == .ap && i.off0.val == 0 && i.op0Register == .ap && i.off1.val == 1 &&
      ((i.pcUpdate == .jumpRel && i.op1Addr == .imm) || (i.pcUpdate == .jump && near))
  | .stone, .ret => i.res == .op1 && i.pcUpdate == .jump && i.apUpdate == .regular &&
      i.dstRegister == .fp && i.off0.val == -2 && ignored i.op0Register i.off1 &&
      i.op1Addr == .fp && i.off2.val == -1
  | .qm31, .assertEq => i.pcUpdate == .regular && counts && i.op1Addr != .op0 &&
      (i.res == .add || i.res == .mul)
  | .blake2s, .nop | .blake2sFinalize, .nop =>
      i.res == .op1 && i.pcUpdate == .regular && counts && near
  | _, _ => false

end HairyCairoSpec.Casm

namespace HairyCairoSpec.Casm.Segmented

/-- An address: a segment and an offset in it. -/
structure Pointer where
  /-- The program is segment 0 and the stack segment 1. -/
  segment : Int
  /-- Cells from the start of the segment. -/
  offset : Nat
  deriving DecidableEq, Repr

/-- The content of a cell. -/
inductive Cell where
  /-- A field element. -/
  | number (x : Felt)
  /-- An address. -/
  | pointer (p : Pointer)
  deriving DecidableEq, Repr

/-- The memory at the end of a run. -/
abbrev Store := Pointer → Option Cell

/-- Registers. `ap` and `fp` are offsets in the stack. -/
structure State where
  /-- Program counter. -/
  pc : Pointer
  /-- Allocation pointer. -/
  ap : Nat
  /-- Frame pointer. -/
  fp : Nat
  deriving DecidableEq, Repr

/-! ## Placement in flat memory -/

/-- The first flat address of each segment. -/
abbrev Bases := Int → Nat

/-- A flat address. -/
def Pointer.flat (β : Bases) (p : Pointer) : Nat := β p.segment + p.offset

/-- A flat value. -/
def Cell.flat (β : Bases) : Cell → Felt
  | .number x => x
  | .pointer p => Felt.ofNat' (p.flat β)

/-- Flat registers. -/
def State.flat (β : Bases) (s : State) : Registers :=
  ⟨s.pc.flat β, β 1 + s.ap, β 1 + s.fp⟩

/-- No address is zero, and none wraps around the prime. -/
structure Placed (β : Bases) : Prop where
  /-- Segments start above zero. -/
  positive : ∀ s, 0 < β s
  /-- A segment of `2 ^ 64` cells ends below the prime. -/
  small : ∀ s, β s + 2 ^ 64 ≤ PRIME

/-- `mem` holds every cell of the store at its flat address. Its other cells are arbitrary. -/
def Covers (β : Bases) (m : Store) (mem : Memory) : Prop :=
  ∀ p c, m p = some c → mem (p.flat β) = some (c.flat β)

/-- An address of a 64-bit machine. -/
def Pointer.Small (p : Pointer) : Prop :=
  -(2 ^ 63 : Int) ≤ p.segment ∧ p.segment < (2 ^ 63 : Int) ∧ p.offset < 2 ^ 64

instance (p : Pointer) : Decidable p.Small := by unfold Pointer.Small; exact inferInstance

/-- A stored pointer is an address of a 64-bit machine. -/
def Cell.Small : Cell → Prop
  | .number _ => True
  | .pointer p => p.Small

instance : (c : Cell) → Decidable c.Small
  | .number _ => .isTrue trivial
  | .pointer p => inferInstanceAs (Decidable p.Small)

/-- What a machine can hold: finitely many cells, and only 64-bit addresses. -/
def Store.Real (m : Store) : Prop :=
  ∃ xs : List Pointer, ∀ p c, m p = some c → p ∈ xs ∧ p.Small ∧ c.Small

/-! ## One step -/

/-- The segment of a pointer, and nothing for a number. -/
def Cell.kind : Cell → Option Int
  | .number _ => none
  | .pointer p => some p.segment

/-- What a step of the flat machine may lack to be one of a machine with typed cells. -/
inductive Clause where
  /-- The program counter is at a number that is an instruction. -/
  | code
  /-- The instruction belongs to a class that the machine executes. -/
  | shape
  /-- Its opcode extension is enabled. -/
  | extension
  /-- All three operand cells have an address and a content. -/
  | assigned
  /-- A cell used as an address holds a pointer. -/
  | pointer
  /-- At most one summand is a pointer. -/
  | sum
  /-- Both factors are numbers. -/
  | product
  /-- Both sides of an assertion are numbers, or pointers into one segment. -/
  | equal
  /-- A `call` saves pointers to its own stack and code. -/
  | saved
  /-- The next instruction is in the segment that the jump names. -/
  | target
  /-- A relative jump moves by a number. -/
  | displacement
  /-- `ap` moves by a number. -/
  | advance
  /-- The next registers are 64-bit. -/
  | width
  /-- The next frame is the offset of the saved cell, `ap + 2` or `fp`. -/
  | frame
  /-- Packed operands are numbers. -/
  | packed
  /-- Blake2s reads and writes numbers through three pointers. -/
  | blake
  deriving DecidableEq, Repr

/-- The clause, unless the condition holds. -/
def need (ok : Bool) (c : Clause) : List Clause := if ok then [] else [c]

/-- The address at a distance, in the same segment. -/
def Pointer.move (p : Pointer) (k : Int) : Option Pointer :=
  if 0 ≤ (p.offset : Int) + k then some { p with offset := ((p.offset : Int) + k).toNat } else none

/-- The cell at a distance. -/
def Store.at (m : Store) (p : Pointer) (k : Int) : Option Cell := (p.move k).bind m

/-- The pointer in a base register. -/
def State.base (s : State) : Register → Pointer
  | .ap => ⟨1, s.ap⟩
  | .fp => ⟨1, s.fp⟩

/-- The address that the second operand is relative to. -/
def State.source (s : State) (a : Cell) : Op1Addr → Option Pointer
  | .imm => some s.pc
  | .ap => some (s.base .ap)
  | .fp => some (s.base .fp)
  | .op0 => match a with
    | .pointer p => some p
    | .number _ => none

/-- The kind of the result. There is none for a sum of two pointers or a product with one. -/
def resultKind : Res → Option Int → Option Int → Option (Option Int)
  | .op1, _, b => some b
  | .add, none, b => some b
  | .add, some a, none => some (some a)
  | .add, some _, some _ => none
  | .mul, none, none => some none
  | .mul, _, _ => none
  | .unconstrained, _, _ => none

/-- `n` numbers from a pointer on. -/
def Store.numbers (m : Store) (c : Cell) (n : Nat) : Bool :=
  match c with
  | .pointer p => (List.range n).all fun j => (m { p with offset := p.offset + j }).any (·.kind == none)
  | .number _ => false

/-- The offset that a machine keeps of a saved frame pointer. -/
def Cell.low : Cell → Nat
  | .number x => x.val
  | .pointer p => p.offset

/-- The clauses about the operands `d`, `a` and `b` of a decoded instruction. -/
def operandClauses (m : Store) (i : Instruction) (s t : State) (d a b : Cell) : List Clause :=
  let r := resultKind i.res a.kind b.kind
  let extended := i.opcodeExtension != .stone
  need (extended || i.res != .add || r.isSome) .sum ++
  need (extended || i.res != .mul || r.isSome) .product ++
  need (extended || i.opcode != .assertEq || r.isNone || r == some d.kind) .equal ++
  need (i.opcode != .call || (d.kind == some 1 && a.kind == some s.pc.segment)) .saved ++
  (match i.pcUpdate with
    | .regular => need (t.pc.segment == s.pc.segment) .target
    | .jump => need (r == some (some t.pc.segment)) .target
    | .jumpRel => need (r == some none) .displacement ++ need (t.pc.segment == s.pc.segment) .target
    | .jnz => need (d == .number 0 || b.kind == none) .displacement ++
        need (t.pc.segment == s.pc.segment) .target) ++
  need (i.apUpdate != .add || r == some none) .advance ++
  need (decide (t.pc.Small ∧ t.ap < 2 ^ 64 ∧ t.fp < 2 ^ 64)) .width ++
  need (t.fp == match i.opcode with
    | .call => s.ap + 2
    | .ret => d.low
    | _ => s.fp) .frame ++
  need (i.opcodeExtension != .qm31 || (a.kind == none && b.kind == none && d.kind == none)) .packed ++
  need (!(i.opcodeExtension == .blake2s || i.opcodeExtension == .blake2sFinalize) ||
    (d.kind == none && m.numbers a 8 && m.numbers b 16 && (m ⟨1, s.ap⟩).any (m.numbers · 8))) .blake

/-- **All clauses that fail** for a step from `s` to `t`. The parameter `on` says which opcode extensions
the machine executes. -/
def broken (on : OpcodeExtension → Bool) (m : Store) (s t : State) : List Clause :=
  match m s.pc with
  | none | some (.pointer _) => [.code]
  | some (.number w) =>
    match decode w.val with
    | none => [.code]
    | some i => need i.dedicated .shape ++ need (on i.opcodeExtension) .extension ++
      match m.at (s.base i.dstRegister) i.off0.val, m.at (s.base i.op0Register) i.off1.val with
      | some d, some a =>
        match s.source a i.op1Addr with
        | none => [.pointer]
        | some p =>
          match m.at p i.off2.val with
          | none => [.assigned]
          | some b => operandClauses m i s t d a b
      | _, _ => [.assigned]

/-- **A step of typed cells.** Nothing here says that the instruction holds. -/
def Typed (on : OpcodeExtension → Bool) (m : Store) (s t : State) : Prop := broken on m s t = []

instance (on : OpcodeExtension → Bool) (m : Store) (s t : State) : Decidable (Typed on m s t) := by
  unfold Typed; exact inferInstance

theorem need_nil {ok : Bool} {c : Clause} : need ok c = [] ↔ ok = true := by
  unfold need; cases ok <;> simp

/-- `Typed`, taken apart. -/
theorem typed_iff {on : OpcodeExtension → Bool} {m : Store} {s t : State} :
    Typed on m s t ↔ ∃ w i d a b p, m s.pc = some (.number w) ∧ decode w.val = some i ∧
      i.dedicated = true ∧ on i.opcodeExtension = true ∧
      m.at (s.base i.dstRegister) i.off0.val = some d ∧
      m.at (s.base i.op0Register) i.off1.val = some a ∧
      s.source a i.op1Addr = some p ∧ m.at p i.off2.val = some b ∧
      operandClauses m i s t d a b = [] := by
  constructor
  · intro h
    unfold Typed broken at h
    split at h
    · cases h
    · cases h
    rename_i w code
    split at h
    · cases h
    rename_i i dec
    simp only [List.append_eq_nil_iff, need_nil] at h
    obtain ⟨⟨shape, ext⟩, h⟩ := h
    split at h
    · rename_i d a hd ha
      split at h
      · cases h
      rename_i p hp
      split at h
      · cases h
      rename_i b hb
      exact ⟨w, i, d, a, b, p, code, dec, shape, ext, hd, ha, hp, hb, h⟩
    · cases h
  · rintro ⟨w, i, d, a, b, p, code, dec, shape, ext, hd, ha, hp, hb, h⟩
    unfold Typed broken
    simp only [code, dec, shape, ext, hd, ha, hp, hb, h, need, ite_true, List.append_nil]

/-! ## Runs -/

/-- If this step is a `ret`, the saved frame is on the stack. Otherwise the machine goes on in a frame
that its caller did not have. -/
def home (m : Store) (s : State) : Bool :=
  match m s.pc with
  | some (.number w) =>
    match decode w.val with
    | some i => i.opcode != .ret || (m.at ⟨1, s.fp⟩ (-2)).any (·.kind == some 1)
    | none => false
  | _ => false

-- Otherwise Lean 4.23 unfolds a whole step to compile the constructors.
attribute [local irreducible] Typed home

/-- **A run of `Casm.Step` on typed cells**, up to the first arrival at `target`. Each state has names for
its addresses, and each step is `Typed`. Only a `ret` to the target itself may leave the stack: the frame
pointer is not used after it, and the flat one can be another address (`x`). -/
inductive TypedRun (on : OpcodeExtension → Bool) (β : Bases) (m : Store) (mem : Memory) (target : Pointer) :
    Nat → State → State → Prop where
  /-- Arrived. -/
  | done {s : State} : s.pc = target → TypedRun on β m mem target 0 s s
  /-- One step, then a run. -/
  | step {n : Nat} {s t u : State} {x : Nat} : s.pc ≠ target → Typed on m s t →
      Casm.Step mem (s.flat β) ⟨t.pc.flat β, β 1 + t.ap, x⟩ → (home m s = true ∨ t.pc = target) →
      TypedRun on β m mem target n t u → TypedRun on β m mem target (n + 1) s u

end HairyCairoSpec.Casm.Segmented
