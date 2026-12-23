import HairyCairoSpec.Refine.Ownership
import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.ArrayRead
import HairyCairoSpec.Refine.Libfuncs.Static
import HairyCairoSpec.Refine.Libfuncs.Locals

/-! # Which ledger claims compiled code can make

`Ledger.Placed` says that every claim of a placed ledger is a read through a
pointer (`Ledger.Placed.claim_deref`). This file turns that trace-level fact
into facts about the assembled instructions of the libfunc implementations.

`Instr.through` is the one operand of an instruction that the VM reads
through a pointer: the `[[c] + k]` right-hand side of an assertion or
`ap +=`. No other instruction form has one: every other operand is addressed
from `pc`, `ap` or `fp`. `Instr.throughCell` is the cell that operand
addresses in a given state.

* `Accesses.of_instr`: when a valid instruction is loaded at `pc`, a cell the
  step reads is directly addressed or is its `throughCell`.
* `Ledger.Placed.claim_instr`: a claim at such a step is exactly the
  instruction's `throughCell`. `Ledger.Placed.no_claim_instr` is the
  `stackOnly` case: an instruction without a `[[c] + k]` operand claims
  nothing.
* `Ledger.Placed.stackOnly`: no step that sits at an instruction boundary of
  code without `[[c] + k]` operands claims anything. `Ledger.Placed.claim_block`
  and `Ledger.Placed.claim_checks` locate the claim of each step of a block of
  assertions, in the registers of the block's entry.

The per-libfunc lemmas apply these to the implementations that touch the
heap or the frame:

* `arrayAppendImpl_cells` and `arrayAppend_claim`: the `j`-th store of
  `array_append` claims exactly cell `end + j`, the next free cell after the
  array's end pointer at entry.
* `intoBox_claim`: the `j`-th store of `into_box` claims exactly cell `P + j`,
  where `P` is the pointer the allocation hint left in `[ap]` at entry.
* `arrayNew_no_claim`: `array_new` claims nothing; it only reserves the stack
  cell for the hint's pointer.
* `arrayPopFront_no_claim` (split): popping the front of an array claims
  nothing; the new descriptor is arithmetic on the old one.
* `unbox_no_code` (read): `unbox` has no instructions; its outputs are
  references `[[c] + j]` that later instructions read, and those reads are
  covered by `claim_instr`.
* `localBox_no_claim` and `allocLocal_no_code` (frame): boxing locals is one
  `call` and allocating a local has no code, so neither claims a cell.

Every statement is about the step's own instruction. That the step's `pc` is
at an instruction boundary of the code (`tr k = s.afterAsserts (code.take j)`
for straight assertion blocks) is a premise: whole-program soundness must
supply it from the run.

A `blake2s` step reads and writes the message and output words through its
opcode extension, which `Accesses` does not list, so a `blake2s` output cell
is never the claim of the `blake2s` step itself. It cannot be claimed by a
later step either: `Untouched` requires every earlier step to hold with the
cell hidden, and the extension needs the cell. Such cells stay outside the
ledger; their ownership is not established here.
-/

namespace HairyCairoSpec.Refine.Ownership

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-! ## The operand read through a pointer -/

/-- The pointer cell and offset of a `[[c] + k]` operand. -/
def _root_.HairyCairoSpec.Casm.ResOperand.through : ResOperand → Option (CellRef × Int)
  | .doubleDeref c k => some (c, k)
  | _ => none

/-- The operand an instruction reads through a pointer, if any. -/
def _root_.HairyCairoSpec.Casm.Instr.through (ins : Instr) : Option (CellRef × Int) :=
  match ins.body with
  | .addAp r => r.through
  | .assertEq _ r => r.through
  | _ => none

/-- Code with no operand read through a pointer. -/
def stackOnly (code : List Instr) : Bool := code.all fun i => i.through.isNone

theorem toOp1Addr_ne_op0 (r : Register) : r.toOp1Addr ≠ .op0 := by cases r <;> decide

theorem DerefOrImm.toRes_op1Addr_ne (t : DerefOrImm) : t.toRes.desc.op1Addr ≠ .op0 := by
  cases t <;> simp [DerefOrImm.toRes, ResOperand.desc, toOp1Addr_ne_op0]

theorem ResOperand.op1Addr_ne {r : ResOperand} (h : r.through = none) : r.desc.op1Addr ≠ .op0 := by
  cases r with
  | deref c => simp [ResOperand.desc, toOp1Addr_ne_op0]
  | doubleDeref => simp [ResOperand.through] at h
  | imm => simp [ResOperand.desc]
  | binOp op a b => cases b <;> simp [ResOperand.desc, toOp1Addr_ne_op0]

/-- **No pointer operand, no indirect read.** An instruction without a
`[[c] + k]` operand assembles to a second operand addressed from `pc`, `ap` or
`fp`. -/
theorem Instr.op1Addr_ne {ins : Instr} (h : ins.through = none) : ins.repr.1.op1Addr ≠ .op0 := by
  rcases ins with ⟨body, inc⟩
  cases body with
  | addAp r =>
    simp only [Instr.through] at h
    simpa [Instr.repr, mkInstruction] using ResOperand.op1Addr_ne h
  | assertEq a r =>
    simp only [Instr.through] at h
    simpa [Instr.repr, mkInstruction] using ResOperand.op1Addr_ne h
  | qm31 dst op lhs rhs => simpa [Instr.repr, mkInstruction] using DerefOrImm.toRes_op1Addr_ne rhs
  | blake => simp [Instr.repr, mkInstruction, toOp1Addr_ne_op0]
  | call t => simpa [Instr.repr, mkInstruction] using DerefOrImm.toRes_op1Addr_ne t
  | jump t => simpa [Instr.repr, mkInstruction] using DerefOrImm.toRes_op1Addr_ne t
  | jnz t => simpa [Instr.repr, mkInstruction] using DerefOrImm.toRes_op1Addr_ne t
  | ret => simp [Instr.repr, mkInstruction]

/-- The assembled fields of a `[[c] + k]` operand. -/
theorem Instr.repr_through {ins : Instr} {c : CellRef} {k : Int} (h : ins.through = some (c, k)) :
    ins.repr.1.op1Addr = .op0 ∧ ins.repr.1.op0Register = c.register ∧
      ins.repr.1.off1 = Offset.ofInt c.offset ∧ ins.repr.1.off2 = Offset.ofInt k ∧
      c.offset ∈ ins.rawOffsets ∧ k ∈ ins.rawOffsets := by
  rcases ins with ⟨body, inc⟩
  cases body with
  | addAp r =>
    cases r <;> simp [Instr.through, ResOperand.through] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Instr.repr, mkInstruction, ResOperand.desc, Instr.rawOffsets]
  | assertEq a r =>
    cases r <;> simp [Instr.through, ResOperand.through] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Instr.repr, mkInstruction, ResOperand.desc, Instr.rawOffsets]
  | _ => simp [Instr.through] at h

/-- The cell a step at `s` reads through the instruction's pointer operand. -/
def _root_.HairyCairoSpec.Casm.Instr.throughCell (ins : Instr) (m : Memory) (s : Registers) :
    Option Nat :=
  match ins.through with
  | some (c, k) =>
    match c.read m s with
    | some y => addr y.val k
    | none => none
  | none => none

theorem Instr.throughCell_none {ins : Instr} (h : ins.through = none) (m : Memory) (s : Registers) :
    ins.throughCell m s = none := by
  simp [Instr.throughCell, h]

theorem Instr.throughCell_some {ins : Instr} {c : CellRef} {k : Int} (h : ins.through = some (c, k))
    {m : Memory} {s : Registers} {y : Felt} (hy : c.read m s = some y) :
    ins.throughCell m s = addr y.val k := by
  simp [Instr.throughCell, h, hy]

/-- **Every read of a known instruction is direct or its pointer operand.** -/
theorem Accesses.of_instr {m : Memory} {s : Registers} {ins : Instr} {c : Nat}
    (hl : Loaded m s.pc ins.words) (hv : ins.valid = true) (acc : Accesses m s c) :
    Direct m s c ∨ ins.throughCell m s = some c := by
  rcases acc.direct_or_deref with d | ⟨w, i, a, y, hw, hi, e, ha, hy, hc⟩
  · exact .inl d
  · right
    have := fetch_decode hl hw hi
    subst this
    cases ht : ins.through with
    | none => exact absurd e (Instr.op1Addr_ne ht)
    | some p =>
      obtain ⟨c', k⟩ := p
      obtain ⟨_, hreg, h1, h2, m1, m2⟩ := Instr.repr_through ht
      have ok := Instr.offsetOk_of_valid hv
      rw [hreg, h1, Offset.val_ofInt (ok _ m1)] at ha
      rw [h2, Offset.val_ofInt (ok _ m2)] at hc
      have hr : c'.read m s = some y := by simp [CellRef.read, CellRef.addr, ha, hy]
      rw [Instr.throughCell_some ht hr, hc]

/-! ## Claims at a known instruction -/

variable {m : Memory} {tr : Nat → Registers} {n : Nat} {Lay : Layout} {L : Ledger}

/-- **The claim of a step is its instruction's pointer operand.** -/
theorem Ledger.Placed.claim_instr (h : L.Placed m tr n Lay) {i j : Nat} (hi : i < L.length)
    (hj : j < L[i].steps.length) {ins : Instr} (hl : Loaded m (tr L[i].steps[j]).pc ins.words)
    (hv : ins.valid = true) : ins.throughCell m (tr L[i].steps[j]) = some (L[i].start + j) := by
  have v := h.valid.each i hi
  have f := v.first j hj
  have hv' : j < L[i].values.length := by rw [← v.lengths]; exact hj
  have cov : L[i].covers (L[i].start + j) = true := (Reservation.covers_iff _ _).mpr ⟨j, hv', rfl⟩
  rcases Accesses.of_instr hl hv f.2.1 with d | e
  · exact absurd d (h.not_direct hi cov f.1)
  · exact e

/-- The same, for a claim given as `Ledger.Claims`. -/
theorem Ledger.Placed.claim_at (h : L.Placed m tr n Lay) {i j c k : Nat} (cl : L.Claims i j c k)
    {ins : Instr} (hl : Loaded m (tr k).pc ins.words) (hv : ins.valid = true) :
    ins.throughCell m (tr k) = some c := by
  obtain ⟨hi, hj, rfl, rfl⟩ := cl
  exact h.claim_instr hi hj hl hv

/-- **Stack-only instructions claim nothing.** -/
theorem Ledger.Placed.no_claim_instr (h : L.Placed m tr n Lay) {i j c k : Nat} {ins : Instr}
    (hl : Loaded m (tr k).pc ins.words) (hv : ins.valid = true) (ht : ins.through = none) :
    ¬L.Claims i j c k := by
  intro cl
  have := h.claim_at cl hl hv
  rw [Instr.throughCell_none ht] at this
  contradiction

/-- The words of the `j`-th instruction of loaded code. -/
theorem loaded_at : ∀ {code : List Instr} {base : Nat}, Loaded m base (wordsOf code) →
    ∀ j (hj : j < code.length), Loaded m (base + codeSize (code.take j)) code[j].words
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | i :: is, base, hl, j, hj => by
    obtain ⟨l₀, l₁⟩ := loaded_cons.mp hl
    cases j with
    | zero => simpa [codeSize_nil] using l₀
    | succ j =>
      have := loaded_at l₁ j (by simpa using hj)
      simpa [codeSize_cons, Nat.add_assoc] using this

theorem valid_at {code : List Instr} (hv : code.all Instr.valid = true) (j : Nat)
    (hj : j < code.length) : code[j].valid = true :=
  List.all_eq_true.mp hv _ (List.getElem_mem hj)

/-- **`stackOnly`.** No step at an instruction boundary of loaded code without
`[[c] + k]` operands claims a cell. -/
theorem Ledger.Placed.stackOnly (h : L.Placed m tr n Lay) {code : List Instr} {base : Nat}
    (hl : Loaded m base (wordsOf code)) (hv : code.all Instr.valid = true)
    (so : stackOnly code = true) {j : Nat} (hj : j < code.length) {k : Nat}
    (pc : (tr k).pc = base + codeSize (code.take j)) {i j' c : Nat} : ¬L.Claims i j' c k := by
  have ht : code[j].through = none := by
    have := List.all_eq_true.mp so _ (List.getElem_mem hj)
    simpa using this
  exact h.no_claim_instr (pc ▸ loaded_at hl j hj) (valid_at hv j hj) ht

/-- **The claim of a step inside a block of assertions.** At the `j`-th
instruction of a straight block entered at `s`, a claim is the instruction's
pointer operand. -/
theorem Ledger.Placed.claim_block (h : L.Placed m tr n Lay) {code : List Instr} {s : Registers}
    (hl : Loaded m s.pc (wordsOf code)) (hv : code.all Instr.valid = true) {j : Nat}
    (hj : j < code.length) {k : Nat} (hk : tr k = s.afterAsserts (code.take j)) {i j' c : Nat}
    (cl : L.Claims i j' c k) : code[j].throughCell m (tr k) = some c := by
  have pc : (tr k).pc = s.pc + codeSize (code.take j) := by rw [hk, Registers.afterAsserts_pc]
  exact h.claim_at cl (pc ▸ loaded_at hl j hj) (valid_at hv j hj)

/-! ## Blocks built from entry-relative checks -/

/-- The number of `ap` increments of a list of checks. -/
def Checks.incs (qs : Checks) : Nat := (qs.map fun q => incApBy q.inc).sum

theorem Checks.emit_length (qs : Checks) (d : Nat) : (qs.emit d).length = qs.length := by
  induction qs generalizing d with
  | nil => rfl
  | cons q qs ih => simp [Checks.emit, ih]

theorem Checks.emit_take (qs : Checks) (d j : Nat) : (qs.emit d).take j = Checks.emit d (qs.take j) := by
  induction qs generalizing d j with
  | nil => simp [Checks.emit]
  | cons q qs ih =>
    cases j with
    | zero => simp [Checks.emit]
    | succ j => simp [Checks.emit, ih]

theorem Checks.apIncs_emit (qs : Checks) (d : Nat) : apIncs (qs.emit d) = Checks.incs qs := by
  induction qs generalizing d with
  | nil => rfl
  | cons q qs ih =>
    simp only [Checks.emit, apIncs, List.map_cons, List.sum_cons, Checks.incs] at ih ⊢
    rw [ih]; rfl

theorem Checks.emit_getElem (qs : Checks) (d j : Nat) (hj : j < (qs.emit d).length) :
    (qs.emit d)[j] = (qs[j]'(by rwa [Checks.emit_length] at hj)).emit (d + Checks.incs (qs.take j)) := by
  induction qs generalizing d j with
  | nil => simp [Checks.emit] at hj
  | cons q qs ih =>
    cases j with
    | zero => simp [Checks.emit, Checks.incs]
    | succ j =>
      simp only [Checks.emit, List.getElem_cons_succ, List.take_succ_cons]
      rw [ih]
      simp only [Checks.incs, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem Check.emit_through (q : Check) (d : Nat) :
    (q.emit d).through = q.rhs.through.map fun p => (p.1.shift d, p.2) := by
  rcases q with ⟨lhs, rhs, inc⟩
  cases rhs <;> simp [Check.emit, Instr.through, adjust, ResOperand.through]

/-- **The claim of a step of a linear block.** A claim at the `j`-th
assertion of `qs.emit 0`, entered at `s`, is the cell that the `j`-th check's
`[[p] + off]` operand addresses at entry. A check without such an operand
claims nothing. -/
theorem Ledger.Placed.claim_checks (h : L.Placed m tr n Lay) {qs : Checks} {s : Registers}
    (hl : Loaded m s.pc (wordsOf (qs.emit 0))) (hv : (qs.emit 0).all Instr.valid = true) {j : Nat}
    (hj : j < qs.length) {k : Nat} (hk : tr k = s.afterAsserts ((qs.emit 0).take j))
    {i j' c : Nat} (cl : L.Claims i j' c k) :
    ∃ p off P, qs[j].rhs = .doubleDeref p off ∧ p.read m s = some P ∧ addr P.val off = some c := by
  have hj' : j < (qs.emit 0).length := by rwa [Checks.emit_length]
  have cell := h.claim_block hl hv hj' hk cl
  rw [Checks.emit_getElem, Nat.zero_add] at cell
  have hap : (tr k).ap = s.ap + Checks.incs (qs.take j) := by
    rw [hk, Registers.afterAsserts_ap, Checks.emit_take, Checks.apIncs_emit]
  have hfp : (tr k).fp = s.fp := by rw [hk, Registers.afterAsserts_fp]
  generalize hq : qs[j] = q at cell
  have ht := Check.emit_through q (Checks.incs (qs.take j))
  cases hr : q.rhs with
  | doubleDeref p off =>
    rw [hr] at ht
    simp only [ResOperand.through, Option.map_some] at ht
    cases hp : p.read m s with
    | none =>
      have : (p.shift (Checks.incs (qs.take j))).read m (tr k) = none := by
        rw [CellRef.read_shift hap hfp, hp]
      simp [Instr.throughCell, ht, this] at cell
    | some P =>
      have : (p.shift (Checks.incs (qs.take j))).read m (tr k) = some P := by
        rw [CellRef.read_shift hap hfp, hp]
      rw [Instr.throughCell_some ht this] at cell
      exact ⟨p, off, P, rfl, hp, cell⟩
  | _ =>
    rw [hr] at ht
    simp [ResOperand.through] at ht
    rw [Instr.throughCell_none ht] at cell
    contradiction

theorem linear_code {qs : Checks} {outs : List RefExpr} {rc : Option (CellRef × Nat)} {uses : Nat}
    {c : Compiled} (h : linear qs outs rc uses = some c) :
    c.code = qs.emit 0 ∧ (qs.emit 0).all Instr.valid = true := by
  simp only [linear] at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

/-! ## `array_append` (extend) -/

theorem addr_nat (a b : Nat) : addr a (b : Int) = some (a + b) := by
  rw [addr_eq (by omega)]; congr 1

theorem arrayAppendCode_through (ce : CellRef) (ke : Nat) (cells : List CellRef) (j : Nat)
    (hj : j < (arrayAppendCode ce ke cells).length) :
    (arrayAppendCode ce ke cells)[j].through = some (ce, ((ke + j : Nat) : Int)) := by
  simp [arrayAppendCode, Instr.through, ResOperand.through]

/-- **The code of `array_append`.** Every instruction is an assertion, none
moves `ap`, and the `j`-th reads `[[c_end] + k_end + j]`. -/
theorem arrayAppendImpl_cells {es ee : CellExpr} {elem : RefExpr} {c : Compiled} {ce : CellRef}
    {ke : Nat} (h : arrayAppendImpl [[es, ee], elem] = some c)
    (he : RefExpr.asBuffer [ee] = some (ce, ke)) :
    c.code.all Instr.valid = true ∧ c.code.all Instr.isAssert = true ∧
      (∀ x ∈ c.code, x.incAp = false) ∧
      ∀ j (hj : j < c.code.length), c.code[j].through = some (ce, ((ke + j : Nat) : Int)) := by
  unfold arrayAppendImpl at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ⟨ce', ke'⟩, he', cells, _, h⟩ := h
  rw [he] at he'
  cases he'
  split at h
  · cases h
    refine ⟨by assumption, arrayAppendCode_asserts ce ke cells, ?_, arrayAppendCode_through ce ke cells⟩
    simp only [arrayAppendCode, List.mem_mapIdx]
    rintro _ ⟨i, _, rfl⟩; rfl
  · cases h

/-- **`array_append` writes the next free cells.** In a placed ledger, a
claim made by the `j`-th store of `array_append`, entered at `s` with the end
pointer `pe` in `c_end`, is exactly cell `pe + k_end + j`. -/
theorem arrayAppend_claim (h : L.Placed m tr n Lay) {es ee : CellExpr} {elem : RefExpr}
    {c : Compiled} {ce : CellRef} {ke : Nat} (built : arrayAppendImpl [[es, ee], elem] = some c)
    (he : RefExpr.asBuffer [ee] = some (ce, ke)) {s : Registers} (hl : Loaded m s.pc (wordsOf c.code))
    {pe : Felt} (hp : ce.read m s = some pe) {j : Nat} (hj : j < c.code.length) {k : Nat}
    (hk : tr k = s.afterAsserts (c.code.take j)) {i j' cell : Nat} (cl : L.Claims i j' cell k) :
    cell = pe.val + (ke + j) := by
  obtain ⟨hv, _, ap0, thr⟩ := arrayAppendImpl_cells built he
  have cl' := h.claim_block hl hv hj hk cl
  have hap : (tr k).ap = s.ap := by
    rw [hk, Registers.afterAsserts_ap,
      apIncs_eq_zero (fun x hx => ap0 x (List.mem_of_mem_take hx)), Nat.add_zero]
  have hfp : (tr k).fp = s.fp := by rw [hk, Registers.afterAsserts_fp]
  have hr : ce.read m (tr k) = some pe := by rw [CellRef.read_congr hap hfp, hp]
  rw [Instr.throughCell_some (thr j hj) hr, addr_nat] at cl'
  exact (Option.some.inj cl').symm

/-! ## `into_box` and `array_new` (alloc) -/

theorem writeCells_length (p : CellRef) (k : Nat) (inc : Bool) (cs : List CellRef) :
    (writeCells p k inc cs).length = cs.length := by
  induction cs generalizing k inc with
  | nil => rfl
  | cons c cs ih => simp [writeCells, ih]

theorem writeCells_rhs (p : CellRef) (k : Nat) (inc : Bool) (cs : List CellRef) (j : Nat)
    (hj : j < (writeCells p k inc cs).length) :
    (writeCells p k inc cs)[j].rhs = .doubleDeref p ((k + j : Nat) : Int) := by
  induction cs generalizing k inc j with
  | nil => simp [writeCells] at hj
  | cons c cs ih =>
    cases j with
    | zero => simp [writeCells, atPtr]
    | succ j =>
      simp only [writeCells, List.getElem_cons_succ]
      rw [ih]
      congr 2; omega

/-- **`into_box` writes the box's cells in order.** In a placed ledger, a
claim made by the `j`-th store of `into_box`, entered at `s` with the
allocation hint's pointer `P` in `[ap]`, is exactly cell `P + j`. A box of no
cells stores only the constant pointer `1` and claims nothing. -/
theorem intoBox_claim (h : L.Placed m tr n Lay) {nc : Nat} {r : RefExpr} {c : Compiled}
    (built : intoBoxImpl nc [r] = some c) {s : Registers} (hl : Loaded m s.pc (wordsOf c.code))
    {P : Felt} (hp : (tmp 0).read m s = some P) {j : Nat} (hj : j < c.code.length) {k : Nat}
    (hk : tr k = s.afterAsserts (c.code.take j)) {i j' cell : Nat} (cl : L.Claims i j' cell k) :
    cell = P.val + j := by
  simp only [intoBoxImpl, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨cells, _, built⟩ := built
  split at built
  case isFalse => cases built
  obtain ⟨code, valid⟩ := linear_code built
  rw [code] at hl hj hk
  have hjq : j < (boxChecks cells).length := by rwa [Checks.emit_length] at hj
  cases cells with
  | nil =>
    have : j = 0 := by simp [boxChecks] at hjq; omega
    subst this
    obtain ⟨p, off, P', hr, _, _⟩ := h.claim_checks hl valid hjq hk cl
    simp [boxChecks] at hr
  | cons c0 cs =>
    have hb : boxChecks (c0 :: cs) = writeCells (tmp 0) 0 true (c0 :: cs) := rfl
    rw [hb] at hl valid hk hjq
    obtain ⟨p, off, P', hr, hp', ha⟩ := h.claim_checks hl valid hjq hk cl
    rw [writeCells_rhs] at hr
    cases hr
    rw [hp] at hp'
    cases hp'
    rw [Nat.zero_add, addr_nat] at ha
    exact (Option.some.inj ha).symm

theorem arrayNewImpl_code {c : Compiled} (h : arrayNewImpl [] = some c) : c.code = [arrayNewInstr] := by
  simp only [arrayNewImpl, ite_true, Option.some.injEq] at h
  rw [← h]

/-- **`array_new` claims nothing.** Its only step is `ap += 1`, which reserves
the stack cell holding the allocation hint's pointer. -/
theorem arrayNew_no_claim (h : L.Placed m tr n Lay) {c : Compiled} (built : arrayNewImpl [] = some c)
    {k : Nat} (hl : Loaded m (tr k).pc (wordsOf c.code)) {i j c' : Nat} : ¬L.Claims i j c' k := by
  rw [arrayNewImpl_code built] at hl
  exact h.no_claim_instr (loaded_cons.mp hl).1 (by decide) (by decide)

/-! ## `array_pop_front` (split) -/

/-- **Popping the front of an array claims nothing.** None of its three
instructions reads through a pointer. -/
theorem arrayPopFront_no_claim (h : L.Placed m tr n Lay) {nc : Nat} {consume : Bool} {T : Int}
    {ins : List RefExpr} {c : Compiled} (built : arrayPopFrontImpl nc consume T ins = some c)
    {base : Nat} (hl : Loaded m base (wordsOf c.code)) {j : Nat} (hj : j < c.code.length) {k : Nat}
    (pc : (tr k).pc = base + codeSize (c.code.take j)) {i j' c' : Nat} : ¬L.Claims i j' c' k := by
  unfold arrayPopFrontImpl at built
  split at built
  case h_2 => cases built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨⟨sc, ec⟩, _, built⟩ := built
  split at built
  case isFalse => cases built
  cases built
  refine h.stackOnly hl (by assumption) ?_ hj pc
  simp [stackOnly, eqCode, Instr.through, ResOperand.through]

/-! ## `unbox` (read) -/

/-- **`unbox` has no code.** Its outputs are references `[[c] + j]`; the
instructions that later read them are covered by `Ledger.Placed.claim_instr`. -/
theorem unbox_no_code {nc : Nat} {ins : List RefExpr} {c : Compiled} (built : unboxImpl nc ins = some c) :
    c.code = [] := by
  unfold unboxImpl at built
  split at built
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨_, _, built⟩ := built
    cases built; rfl
  · cases built

/-! ## Locals and boxed locals (frame) -/

/-- **`alloc_local` has no code.** Its cells are `[fp + slot + j]`, addressed
from `fp`. -/
theorem allocLocal_no_code {slot nc : Nat} {ins : List RefExpr} {c : Compiled}
    (built : allocLocalImpl slot nc ins = some c) : c.code = [] := by
  unfold allocLocalImpl at built
  split at built
  · cases built; rfl
  · cases built

theorem localBoxImpl_code {delta nc : Nat} {ins : List RefExpr} {c : Compiled}
    (built : localBoxImpl delta nc ins = some c) : c.code = [callInstr delta] := by
  unfold localBoxImpl at built
  split at built
  case h_2 => cases built
  simp only [guard, Option.bind_eq_bind] at built
  split at built
  case isFalse => cases built
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨tail, ht, wrap⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨code, _⟩ := linear_code ht
  simp only [ReturnCall.build] at wrap
  split at wrap
  · cases wrap
    simp [ReturnCall.prepend, code, Checks.emit]
  · cases wrap

/-- **Boxing locals claims nothing in its own code.** The code is one `call`
to the runtime helper; the box's cells are frame cells. The helper's body is
runtime code outside the compiled fragment and is not covered here. -/
theorem localBox_no_claim (h : L.Placed m tr n Lay) {delta nc : Nat} {ins : List RefExpr}
    {c : Compiled} (built : localBoxImpl delta nc ins = some c) {k : Nat}
    (hl : Loaded m (tr k).pc (wordsOf c.code)) (hv : c.code.all Instr.valid = true)
    {i j c' : Nat} : ¬L.Claims i j c' k := by
  rw [localBoxImpl_code built] at hl hv
  exact h.no_claim_instr (loaded_cons.mp hl).1 (by simpa using hv) (by rfl)

end HairyCairoSpec.Refine.Ownership
