import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Refine.Field

/-! # What a new operation computes

`hc op` writes a Lean goal for an operation that an engineer describes. The goal is `Computes`:

> For every memory that holds the code and gives the inputs their values, every VM run from the
> entry that leaves the code leaves it through a declared branch, with the declared `ap` change
> and at most the declared steps. The returned range-check pointer lies behind the
> cells that the path used, at most the declared number. If these cells hold values below `2^128`,
> the other outputs are the ones that the meaning allows.

The memory is arbitrary, so the goal covers every value that a dishonest prover can write.

`explore` turns the goal into arithmetic. It follows the code once and collects the assertions
of each path in a `Tree`. `Computes.of_tree` says that a proof about the tree is enough. Such a
proof never mentions the VM. The tactic `operation_paths` starts one, and `operation_linear`
finishes it when the code only adds.

A goal is about one specialisation with its arguments in the parameter cells of a function. The
certificates of the checker do not use it. An operation that shall appear in certified programs
needs an implementation for all argument places and a rule in the checker.
-/

namespace HairyCairoSpec.Refine.Operation

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- One branch of an operation. Several places in the code can lead to it. -/
structure Way where
  /-- Where control leaves the code for this branch. -/
  exits : List Exit
  /-- `ap` increase. -/
  apChange : Nat
  /-- The most steps that a path to this branch takes. -/
  steps : Nat
  /-- The most range-check cells that a path to this branch uses. -/
  checks : Nat
  /-- The range-check pointer that goes out. An operation without one repeats the cell `rc`. -/
  next : CellExpr
  /-- The output cells apart from the range-check pointer, for the registers at the exit. -/
  outs : List CellExpr
  deriving DecidableEq, Repr

/-- The code of one specialisation. -/
structure Impl where
  /-- The instructions. -/
  code : List Instr
  /-- The branches in order. -/
  ways : List Way
  /-- The cell with the range-check pointer. An operation without one names any cell. -/
  rc : CellRef
  /-- The cells of the other inputs. -/
  ins : List CellRef
  /-- Cells below `fp` that the code can name. -/
  depth : Nat
  deriving DecidableEq, Repr

/-- The meaning of an operation on exact integers. -/
structure Meaning where
  /-- Inputs that the types and the conditions of the description allow. -/
  given : List Int → Prop
  /-- What each branch may return, as cells. -/
  result : List Int → Nat → List Felt → Prop

/-- The first `n` cells of the range-check segment hold checked values. -/
def Checked (seg : Nat → Felt) : Nat → Prop
  | 0 => True
  | n + 1 => Checked seg n ∧ (seg n).val < 2 ^ 128

/-- See the head of this file. -/
def Computes (c : Impl) (m : Meaning) : Prop :=
  ∀ (mem : Memory) (s t : Registers) (n : Nat) (xs : List Int) (p : Felt),
    Loaded mem s.pc (wordsOf c.code) → s.pc < 2 ^ 64 → s.ap < 2 ^ 64 → c.depth ≤ s.fp →
    (∀ a, (mem a).isSome) →
    (∀ w ∈ c.ways, ∀ e ∈ w.exits, ¬ InRange s.pc (codeSize c.code) (e.pc s.pc (codeSize c.code))) →
    c.rc.read mem s = some p → c.ins.mapM (CellRef.read mem s) = some (xs.map Felt.ofInt) →
    m.given xs →
    RunIn mem (InRange s.pc (codeSize c.code)) n s t → ¬ InRange s.pc (codeSize c.code) t.pc →
    ∃ b w k, c.ways[b]? = some w ∧ (∃ e ∈ w.exits, t.pc = e.pc s.pc (codeSize c.code)) ∧
      t.ap = s.ap + w.apChange ∧ t.fp = s.fp ∧ n ≤ w.steps ∧ k ≤ w.checks ∧
      w.next.eval mem t = some (p + Felt.ofInt (k : Nat)) ∧
      (Checked (fun j => (mem (p.val + j)).getD 0) k →
        ∃ ys, w.outs.mapM (CellExpr.eval mem t) = some ys ∧ m.result xs b ys)

/-! ## Following the code -/

/-- Values of the cells that the code names. -/
structure View where
  /-- `[ap + i]`, for `ap` at the entry. -/
  tmp : Int → Felt
  /-- `[fp + i]`. -/
  arg : Int → Felt
  /-- The range-check segment from the pointer on. -/
  seg : Nat → Felt

/-- The value of a cell, with `ap` at the entry. -/
def View.cell (v : View) : CellRef → Felt
  | ⟨.ap, i⟩ => v.tmp i
  | ⟨.fp, i⟩ => v.arg i

/-- What an assertion compares a cell with, and an output. `ap` is the one at the entry. -/
inductive Term where
  /-- A cell. -/
  | cell (c : CellRef)
  /-- A constant. -/
  | num (k : Int)
  /-- A cell of the range-check segment. -/
  | seg (j : Nat)
  /-- `a + b`. -/
  | add (a b : Term)
  /-- `a - b`. -/
  | sub (a b : Term)
  /-- `a * b`. -/
  | mul (a b : Term)
  deriving DecidableEq, Repr

/-- The value of a term. -/
def Term.value (v : View) : Term → Felt
  | .cell c => v.cell c
  | .num k => Felt.ofInt k
  | .seg j => v.seg j
  | .add a b => a.value v + b.value v
  | .sub a b => a.value v - b.value v
  | .mul a b => a.value v * b.value v

/-- A cell of an instruction where `ap` has moved by `d`, for `ap` at the entry. -/
def back (d : Nat) : CellRef → CellRef
  | ⟨.ap, i⟩ => ⟨.ap, i + d⟩
  | ⟨.fp, i⟩ => ⟨.fp, i⟩

/-- A second operand. -/
def operand (d : Nat) : DerefOrImm → Term
  | .deref c => .cell (back d c)
  | .imm k => .num k

/-- The right side of an assertion. Pointers other than the range-check pointer have none. -/
def side (rc : CellRef) (d : Nat) : ResOperand → Option Term
  | .deref c => some (.cell (back d c))
  | .imm k => some (.num k)
  | .doubleDeref c k => if rc.shift d = c ∧ 0 ≤ k then some (.seg k.toNat) else none
  | .binOp .add a b => some (.add (.cell (back d a)) (operand d b))
  | .binOp .mul a b => some (.mul (.cell (back d a)) (operand d b))

/-- An output cell. -/
def output (d : Nat) : CellExpr → Option Term
  | .deref c => some (.cell (back d c))
  | .imm k => some (.num k)
  | .binOp .add a b => some (.add (.cell (back d a)) (operand d b))
  | .binOp .sub a b => some (.sub (.cell (back d a)) (operand d b))
  | .binOp .mul a b => some (.mul (.cell (back d a)) (operand d b))
  | _ => none

/-- The first instruction at offset `pc`. -/
def fetch : List Instr → Nat → Option Instr
  | [], _ => none
  | i :: _, 0 => some i
  | i :: is, pc + 1 => if i.size ≤ pc + 1 then fetch is (pc + 1 - i.size) else none

/-- A forward jump by `k` from offset `pc`: to an offset of the code, or out of it. -/
def land (size pc : Nat) (k : Int) : Nat ⊕ Exit :=
  if 0 ≤ k ∧ pc + k.toNat < size then .inl (pc + k.toNat)
  else if 0 ≤ k ∧ pc + k.toNat = size then .inr .fallthrough
  else .inr (.jump pc k)

/-- The assertions of all paths, and where each path ends. -/
inductive Tree where
  /-- The code does something that has no claim here, or a cost or an exit is wrong. -/
  | stuck
  /-- The path ends in branch `b`. The range-check pointer moves from `rc` to `next` over `checks`
  cells. `outs` are the other outputs. -/
  | done (b checks : Nat) (rc : CellRef) (next : Term) (outs : List Term)
  /-- The code asserts `[a] = r`. -/
  | equal (a : CellRef) (r : Term) (next : Tree)
  /-- A jump on `[a]`. -/
  | split (a : CellRef) (zero nonzero : Tree)
  deriving DecidableEq, Repr

/-- What has to be proved: on every path, the assertions and the range checks give the result. -/
def Tree.Holds (m : Meaning) (xs : List Int) (v : View) : Tree → Prop
  | .stuck => False
  | .done b checks rc next outs => next.value v = v.cell rc + Felt.ofInt checks ∧
    (Checked v.seg checks → m.result xs b (outs.map (Term.value v)))
  | .equal a r next => v.cell a = r.value v → next.Holds m xs v
  | .split a zero nonzero =>
    (v.cell a = 0 → zero.Holds m xs v) ∧ (v.cell a ≠ 0 → nonzero.Holds m xs v)

/-- The end of a path that leaves by `e` after `n` steps and `k` range checks, with `ap` moved by
`d`. -/
def arrive (c : Impl) (e : Exit) (d n k : Nat) : Tree :=
  match c.ways.findIdx? (·.exits.contains e) with
  | none => .stuck
  | some b => match c.ways[b]? with
    | none => .stuck
    | some w => if w.apChange = d ∧ n ≤ w.steps ∧ k ≤ w.checks then
        match output d w.next, w.outs.mapM (output d) with
        | some next, some outs => .done b k c.rc next outs
        | _, _ => .stuck
      else .stuck

/-- The range-check cells used after an assertion. -/
def Term.used (k : Nat) : Term → Nat
  | .seg j => max k (j + 1)
  | _ => k

/-- The tree of the code from offset `pc`. -/
def explore (c : Impl) : Nat → Nat → Nat → Nat → Nat → Tree
  | 0, _, _, _, _ => .stuck
  | fuel + 1, pc, d, n, k =>
    if pc = codeSize c.code then arrive c .fallthrough d n k else
    match fetch c.code pc with
    | none => .stuck
    | some i =>
      let next := d + incApBy i.incAp
      let go : Nat ⊕ Exit → Tree := fun
        | .inl pc => explore c fuel pc next (n + 1) k
        | .inr e => arrive c e next (n + 1) k
      match i.body with
      | .assertEq a r => match side c.rc d r with
        | none => .stuck
        | some y => .equal (back d a) y (explore c fuel (pc + i.size) next (n + 1) (y.used k))
      | .jnz (.imm j) a =>
        .split (back d a) (explore c fuel (pc + i.size) next (n + 1) k)
          (go (land (codeSize c.code) pc j))
      | .jump (.imm j) true => go (land (codeSize c.code) pc j)
      | .addAp (.imm j) =>
        if 0 ≤ j ∧ j < 2 ^ 32 then explore c fuel (pc + i.size) (d + j.toNat) (n + 1) k else .stuck
      | _ => .stuck

/-- The tree of the whole code. A path has no more steps than the code has instructions. -/
def Impl.tree (c : Impl) : Tree := explore c (c.code.length + 1) 0 0 0 0

/-- The cells that an output names exist. -/
def Impl.named (c : Impl) (w : Way) : Bool :=
  let cell : CellRef → Bool := fun
    | ⟨.ap, i⟩ => decide (0 ≤ i + w.apChange)
    | ⟨.fp, i⟩ => decide (0 ≤ i + c.depth)
  (w.next :: w.outs).all fun
    | .deref a => cell a
    | .binOp _ a (.deref b) => cell a && cell b
    | .binOp _ a (.imm _) => cell a
    | _ => true

/-- The checks that need no arithmetic. -/
def Impl.wellFormed (c : Impl) : Bool :=
  c.code.all Instr.valid && c.ways.all c.named && decide (codeSize c.code < 2 ^ 32) &&
    decide (c.code.length + 1 < 2 ^ 20)

/-- The view of a memory at the entry. -/
def viewOf (mem : Memory) (s : Registers) (p : Felt) : View where
  tmp i := (CellRef.read mem s ⟨.ap, i⟩).getD 0
  arg i := (CellRef.read mem s ⟨.fp, i⟩).getD 0
  seg j := (mem (p.val + j)).getD 0

section
variable {mem : Memory} {s t : Registers} {p : Felt} {d : Nat}

private theorem view_cell (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp) (c : CellRef) :
    (viewOf mem s p).cell (back d c) = (c.read mem t).getD 0 := by
  rcases c with ⟨r, i⟩
  cases r
  · simp only [back, View.cell, viewOf]
    rw [← CellRef.read_shift hap hfp ⟨.ap, i + d⟩]
    simp [CellRef.shift]
  · simp only [back, View.cell, viewOf]
    rw [← CellRef.read_shift hap hfp ⟨.fp, i⟩]
    simp [CellRef.shift]

private theorem view_entry (c : CellRef) :
    (viewOf mem s p).cell c = (c.read mem s).getD 0 := by
  have h := view_cell (mem := mem) (s := s) (t := s) (p := p) (d := 0) (by omega) rfl c
  rwa [show back 0 c = c by cases c with | mk r i => cases r <;> simp [back]] at h

private theorem view_operand (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp) (b : DerefOrImm) :
    (operand d b).value (viewOf mem s p) = (b.eval mem t).getD 0 := by
  cases b with
  | deref c => exact view_cell hap hfp c
  | imm k => rfl

private theorem view_value (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp) {rc : CellRef}
    (hrc : rc.read mem s = some p) {r : ResOperand} {x : Felt}
    {y : Term} (hv : side rc d r = some y) (hx : r.eval mem t = some x) :
    x = y.value (viewOf mem s p) := by
  cases r with
  | deref c =>
    simp only [side, Option.some.injEq] at hv
    simp only [ResOperand.eval] at hx
    rw [← hv, Term.value, view_cell hap hfp, hx]; rfl
  | imm k =>
    simp only [side, Option.some.injEq] at hv
    simp only [ResOperand.eval, Option.some.injEq] at hx
    rw [← hv, ← hx]; rfl
  | doubleDeref c k =>
    simp only [side] at hv
    split at hv
    case isFalse => cases hv
    rename_i h
    obtain ⟨rfl, hk⟩ := h
    simp only [Option.some.injEq] at hv
    simp only [ResOperand.eval, CellRef.read_shift hap hfp, hrc, Option.bind_some] at hx
    rw [addr_eq (by omega)] at hx
    have : ((p.val : Int) + k).toNat = p.val + k.toNat := by omega
    simp only [Option.bind_some, this] at hx
    rw [← hv]; simp [Term.value, viewOf, hx]
  | binOp op a b =>
    simp only [ResOperand.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨u, hu, w, hw, rfl⟩ := hx
    cases op <;>
      simp only [side, Option.some.injEq] at hv <;>
      simp only [← hv, Term.value, view_cell hap hfp, view_operand hap hfp, hu, hw,
        Option.getD_some, Operation.apply]

private theorem cell_exists (total : ∀ a, (mem a).isSome) {depth : Nat} (room : depth ≤ s.fp)
    (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp) {c : CellRef}
    (h : (match c with
      | ⟨.ap, i⟩ => decide (0 ≤ i + (d : Int))
      | ⟨.fp, i⟩ => decide (0 ≤ i + (depth : Int))) = true) :
    c.read mem t = some ((c.read mem t).getD 0) := by
  have some_of : ∀ {o : Option Felt}, o.isSome → o = some (o.getD 0) := by
    intro o h; cases o <;> simp_all
  rcases c with ⟨r, i⟩
  cases r <;> simp only [decide_eq_true_eq] at h
  · refine some_of ?_
    simp only [CellRef.read, CellRef.addr, Registers.base]
    rw [addr_eq (by omega)]; exact total _
  · refine some_of ?_
    simp only [CellRef.read, CellRef.addr, Registers.base]
    rw [addr_eq (by omega)]; exact total _

private theorem view_outs (total : ∀ a, (mem a).isSome) {c : Impl} (room : c.depth ≤ s.fp) {w : Way}
    (named : c.named w = true) (hap : t.ap = s.ap + w.apChange) (hfp : t.fp = s.fp)
    {ys : List Term} (h : w.outs.mapM (output w.apChange) = some ys) {next : Term}
    (hn : output w.apChange w.next = some next) :
    w.next.eval mem t = some (next.value (viewOf mem s p)) ∧
      w.outs.mapM (CellExpr.eval mem t) = some (ys.map (Term.value (viewOf mem s p))) := by
  simp only [Impl.named, List.all_eq_true] at named
  have each : ∀ e ∈ w.next :: w.outs, ∀ y, output w.apChange e = some y →
      e.eval mem t = some (y.value (viewOf mem s p)) := by
    intro e he y hy
    have hn := named e he
    cases e with
    | deref a =>
      cases hy
      rw [CellExpr.eval, cell_exists total room hap hfp hn, Term.value, view_cell hap hfp]
    | imm k => cases hy; rfl
    | doubleDeref a k => cases hy
    | binOp op a b =>
      cases b with
      | imm k =>
        have ha := cell_exists total room hap hfp hn
        cases op <;> cases hy <;>
          (rw [CellExpr.eval, ha]
           simp [DerefOrImm.eval, Term.value, view_cell hap hfp, operand])
      | deref b =>
        simp only [Bool.and_eq_true] at hn
        have ha := cell_exists total room hap hfp hn.1
        have hb := cell_exists total room hap hfp hn.2
        cases op <;> cases hy <;>
          (rw [CellExpr.eval, ha, DerefOrImm.eval, hb]
           simp [Term.value, view_cell hap hfp, operand])
  clear named
  have all : ∀ (l : List CellExpr) (zs : List Term), (∀ e ∈ l, e ∈ w.outs) →
      l.mapM (output w.apChange) = some zs →
      l.mapM (CellExpr.eval mem t) = some (zs.map (Term.value (viewOf mem s p))) := by
    intro l
    induction l with
    | nil => intro zs _ h; cases h; rfl
    | cons e l ih =>
      intro zs sub h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h ⊢
      obtain ⟨y, hy, ys, hys, rfl⟩ := h
      exact ⟨_, each e (List.mem_cons_of_mem _ (sub e (by simp))) y hy, _, ih ys (fun e he => sub e (by simp [he])) hys, rfl⟩
  exact ⟨each _ (by simp) next hn, all w.outs ys (fun _ h => h) h⟩

end

private theorem fetch_loaded {mem : Memory} : ∀ {code : List Instr} {base pc : Nat} {i : Instr},
    fetch code pc = some i → Loaded mem base (wordsOf code) →
    i ∈ code ∧ pc + i.size ≤ codeSize code ∧ Loaded mem (base + pc) i.words := by
  intro code
  induction code with
  | nil => intro _ _ _ h; cases h
  | cons j js ih =>
    intro base pc i h hl
    obtain ⟨h₀, h₁⟩ := loaded_cons.mp hl
    rw [codeSize_cons]
    cases pc with
    | zero => cases h; exact ⟨by simp, by omega, h₀⟩
    | succ pc =>
      simp only [fetch] at h
      split at h
      case isFalse => cases h
      rename_i hs
      obtain ⟨hm, hb, hw⟩ := ih h h₁
      refine ⟨by simp [hm], by omega, ?_⟩
      rwa [show base + j.size + (pc + 1 - j.size) = base + (pc + 1) by omega] at hw

private theorem land_spec {size pc base : Nat} {k : Int} (hb : base < 2 ^ 64) (hp : pc < 2 ^ 32)
    (hs : size < 2 ^ 32) :
    match land size pc k with
    | .inl q => q < size ∧ (base + pc + (Felt.ofInt k).val) % PRIME = base + q
    | .inr e => (base + pc + (Felt.ofInt k).val) % PRIME = e.pc base size := by
  unfold land
  by_cases h : 0 ≤ k ∧ pc + k.toNat < size
  · rw [ite_eq_left h]
    exact ⟨h.2, by rw [relJump_small (by omega) h.1 (by omega)]; omega⟩
  rw [ite_eq_right h]
  by_cases h : 0 ≤ k ∧ pc + k.toNat = size
  · rw [ite_eq_left h]
    show _ = base + size
    rw [relJump_small (by omega) h.1 (by omega)]; omega
  · rw [ite_eq_right h]; rfl

variable {c : Impl} {m : Meaning} {xs : List Int}

/-- The claim about the end of a run. -/
private def Ends (c : Impl) (m : Meaning) (xs : List Int) (mem : Memory) (s t : Registers) (p : Felt)
    (n : Nat) : Prop :=
  ∃ b w k, c.ways[b]? = some w ∧ (∃ e ∈ w.exits, t.pc = e.pc s.pc (codeSize c.code)) ∧
    t.ap = s.ap + w.apChange ∧ t.fp = s.fp ∧ n ≤ w.steps ∧ k ≤ w.checks ∧
    w.next.eval mem t = some (p + Felt.ofInt (k : Nat)) ∧
    (Checked (fun j => (mem (p.val + j)).getD 0) k →
      ∃ ys, w.outs.mapM (CellExpr.eval mem t) = some ys ∧ m.result xs b ys)

private theorem arrives_ends {mem : Memory} {s t u : Registers} {p : Felt} {e : Exit} {d n k used : Nat}
    (total : ∀ a, (mem a).isSome) (room : c.depth ≤ s.fp) (hw : c.wellFormed = true)
    (outside : ∀ w ∈ c.ways, ∀ e ∈ w.exits,
      ¬ InRange s.pc (codeSize c.code) (e.pc s.pc (codeSize c.code)))
    (hrc : c.rc.read mem s = some p) (hpc : t.pc = e.pc s.pc (codeSize c.code)) (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp)
    (h : (arrive c e d n used).Holds m xs (viewOf mem s p))
    (run : RunIn mem (InRange s.pc (codeSize c.code)) k t u) : Ends c m xs mem s u p (n + k) := by
  unfold arrive at h
  split at h
  case h_1 => exact h.elim
  rename_i b hb
  split at h
  case h_1 => exact h.elim
  rename_i w hbw
  split at h
  case isFalse => exact h.elim
  rename_i cost
  obtain ⟨rfl, hn, hk⟩ := cost
  split at h
  case h_2 => exact h.elim
  rename_i next ys hnext hys
  obtain ⟨pointer, h⟩ := h
  have found : w.exits.contains e = true := by
    obtain ⟨hlt, hc, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hb
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hbw
    rwa [hbw] at hc
  have mem_e : e ∈ w.exits := by simpa using found
  have mem_w : w ∈ c.ways := List.mem_of_getElem? hbw
  obtain ⟨rfl, rfl⟩ := run.stop (hpc ▸ outside w mem_w e mem_e)
  simp only [Impl.wellFormed, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨evalNext, evalOuts⟩ := view_outs total room (hw.1.1.2 w mem_w) hap hfp hys hnext
  refine ⟨b, w, used, hbw, ⟨e, mem_e, hpc⟩, hap, hfp, by omega, hk, ?_, fun hc => ⟨_, evalOuts, h hc⟩⟩
  rw [evalNext, pointer, view_entry, hrc]; rfl

private theorem tree_sound {mem : Memory} {s u : Registers} {p : Felt}
    (loaded : Loaded mem s.pc (wordsOf c.code)) (hpc : s.pc < 2 ^ 64) (hap : s.ap < 2 ^ 64)
    (room : c.depth ≤ s.fp) (total : ∀ a, (mem a).isSome) (hw : c.wellFormed = true)
    (outside : ∀ w ∈ c.ways, ∀ e ∈ w.exits,
      ¬ InRange s.pc (codeSize c.code) (e.pc s.pc (codeSize c.code)))
    (hrc : c.rc.read mem s = some p) (hout : ¬ InRange s.pc (codeSize c.code) u.pc) :
    ∀ (fuel pc d n used k : Nat) (t : Registers), n + fuel < 2 ^ 20 → d ≤ n * 4294967296 →
      t.pc = s.pc + pc → t.ap = s.ap + d → t.fp = s.fp →
      (explore c fuel pc d n used).Holds m xs (viewOf mem s p) →
      RunIn mem (InRange s.pc (codeSize c.code)) k t u → Ends c m xs mem s u p (n + k) := by
  have hw' := hw
  simp only [Impl.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw'
  obtain ⟨⟨⟨valid, -⟩, small⟩, -⟩ := hw'
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  | succ fuel ih =>
    intro pc d n used k t hf hd tpc tap tfp h run
    simp only [explore] at h
    split at h
    case isTrue hend =>
      exact arrives_ends total room hw outside hrc (by rw [tpc, hend]; rfl) tap tfp h run
    case isFalse =>
      split at h
      case h_1 => exact h.elim
      rename_i i hi
      obtain ⟨him, hbound, hwords⟩ := fetch_loaded hi loaded
      have hsize := i.size_pos
      obtain ⟨t', k', rfl, hstep, run'⟩ :=
        run.stepAt (by constructor <;> omega) hout (valid i him) (by rw [tpc]; exact hwords)
      have grow : d + incApBy i.incAp ≤ (n + 1) * 4294967296 := by
        have : incApBy i.incAp ≤ 1 := by unfold incApBy; split <;> decide
        clear hf hbound; omega
      have next : ∀ {d' used'}, d' ≤ (n + 1) * 4294967296 → t'.pc = t.pc + i.size → t'.ap = s.ap + d' →
          t'.fp = t.fp → (explore c fuel (pc + i.size) d' (n + 1) used').Holds m xs (viewOf mem s p) →
          Ends c m xs mem s u p (n + (k' + 1)) := by
        intro d' used' hd' e₁ e₂ e₃ h
        rw [show n + (k' + 1) = n + 1 + k' by omega]
        exact ih _ _ _ _ _ t' (by omega) hd' (by omega) e₂ (e₃.trans tfp) h run'
      have goes : ∀ {j : Int}, t'.pc = (t.pc + (Felt.ofInt j).val) % PRIME →
          t'.ap = t.ap + incApBy i.incAp → t'.fp = t.fp →
          (match land (codeSize c.code) pc j with
            | .inl q => explore c fuel q (d + incApBy i.incAp) (n + 1) used
            | .inr e => arrive c e (d + incApBy i.incAp) (n + 1) used).Holds m xs (viewOf mem s p) →
          Ends c m xs mem s u p (n + (k' + 1)) := by
        intro j e₁ e₂ e₃ h
        have spec := land_spec (k := j) hpc (show pc < 2 ^ 32 by omega) small
        rw [tpc] at e₁
        rw [show n + (k' + 1) = n + 1 + k' by omega]
        split at h
        · rename_i q hq
          rw [hq] at spec
          exact ih _ _ _ _ _ t' (by omega) grow (by rw [e₁]; exact spec.2) (by omega)
            (e₃.trans tfp) h run'
        · rename_i e he
          rw [he] at spec
          exact arrives_ends total room hw outside hrc (by rw [e₁]; exact spec) (by omega)
            (e₃.trans tfp) h run'
      simp only [Instr.Sem] at hstep
      split at h
      · rename_i a r hbody
        rw [hbody] at hstep
        obtain ⟨⟨x, hx, hr⟩, e₁, e₂, e₃⟩ := hstep
        split at h
        case h_1 => exact h.elim
        rename_i y hy
        refine next grow e₁ (by omega) e₃ (h ?_)
        rw [view_cell tap tfp, hx, ← view_value tap tfp hrc hy hr]; rfl
      · rename_i j a hbody
        rw [hbody] at hstep
        obtain ⟨x, hx, hz, hnz, e₂, e₃⟩ := hstep
        simp only [Tree.Holds, view_cell tap tfp, hx, Option.getD_some] at h
        by_cases zero : x = 0
        · exact next grow (hz zero) (by omega) e₃ (h.1 zero)
        · obtain ⟨v, hv, e₁⟩ := hnz zero
          simp only [DerefOrImm.eval, Option.some.injEq] at hv
          subst hv
          exact goes e₁ e₂ e₃ (h.2 zero)
      · rename_i j hbody
        rw [hbody] at hstep
        obtain ⟨v, hv, e₁, e₂, e₃⟩ := hstep
        simp only [DerefOrImm.eval, Option.some.injEq] at hv
        subst hv
        exact goes e₁ e₂ e₃ h
      · rename_i j hbody
        rw [hbody] at hstep
        obtain ⟨v, hv, e₁, e₂, e₃⟩ := hstep
        simp only [ResOperand.eval, Option.some.injEq] at hv
        subst hv
        split at h
        case isFalse => exact h.elim
        rename_i range
        obtain ⟨h₀, h₁⟩ := range
        refine next (d' := d + j.toNat) (by omega) e₁ ?_ e₃ h
        rw [e₂, tap, Felt.val_ofInt_of_nonneg h₀ (by rw [PRIME_eq]; omega), PRIME_eq]
        omega
      · exact h.elim

/-- **A proof about the tree is a proof about every run.** -/
theorem Computes.of_tree {tree : Tree} (hw : c.wellFormed = true) (ht : c.tree = tree)
    (h : ∀ (xs : List Int) (v : View), m.given xs →
      c.ins.map v.cell = xs.map Felt.ofInt → tree.Holds m xs v) : Computes c m := by
  subst ht
  have hf : c.code.length + 1 < 2 ^ 20 := by
    simp only [Impl.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.2
  intro mem s t n xs p loaded hpc hap room total outside hrc hins given run hout
  have values : c.ins.map ((viewOf mem s p).cell) = xs.map Felt.ofInt := by
    have all : ∀ (l : List CellRef) (zs : List Felt), l.mapM (CellRef.read mem s) = some zs →
        l.map ((viewOf mem s p).cell) = zs := by
      intro l
      induction l with
      | nil => intro zs h; simpa using h
      | cons a l ih =>
        intro zs h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨y, hy, ys, hys, rfl⟩ := h
        rw [List.map_cons, ih ys hys, view_entry, hy]; rfl
    exact all _ _ hins
  have done := tree_sound loaded hpc hap room total hw outside hrc hout _ 0 0 0 0 n s
    (by omega) (by omega) (by omega) (by omega) rfl (h xs (viewOf mem s p) given values) run
  simpa [Ends] using done

/-! ## Tactics for a generated goal -/

/-- The product of two small values does not wrap. -/
theorem mul_val {x y : Felt} {m n : Nat} (hx : x.val < m) (hy : y.val < n)
    (h : m * n ≤ 2 ^ 251) : (x * y).val = x.val * y.val := by
  have small : x.val * y.val < m * n := Nat.mul_lt_mul'' hx hy
  have prime := two_pow_251_lt_PRIME
  rw [Felt.val_mul, Nat.mod_eq_of_lt (by omega)]

theorem zero_val : (0 : Felt).val = 0 := rfl

/-- Computes the tree of concrete code. -/
macro "operation_tree" : tactic => `(tactic| conv => { lhs; cbv })

/-- Unfolds a goal about a tree and its two hypotheses, on the inputs and on their cells. -/
macro "operation_facts" "[" names:ident,* "]" "at" given:ident ins:ident : tactic => do
  let mut rules : Lean.Syntax.TSepArray `Lean.Parser.Tactic.simpLemma "," := ⟨#[]⟩
  for name in names.getElems do
    rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $name:ident))
  `(tactic|
    (simp only [$rules,*, List.map_cons, List.map_nil, View.cell, List.cons.injEq, and_true]
        at $ins:ident $given:ident
     simp only [$rules,*, Tree.Holds, View.cell, Term.value, List.map_cons, List.map_nil, Checked,
       true_and, and_true, false_implies, implies_true, Int.ofNat_eq_natCast, Int.cast_ofNat_Int,
       $ins:ident]))

/-! ### Sums and differences modulo the prime -/

/-- The value of an integer in the field. `omega` reads it as one unknown number. -/
@[irreducible] def image (i : Int) : Nat := (Felt.ofInt i).val

/-- `a % PRIME`. `omega` reads it as one unknown number. -/
@[irreducible] def wrap (a : Nat) : Nat := a % PRIME

theorem to_image (i : Int) : (Felt.ofInt i).val = image i := by rw [image]

theorem wrap_add (a b : Felt) : (a + b).val = wrap (a.val + b.val) := by rw [Felt.val_add, wrap]

theorem wrap_sub (a b : Felt) : (a - b).val = wrap (PRIME - b.val + a.val) := by
  rw [Felt.val_sub, wrap]

theorem wrap_mul (a b : Felt) : (a * b).val = wrap (a.val * b.val) := by rw [Felt.val_mul, wrap]

theorem image_same {i : Int} (h : 0 ≤ i ∧ i < PRIME) : image i = i.toNat := by
  rw [image, Felt.val_ofInt_of_nonneg h.1 h.2]

theorem image_below {i : Int} (h : -(PRIME : Int) ≤ i ∧ i < 0) : image i = (PRIME + i).toNat := by
  rw [image, Felt.val_ofInt_of_neg h.2 h.1]

theorem wrap_same {a : Nat} (h : a < PRIME) : wrap a = a := by rw [wrap, Nat.mod_eq_of_lt h]

theorem wrap_next {a : Nat} (h : PRIME ≤ a ∧ a < 2 * PRIME) : wrap a = a - PRIME := by
  rw [wrap, Nat.mod_eq_sub_mod h.1, Nat.mod_eq_of_lt (by omega)]

/-- Two cases for an integer of either sign. -/
theorem image_cases {i : Int} {x : Nat} {goal : Prop} (_ : x = image i)
    (h : -(PRIME : Int) ≤ i ∧ i < PRIME) (same : 0 ≤ i ∧ i < PRIME → goal)
    (below : -(PRIME : Int) ≤ i ∧ i < 0 → goal) : goal :=
  if low : 0 ≤ i then same ⟨low, h.2⟩ else below ⟨h.1, by omega⟩

/-- Two cases for a value below twice the prime. -/
theorem wrap_cases {a x : Nat} {goal : Prop} (_ : x = wrap a) (h : a < 2 * PRIME)
    (same : a < PRIME → goal) (next : PRIME ≤ a ∧ a < 2 * PRIME → goal) : goal :=
  if low : a < PRIME then same low else next ⟨by omega, h⟩

/-- Removes each `image` and `wrap` for which `omega` can decide the case. -/
macro "operation_reduce" : tactic => `(tactic|
  repeat (simp (disch := omega) only [image_same, image_below, wrap_same, wrap_next,
    Int.reduceToNat] at *))

/-- Finishes a goal without products of two unknown cells.

`omega` could decide each path at once, but every reduction modulo the prime multiplies the cases, so it
takes too long for a path with a few sums. Here `simp` removes a reduction where `omega` shows that the
operand is below the prime or in the next interval. Each one that goes gives a bound for the next. If that is
not enough, one more reduction gets a goal for each of its two cases. -/
macro "operation_linear" : tactic => `(tactic|
  (repeat' first | apply And.intro | intro _
   all_goals
     first
     | exact True.intro
     | (simp only [Fin.ext_iff, ne_eq, zero_val, to_image, wrap_add, wrap_sub, wrap_mul] at *
        have prime := PRIME_eq
        repeat (with_reducible cases ‹_ ∧ _›)
        operation_reduce
        repeat' first
          | omega
          | (apply image_cases
             · with_reducible assumption
             · omega
             all_goals (intro _; operation_reduce))
          | (apply wrap_cases
             · with_reducible assumption
             · omega
             all_goals (intro _; operation_reduce))
        done)
     | (simp only [Fin.ext_iff, ne_eq, Felt.val_add, Felt.val_sub, Felt.val_mul, Felt.val_ofInt,
          zero_val, PRIME_eq, Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat] at *
        have prime := PRIME_eq
        omega)))

end HairyCairoSpec.Refine.Operation
