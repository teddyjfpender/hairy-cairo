import HairyCairoSpec.Casm.Run

/-! # Reference expressions

Between statements, the compiler does not keep Sierra variables in fixed cells: it keeps a
*reference expression* per variable, a list of cell expressions (one per cell of the variable's
type) that evaluate to the variable's value in the current VM state. This mirrors upstream
`cairo-lang-casm-2.19.6/src/cell_expression.rs` (`CellExpression`) and
`cairo-lang-sierra-to-casm-2.19.6/src/references.rs` (`ReferenceExpression`).

The meaning of a reference is `RefExpr.eval mem s`: the values its cells hold in memory `mem`
at registers `s`. Because memory is write-once (`Casm/Memory.lean`), a reference keeps its value
across any code that leaves `fp` alone, once its `ap`-based offsets are shifted by the `ap` change
(`CellExpr.eval_applyApChange`). This is the whole frame rule of the refinement.

A deferred quotient is defined exactly when its divisor has a checked inverse. The store
instruction asserts multiplication in reverse. `CellExpr.div_eq_of_mul` proves the stored
cell is the quotient whenever the reference has a value.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- Upstream `CellOperator`. -/
inductive CellOp where
  /-- `a + b`. -/
  | add
  /-- `a - b`. -/
  | sub
  /-- `a * b`. -/
  | mul
  /-- `a / b` with a checked inverse. -/
  | div
  deriving DecidableEq, Repr

/-- Upstream `CellExpression`. -/
inductive CellExpr where
  /-- `[c]`. -/
  | deref (c : CellRef)
  /-- `[[c] + off]`. -/
  | doubleDeref (c : CellRef) (off : Int)
  /-- A constant. -/
  | imm (v : Int)
  /-- `[a] op b`. -/
  | binOp (op : CellOp) (a : CellRef) (b : DerefOrImm)
  deriving DecidableEq, Repr

/-- A variable's location: one cell expression per cell of its type. -/
abbrev RefExpr := List CellExpr

/-- A variable's value: one field element per cell. -/
abbrev Value := List Felt

/-- Value of a cell expression. -/
def CellExpr.eval (mem : Memory) (s : Registers) : CellExpr → Option Felt
  | .deref c => c.read mem s
  | .doubleDeref c k => (c.read mem s).bind fun p => (Casm.addr p.val k).bind mem
  | .imm v => some (Felt.ofInt v)
  | .binOp .add a b => (a.read mem s).bind fun x => (b.eval mem s).map (x + ·)
  | .binOp .sub a b => (a.read mem s).bind fun x => (b.eval mem s).map (x - ·)
  | .binOp .mul a b => (a.read mem s).bind fun x => (b.eval mem s).map (x * ·)
  | .binOp .div a b => (a.read mem s).bind fun x => (b.eval mem s).bind (Felt.div? x)

/-- A reversed multiplication assertion identifies the value of a defined quotient. -/
theorem CellExpr.div_eq_of_mul {mem : Memory} {s : Registers} {a : CellRef} {b : DerefOrImm}
    {y d v : Felt} (ha : a.read mem s = some (y * d)) (hb : b.eval mem s = some d)
    (hv : (CellExpr.binOp .div a b).eval mem s = some v) : y = v := by
  simp only [CellExpr.eval, ha, hb, Option.bind_some] at hv
  exact Felt.div?_of_product hv

/-- Refuse a statically zero divisor, including non-canonical encodings of zero. The value of a
dynamic divisor is checked by reference evaluation at the program point. -/
def validDivisor : DerefOrImm → Bool
  | .imm n => Felt.ofInt n != 0
  | .deref _ => true

/-- Value of a reference. -/
def RefExpr.eval (mem : Memory) (s : Registers) (r : RefExpr) : Option Value :=
  r.mapM (CellExpr.eval mem s)

/-- Values of a list of references. -/
def evalRefs (mem : Memory) (s : Registers) (rs : List RefExpr) : Option (List Value) :=
  rs.mapM (RefExpr.eval mem s)

/-! ## `ap` changes -/

end HairyCairoSpec.Refine

namespace HairyCairoSpec.Casm

/-- Shifts an `ap`-based cell by an `ap` increase of `d`. -/
def CellRef.shift (d : Nat) (c : CellRef) : CellRef :=
  match c.register with
  | .ap => ⟨.ap, c.offset - d⟩
  | .fp => c

/-- Shifts a cell or immediate. -/
def DerefOrImm.shift (d : Nat) : DerefOrImm → DerefOrImm
  | .deref c => .deref (c.shift d)
  | .imm v => .imm v

theorem CellRef.addr_shift {s t : Registers} {d : Nat} (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp)
    (c : CellRef) : (c.shift d).addr t = c.addr s := by
  rcases c with ⟨r, o⟩
  cases r
  · simp only [CellRef.shift, CellRef.addr, Registers.base, Casm.addr, hap]
    congr 1 <;> simp <;> omega
  · simp [CellRef.shift, CellRef.addr, Registers.base, hfp]

theorem CellRef.read_shift {mem : Memory} {s t : Registers} {d : Nat} (hap : t.ap = s.ap + d)
    (hfp : t.fp = s.fp) (c : CellRef) : (c.shift d).read mem t = c.read mem s := by
  simp [CellRef.read, CellRef.addr_shift hap hfp]

theorem DerefOrImm.eval_shift {mem : Memory} {s t : Registers} {d : Nat} (hap : t.ap = s.ap + d)
    (hfp : t.fp = s.fp) (b : DerefOrImm) : (b.shift d).eval mem t = b.eval mem s := by
  cases b <;> simp [DerefOrImm.shift, DerefOrImm.eval, CellRef.read_shift hap hfp]

end HairyCairoSpec.Casm

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- Upstream `ApplyApChange::apply_known_ap_change` on a cell expression. -/
def CellExpr.shift (d : Nat) : CellExpr → CellExpr
  | .deref c => .deref (c.shift d)
  | .doubleDeref c k => .doubleDeref (c.shift d) k
  | .imm v => .imm v
  | .binOp op a b => .binOp op (a.shift d) (b.shift d)

/-- Shifts every cell of a reference. -/
def RefExpr.shift (d : Nat) (r : RefExpr) : RefExpr := r.map (CellExpr.shift d)

/-- **Frame rule.** After `ap` grows by `d` with `fp` unchanged, the shifted expression has the
value the original had. -/
theorem CellExpr.eval_shift {mem : Memory} {s t : Registers} {d : Nat} (hap : t.ap = s.ap + d)
    (hfp : t.fp = s.fp) (e : CellExpr) : (e.shift d).eval mem t = e.eval mem s := by
  cases e with
  | deref c => simp [CellExpr.shift, CellExpr.eval, CellRef.read_shift hap hfp]
  | doubleDeref c k => simp [CellExpr.shift, CellExpr.eval, CellRef.read_shift hap hfp]
  | imm v => rfl
  | binOp op a b =>
    cases op <;> simp [CellExpr.shift, CellExpr.eval, CellRef.read_shift hap hfp,
      DerefOrImm.eval_shift hap hfp]

theorem RefExpr.eval_shift {mem : Memory} {s t : Registers} {d : Nat} (hap : t.ap = s.ap + d)
    (hfp : t.fp = s.fp) (r : RefExpr) : (r.shift d).eval mem t = r.eval mem s := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    simp only [RefExpr.shift, RefExpr.eval, List.map_cons, List.mapM_cons] at *
    rw [CellExpr.eval_shift hap hfp, ih]

/-! ## Shapes the templates accept -/

/-- The single cell of a one-cell reference, if it is `[c]`. -/
def RefExpr.asDeref : RefExpr → Option CellRef
  | [.deref c] => some c
  | _ => none

/-- The single cell of a one-cell reference, if it is `[c]` or an immediate. -/
def RefExpr.asDerefOrImm : RefExpr → Option DerefOrImm
  | [.deref c] => some (.deref c)
  | [.imm v] => some (.imm v)
  | _ => none

/-- Upstream `to_buffer`: a one-cell reference `[c]` or `[c] + k` with `k ≥ 0`, as `(c, k)`. -/
def RefExpr.asBuffer : RefExpr → Option (CellRef × Nat)
  | [.deref c] => some (c, 0)
  | [.binOp .add c (.imm k)] => if 0 ≤ k then some (c, k.toNat) else none
  | _ => none

theorem RefExpr.eval_asDeref {mem : Memory} {s : Registers} {r : RefExpr} {c : CellRef}
    (h : r.asDeref = some c) : r.eval mem s = (c.read mem s).map ([·]) := by
  unfold RefExpr.asDeref at h
  split at h <;> cases h
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval]
  cases c.read mem s <;> rfl

theorem RefExpr.eval_asDerefOrImm {mem : Memory} {s : Registers} {r : RefExpr} {b : DerefOrImm}
    (h : r.asDerefOrImm = some b) : r.eval mem s = (b.eval mem s).map ([·]) := by
  unfold RefExpr.asDerefOrImm at h
  split at h <;> cases h
  · simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval, DerefOrImm.eval]
    rename_i c
    cases c.read mem s <;> rfl
  · rfl

end HairyCairoSpec.Refine
