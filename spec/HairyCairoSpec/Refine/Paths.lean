import HairyCairoSpec.Refine.Block

/-! # Instruction sequences with entry-relative operands

Most libfuncs write temporary cells starting at the original ap. Stating all
assertions and output references relative to that same ap makes the arithmetic
independent of instruction scheduling. Assembly shifts each operand by the
number of preceding increments. The lemmas below derive the entry-relative
equations from VM runs of the resulting instructions, including exact step and
register changes. No value is assumed for a cell supplied by a hint.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- One equality, with operands relative to the fragment entry. -/
structure Check where
  /-- Left-hand cell. -/
  lhs : CellRef
  /-- Right-hand side of the assertion. -/
  rhs : ResOperand
  /-- Increment ap after this equality. -/
  inc : Bool

/-- Offset every ap-based operand of an assertion. -/
def adjust (d : Nat) : ResOperand → ResOperand
  | .deref c => .deref (c.shift d)
  | .imm v => .imm v
  | .doubleDeref c k => .doubleDeref (c.shift d) k
  | .binOp op c b => .binOp op (c.shift d) (b.shift d)

theorem eval_adjust {mem : Memory} {s t : Registers} {d : Nat}
    (ap : t.ap = s.ap + d) (fp : t.fp = s.fp) (r : ResOperand) :
    (adjust d r).eval mem t = r.eval mem s := by
  cases r <;> simp [adjust, ResOperand.eval, CellRef.read_shift ap fp,
    DerefOrImm.eval_shift ap fp]

theorem evalRefs_shift {mem : Memory} {s t : Registers} {d : Nat}
    (ap : t.ap = s.ap + d) (fp : t.fp = s.fp) (rs : List RefExpr) :
    evalRefs mem t (rs.map (RefExpr.shift d)) = evalRefs mem s rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [evalRefs, List.map_cons, List.mapM_cons] at *
    rw [RefExpr.eval_shift ap fp, ih]

/-- Assemble one assertion after d increments of ap. -/
def Check.emit (q : Check) (d : Nat) : Instr :=
  ⟨.assertEq (q.lhs.shift d) (adjust d q.rhs), q.inc⟩

/-- Both sides are defined and equal. -/
def Check.Holds (mem : Memory) (s : Registers) (q : Check) : Prop :=
  ∃ x, q.lhs.read mem s = some x ∧ q.rhs.eval mem s = some x

/-- A list of assertions with no internal jumps. -/
abbrev Checks := List Check

/-- Assemble the whole block starting after d increments. -/
def Checks.emit (d : Nat) : Checks → List Instr
  | [] => []
  | q :: qs => q.emit d :: Checks.emit (d + incApBy q.inc) qs

/-- The conjunction of all the block's equations, in the original frame. -/
def Checks.Holds (mem : Memory) (s : Registers) : Checks → Prop
  | [] => True
  | q :: qs => q.Holds mem s ∧ Checks.Holds mem s qs

theorem Checks.holds_append_iff (mem : Memory) (s : Registers) (qs rs : Checks) :
    (qs ++ rs).Holds mem s ↔ qs.Holds mem s ∧ rs.Holds mem s := by
  induction qs with
  | nil => simp [Checks.Holds]
  | cons q qs ih => simp only [List.cons_append, Checks.Holds, ih, and_assoc]

theorem Checks.holds_append {mem : Memory} {s : Registers} {xs ys : Checks}
    (h : (xs ++ ys).Holds mem s) : xs.Holds mem s ∧ ys.Holds mem s := by
  exact (Checks.holds_append_iff mem s xs ys).mp h

theorem Checks.isAssert (qs : Checks) (d : Nat) :
    (qs.emit d).all Instr.isAssert = true := by
  induction qs generalizing d with
  | nil => rfl
  | cons q qs ih => simp [Checks.emit, Check.emit, Instr.isAssert, ih]

theorem Checks.of_run {mem : Memory} {s t : Registers} {d : Nat} {qs : Checks}
    (ap : t.ap = s.ap + d) (fp : t.fp = s.fp) (h : AssertsHold mem (qs.emit d) t) :
    qs.Holds mem s := by
  induction qs generalizing t d with
  | nil => exact trivial
  | cons q qs ih =>
    rw [Checks.emit, AssertsHold] at h
    refine ⟨?_, ih (t := t.afterAssert (q.emit d)) (d := d + incApBy q.inc) ?_ fp h.2⟩
    · simpa only [AssertHolds, Check.emit, CellRef.read_shift ap fp, eval_adjust ap fp,
        Check.Holds] using h.1
    · simp [Registers.afterAssert, Check.emit, ap, Nat.add_assoc]

/-- Entry facts available to an arithmetic proof. The optional buffer is the
base register and previously consumed offset of the range-check builtin. -/
structure Entry (mem : Memory) (s : Registers) (sem : LibfuncSem) (ins : List RefExpr)
    (vs : List Value) (rc : Option (CellRef × Nat)) (uses : Nat) : Prop where
  /-- The exact inputs. -/
  inputs : evalRefs mem s ins = some vs
  /-- Sierra's input typing. -/
  typed : sem.pre vs
  /-- Only the declared cells have range-check guarantees. -/
  checked : ∀ cell k, rc = some (cell, k) → ∀ p, cell.read mem s = some p →
    RcValid mem p (k + uses)
  /-- The same total-memory assumption as the enclosing refinement. -/
  total : ∀ a, (mem a).isSome

theorem Compiled.Setting.entry {c : Compiled} {sem : LibfuncSem} {ins : List RefExpr}
    {mem : Memory} {s : Registers} {vs : List Value} (hs : c.Setting sem ins mem s vs) :
    Entry mem s sem ins vs c.rcBase (c.rcUses.eval mem s) :=
  ⟨hs.inputs, hs.typed, hs.rc, hs.total⟩

/-- Existence of output values evaluated in the original frame. -/
def Result (mem : Memory) (s : Registers) (sem : LibfuncSem) (branch : Nat)
    (vs : List Value) (outs : List RefExpr) : Prop :=
  ∃ ws, evalRefs mem s outs = some ws ∧ sem.rel branch vs ws

/-- A straight-line implementation, including exact steps and shifted outputs. -/
def linear (qs : Checks) (outs : List RefExpr)
    (rc : Option (CellRef × Nat) := none) (uses : Nat := 0) : Option Compiled :=
  let code := qs.emit 0
  let d := apIncs code
  if code.all Instr.valid then
    some ⟨code, [⟨.fallthrough, d, code.length, outs.map (RefExpr.shift d)⟩], uses, rc⟩
  else none

theorem linear_at {qs : Checks} {outs ins : List RefExpr} {sem : LibfuncSem} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : Nat} (h : linear qs outs rc uses = some c)
    {mem : Memory} {s t : Registers} {n : Nat} {vs : List Value}
    (hs : c.Setting sem ins mem s vs) (run : RunIn mem (InRange s.pc c.size) n s t)
    (exit : ¬ InRange s.pc c.size t.pc)
    (proof : Entry mem s sem ins vs rc uses → qs.Holds mem s → Result mem s sem 0 vs outs) :
    ∃ b ws, c.Outcome sem mem s t n vs b ws := by
  simp only [linear] at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  obtain ⟨holds, m, rfl, rest⟩ := RunIn.asserts (qs.isAssert 0) valid hs.loaded
    (fun j hj => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩) run exit
  have stop : ¬ InRange s.pc (codeSize (qs.emit 0)) (s.afterAsserts (qs.emit 0)).pc := by
    simp [InRange, Registers.afterAsserts_pc]
  obtain ⟨rfl, rfl⟩ := rest.stop stop
  obtain ⟨ws, hws, rel⟩ := proof hs.entry (Checks.of_run rfl rfl holds)
  refine ⟨0, ws, _, rfl, Registers.afterAsserts_pc _ _, Registers.afterAsserts_ap _ _,
    Registers.afterAsserts_fp _ _, rfl, ?_, rel⟩
  exact (evalRefs_shift (Registers.afterAsserts_ap _ _) (Registers.afterAsserts_fp _ _) outs).trans hws

theorem linear_sound {qs : Checks} {outs ins : List RefExpr} {sem : HeapSem} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : Nat} (h : linear qs outs rc uses = some c)
    (proof : ∀ mem s vs, Entry mem s (sem mem) ins vs rc uses →
      qs.Holds mem s → Result mem s (sem mem) 0 vs outs) :
    c.ImplementsH sem ins := by
  intro mem s t n vs hs run exit
  exact linear_at h hs run exit (proof mem s vs)

end HairyCairoSpec.Refine
