import HairyCairoSpec.Refine.Choice
import HairyCairoSpec.Refine.Test
import HairyCairoSpec.Refine.Libfuncs.Mem

/-! # Reading entry-relative equations

These lemmas turn assertion facts into equalities of field elements or reads of
specific heap cells. Subtraction in particular is a reversed addition in CASM.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A temporary, numbered from zero at the original ap. -/
abbrev tmp (i : Nat) : CellRef := ⟨.ap, i⟩

/-- Read any reserved temporary from the same total memory as the run.
Its value is arbitrary until constrained by later assertions. -/
theorem read_tmp {mem : Memory} (s : Registers) (i : Nat) (total : ∀ a, (mem a).isSome) :
    ∃ x, (tmp i).read mem s = some x := by
  rw [read_ap mem s i (by omega)]
  exact Option.isSome_iff_exists.mp (total _)

/-- A single dereferenced input. -/
theorem inputCell {mem : Memory} {s : Registers} {r : RefExpr} {c : CellRef}
    {rs : List RefExpr} {vs : List Value} (hr : r.asDeref = some c)
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ x xs, c.read mem s = some x ∧ evalRefs mem s rs = some xs ∧ vs = [x] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  rw [RefExpr.eval_asDeref hr] at hv
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨x, xs, hx, hxs, rfl⟩

/-- A single cell input or an immediate. -/
theorem inputOperand {mem : Memory} {s : Registers} {r : RefExpr} {c : DerefOrImm}
    {rs : List RefExpr} {vs : List Value} (hr : r.asDerefOrImm = some c)
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ x xs, c.eval mem s = some x ∧ evalRefs mem s rs = some xs ∧ vs = [x] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  rw [RefExpr.eval_asDerefOrImm hr] at hv
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨x, xs, hx, hxs, rfl⟩

/-- A pointer with a static offset, including the offset-zero case. -/
theorem inputBuffer {mem : Memory} {s : Registers} {r : RefExpr} {c : CellRef} {k : Nat}
    {rs : List RefExpr} {vs : List Value} (hr : r.asBuffer = some (c, k))
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ p xs, c.read mem s = some p ∧ evalRefs mem s rs = some xs ∧
      vs = [p + Felt.ofInt k] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  obtain ⟨p, hp, rfl⟩ := RefExpr.eval_asBuffer hr hv
  exact ⟨p, xs, hp, hxs, rfl⟩

/-- The encoded assertion for x = y - z. -/
def diff (x y : CellRef) (z : DerefOrImm) (inc : Bool := true) : Check :=
  ⟨y, .binOp .add x z, inc⟩

/-- The encoded assertion for x = y + z. -/
def plus (x y : CellRef) (z : DerefOrImm) (inc : Bool := true) : Check :=
  ⟨x, .binOp .add y z, inc⟩

/-- The encoded assertion for x = y * z. -/
def times (x y : CellRef) (z : DerefOrImm) (inc : Bool := true) : Check :=
  ⟨x, .binOp .mul y z, inc⟩

/-- Assert equality to the cell at offset k in a buffer. -/
def atPtr (x p : CellRef) (k : Nat) (inc : Bool := false) : Check :=
  ⟨x, .doubleDeref p k, inc⟩

variable {mem : Memory} {s : Registers} {x y p : CellRef} {z : DerefOrImm}
  {X Y Z P : Felt} {inc : Bool} {k : Nat}

theorem read_diff (h : (diff x y z inc).Holds mem s)
    (hy : y.read mem s = some Y) (hz : z.eval mem s = some Z) :
    x.read mem s = some (Y - Z) := by
  simp only [Check.Holds, diff, hy, ResOperand.eval, Option.bind_eq_some_iff, hz,
    Option.map_some, Option.some.injEq, Operation.apply] at h
  obtain ⟨_, rfl, v, hv, rfl⟩ := h
  rw [Felt.add_sub_cancel, hv]

theorem read_plus (h : (plus x y z inc).Holds mem s)
    (hy : y.read mem s = some Y) (hz : z.eval mem s = some Z) :
    x.read mem s = some (Y + Z) := by
  simpa [Check.Holds, plus, hy, ResOperand.eval, hz, Operation.apply] using h

theorem read_times (h : (times x y z inc).Holds mem s)
    (hy : y.read mem s = some Y) (hz : z.eval mem s = some Z) :
    x.read mem s = some (Y * Z) := by
  simpa [Check.Holds, times, hy, ResOperand.eval, hz, Operation.apply] using h

theorem read_imm {i : Int} (h : Check.Holds mem s ⟨x, .imm i, inc⟩) :
    x.read mem s = some (Felt.ofInt i) := by
  simpa [Check.Holds, ResOperand.eval] using h

theorem read_atPtr (h : (atPtr x p k inc).Holds mem s)
    (hp : p.read mem s = some P) (hx : x.read mem s = some X) :
    mem (P.val + k) = some X := by
  simp only [Check.Holds, atPtr, hx, Option.some.injEq, ResOperand.eval, hp, Option.bind_some,
    addr_eq (show 0 ≤ (P.val : Int) + k by omega)] at h
  simpa [show ((P.val : Int) + k).toNat = P.val + k by omega] using h

theorem check_bound {vs : List Value} {sem : LibfuncSem} {ins : List RefExpr} {n j : Nat}
    (e : Entry mem s sem ins vs (some (p, k)) n) (hp : p.read mem s = some P)
    (h : (atPtr x p j inc).Holds mem s) (hx : x.read mem s = some X)
    (lt : j < k + n := by omega) : X.val < 2 ^ 128 :=
  e.checked p k rfl P hp j lt X (read_atPtr h hp hx)

/-- Range-check pointer advanced by one. -/
def rcNext (p : CellRef) (k : Nat) : RefExpr := [.binOp .add p (.imm (k + 1))]

theorem rcNext_eval (hp : p.read mem s = some P) :
    (rcNext p k).eval mem s = some [P + Felt.ofInt k + 1] := by
  simp [rcNext, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hp,
    Felt.add_assoc', Felt.ofInt_succ]

/-- An input list that starts with a range-check pointer and two cells. -/
theorem inputs_rc {rrc ra rb : RefExpr} {rc a b : CellRef} {vs : List Value}
    (hrc : rrc.asBuffer = some (rc, k)) (ha : ra.asDeref = some a) (hb : rb.asDeref = some b)
    (h : evalRefs mem s [rrc, ra, rb] = some vs) :
    ∃ p x y, rc.read mem s = some p ∧ a.read mem s = some x ∧ b.read mem s = some y ∧
      vs = [[p + Felt.ofInt k], [x], [y]] := by
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hrc h
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, h₃, rfl⟩ := inputCell hb h₂
  cases h₃
  exact ⟨p, x, y, hp, hx, hy, rfl⟩

theorem cell_eval (h : x.read mem s = some X) : RefExpr.eval mem s [.deref x] = some [X] := by
  simp [RefExpr.eval, CellExpr.eval, h]

/-- The advanced range-check pointer and one result. -/
theorem outs_rc {r : RefExpr} {v : Value} (hp : p.read mem s = some P) (hr : r.eval mem s = some v) :
    evalRefs mem s [rcNext p k, r] = some [[P + Felt.ofInt k + 1], v] :=
  evalRefs_cons.mpr ⟨_, _, rcNext_eval hp, evalRefs_cons.mpr ⟨_, _, hr, rfl, rfl⟩, rfl⟩

end HairyCairoSpec.Refine
