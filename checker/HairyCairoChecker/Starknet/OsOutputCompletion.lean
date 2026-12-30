import HairyCairoChecker.Starknet.OsObserved
import HairyCairoChecker.Starknet.OsTraceExtension

/-! # An output-only extension of a relocated PIE

The reference reader proposes an array. Compare it with the untouched
image, independently of how it was constructed. Every change must fill
an absent output of an ordinary builtin. An observed zero is a value.
All original CPU reads must already work on the untouched array.
-/

namespace HairyCairoChecker.V1.OsOutputCompletion

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Sierra
open HairyCairoSpec.Casm (Registers)
open OsObserved (Schedule sparse)

/-- The four numerical kinds with separate input and output cells. -/
def kind : Builtin → Trust.Kind
  | .pedersen => .pedersen
  | .poseidon => .poseidon
  | .bitwise => .bitwise
  | .ecOp => .ecOp

/-- A cell in a complete record, after all its inputs. -/
def Lane (t : Schedule) (a : Nat) (op : Builtin) : Prop :=
  let r := t.segment (kind op)
  r.base.val ≤ a ∧ a < r.stop.val ∧ (r.stop.val - r.base.val) % op.width = 0 ∧
    op.inputs ≤ (a - r.base.val) % op.width

/-- Decide the bounds and slot offset together. -/
instance (t : Schedule) (a : Nat) (op : Builtin) : Decidable (Lane t a op) := by
  unfold Lane
  infer_instance

/-- Check a single cell, permitting no deletion or replacement. -/
def cell (t : Schedule) (a : Nat) (before after : Option Felt) : Bool :=
  match before, after with
  | none, some _ => [Builtin.pedersen,.poseidon,.bitwise,.ecOp].any fun op => decide (Lane t a op)
  | _, _ => before == after

private def scan (t : Schedule) (x y : Array (Option Felt)) : Nat → Bool
  | 0 => true
  | n+1 => cell t n x[n]?.join y[n]?.join && scan t x y n

/-- Compare arrays of identical extent, including unassigned cells.
The length bound prevents any wrap through a field alias. -/
def check (t : Schedule) (x y : Array (Option Felt)) : Bool :=
  x.size == y.size && decide (x.size < PRIME) && scan t x y x.size

variable {x y : Array (Option Felt)} {t : Schedule} {a : Nat}

private theorem every {n : Nat} (ok : scan t x y n = true) (lt : a < n) :
    cell t a x[a]?.join y[a]?.join = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at ok
    by_cases eq : a = n
    · subst a; exact ok.1
    · exact ih ok.2 (by omega)

private theorem at_cell (ok : check t x y = true) (a : Nat) :
    cell t (a % PRIME) (sparse x a) (sparse y a) = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  by_cases lt : a % PRIME < x.size
  · exact every ok.2 lt
  have bound : ¬ a % PRIME < y.size := by rw [← ok.1.1]; exact lt
  simp [sparse, Array.getElem?_eq_none (Nat.le_of_not_gt lt),
    Array.getElem?_eq_none (Nat.le_of_not_gt bound), cell]

/-- Every changed address has a new value, was empty, and is in an
output lane of a whole, in-bounds record. -/
theorem changed (ok : check t x y = true) (neq : sparse x a ≠ sparse y a) :
    sparse x a = none ∧ ∃ v op, sparse y a = some v ∧ Lane t (a % PRIME) op := by
  have checked := at_cell ok a
  cases hx : sparse x a with
  | none =>
    cases hy : sparse y a with
    | none => exact False.elim (neq (hx.trans hy.symm))
    | some v =>
      rw [hx,hy] at checked
      obtain ⟨op,_,valid⟩ := List.any_eq_true.mp checked
      exact ⟨rfl,v,op,rfl,of_decide_eq_true valid⟩
  | some v =>
    rw [hx] at checked
    cases hy : sparse y a <;> rw [hy] at checked <;>
      exact False.elim (neq ((hx.trans (beq_iff_eq.mp checked)).trans hy.symm))

/-- No committed cell can be changed by the proposed completion. -/
theorem extendsSparse (ok : check t x y = true) : (sparse x).Le (sparse y) := by
  intro i v found
  by_cases eq : sparse x i = sparse y i
  · exact eq.symm.trans found
  · exact absurd (found.symm.trans (changed ok eq).1) (by simp)

/-- A successful check of the original CPU bytes supplies the check for
the exact proposed array, regardless of the reference implementation. -/
theorem replay {tr : Nat → Registers} {n : Nat}
    (ok : check t x y = true) (cpu : OsTrace.mismatch (sparse x) tr 0 n = none) :
    OsTrace.mismatch (sparse y) tr 0 n = none :=
  OsTraceExtension.replay (extendsSparse ok) cpu

/-- The class theorem's total memory agrees with every original observation. -/
theorem total (ok : check t x y = true) (d : Felt) :
    (sparse x).Le (OsTrace.complete y d) :=
  fun i v found => OsObserved.extendsImage i v (extendsSparse ok i v found)

end HairyCairoChecker.V1.OsOutputCompletion
