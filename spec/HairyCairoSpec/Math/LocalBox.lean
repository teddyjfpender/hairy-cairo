/-! # Simultaneous initialization from an unboxed value

A stored value is an ordered sequence of cells. No interpretation of
the pointer as ownership, or of other memory outside the two extents,
is implicit in this copy.
-/

namespace HairyCairoSpec.Math.LocalBox

/-- A contiguous destination and a pointer below FP. -/
structure Access where
  /-- Total cells reserved in this frame. -/
  frame : Nat
  /-- Initial destination offset from FP. -/
  slot : Nat
  /-- Number of cells in the nominal payload. -/
  width : Nat
  /-- Distance from FP to the cell containing the source pointer. -/
  depth : Nat
  deriving DecidableEq, Repr

/-- Keep the pointer below saved FP and return PC. -/
abbrev Fits (a : Access) :=
  1 < a.width ∧ a.slot + a.width ≤ a.frame ∧ a.frame < 2^15 ∧
    3 ≤ a.depth ∧ a.depth ≤ 2^15

/-- Explicit address assumptions. The nonoverlapping source is above
the current stack. Both complete intervals are in the address space. -/
abbrev Placed (a : Access) (pc ap fp heap : Nat) :=
  pc + a.width + a.depth ≤ fp ∧ fp + a.frame ≤ ap ∧ ap ≤ heap ∧ heap + a.width < 2^64

theorem separate {a : Access} {pc ap fp heap i j : Nat} (fit : Fits a)
    (placed : Placed a pc ap fp heap) (di : i < a.width) (sj : j < a.width) :
    pc+i < fp-a.depth ∧ fp-a.depth < fp+a.slot+i ∧ fp+a.slot+i < heap+j ∧ heap+j < 2^64 := by
  unfold Fits at fit
  unfold Placed at placed
  omega

/-- The initialized value has all original cells in order. -/
def result {α : Type} (id : Nat) (xs : List α) : Nat × List (Nat × List α) := (0, [(id,xs)])

/-- One one-word assertion per cell. -/
def transfer (a : Access) (pc ap fp : Nat) : Nat × Nat × Nat × Nat :=
  (pc + a.width, ap, fp, a.width)

end HairyCairoSpec.Math.LocalBox
