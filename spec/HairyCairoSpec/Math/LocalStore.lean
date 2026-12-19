/-! # Initializing one local from a stack cell

The opaque token denotes a reservation, with no readable payload. A store
constrains its cell to equal the source, and returns the original nominal
type. Across a branch the token either survives or is consumed exactly once.
-/

namespace HairyCairoSpec.Math.LocalStore

/-- Single-cell initialization from an AP-relative source. -/
def version := "hc-math/local-store/v1"

/-- Slot and source positions in cells. -/
structure Access where
  /-- Size of the reserved frame. -/
  frame : Nat
  /-- Slot relative to FP. -/
  slot : Nat
  /-- Positive distance below AP. -/
  depth : Nat
  deriving DecidableEq, Repr

/-- Slot lies inside the frame and both offsets fit the instruction. -/
abbrev Fits (a : Access) :=
  a.slot < a.frame ∧ a.frame < 2^15 ∧ 0 < a.depth ∧ a.depth ≤ 2^15

/-- The source lies above the reserved cells and below AP. -/
abbrev Placed (a : Access) (pc ap fp : Nat) :=
  pc < fp ∧ fp + a.frame + a.depth ≤ ap ∧ ap < 2^64

theorem separate {a : Access} {pc ap fp : Nat} (fit : Fits a) (atSite : Placed a pc ap fp) :
    pc < fp + a.slot ∧ fp + a.slot < ap - a.depth ∧ ap - a.depth < ap := by
  unfold Fits at fit
  unfold Placed at atSite
  omega

/-- Exact branch and returned nominal cell. -/
def result {α : Type} (id : Nat) (x : α) : Nat × List (Nat × List α) := (0, [(id, [x])])

/-- One word, no stack movement, one step. -/
def transfer (pc ap fp : Nat) : Nat × Nat × Nat × Nat := (pc+1, ap, fp, 1)

/-- A path records every source of a traversed edge, including repeats. -/
inductive Path (edge : Nat → Nat → Prop) : Nat → Nat → List Nat → Prop where
  /-- The empty path. -/
  | done (i : Nat) : Path edge i i []
  /-- Take a branch and continue. -/
  | step {i j k : Nat} {rest : List Nat} (here : edge i j) (tail : Path edge j k rest) :
      Path edge i k (i :: rest)

/-- Summing token uses works on arbitrary paths, including loops and joins. -/
theorem conserved {edge : Nat → Nat → Prop} {uses : Nat → Nat} {live : Nat → Bool}
    (step : ∀ i j, edge i j → (live i).toNat = uses i + (live j).toNat)
    {i j : Nat} {path : List Nat} (run : Path edge i j path) :
    (live i).toNat = (path.map uses).sum + (live j).toNat := by
  induction run with
  | done => simp
  | step here _ ih =>
    rw [step _ _ here, ih]
    simp [Nat.add_assoc]

end HairyCairoSpec.Math.LocalStore
