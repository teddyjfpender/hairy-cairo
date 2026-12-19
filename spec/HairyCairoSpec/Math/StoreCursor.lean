import HairyCairoSpec.Math.Store

/-! # Materializing a linear builtin cursor

A cursor has a nominal type and a single natural address. The argument
may already be a cursor or may be expressed as a base and displacement.
Storing the argument leaves this address unchanged. This operation neither
consults the builtin nor advances its internal state.
-/

namespace HairyCairoSpec.Math.StoreCursor

/-- One-cell builtin types with neither drop nor copy permission. -/
def names : List String :=
  ["System", "SegmentArena", "Poseidon", "Pedersen", "Bitwise", "RangeCheck96",
    "AddMod", "MulMod", "EcOp"]

/-- A previously available stack or frame cell. -/
inductive Slot where
  /-- Offset from the frame pointer. -/
  | frame (offset : Int)
  /-- Negative offset from the allocation pointer. -/
  | stack (offset : Int)
  deriving DecidableEq, Repr

/-- Three forms of a cursor expression. -/
inductive Access where
  /-- A cursor already present in memory. -/
  | cell (slot : Slot)
  /-- A cell and a constant displacement. -/
  | literal (slot : Slot) (amount : Nat)
  /-- A frame cell and a stack displacement. -/
  | indexed (frameOffset stackOffset : Int)
  deriving DecidableEq, Repr

/-- Signed instruction offsets. Exclude the two saved frame cells. -/
def Slot.fits : Slot → Prop
  | .frame i => -32768 ≤ i ∧ i < 32768 ∧ (i ≤ -3 ∨ 0 ≤ i)
  | .stack i => -32768 ≤ i ∧ i < 0

instance (s : Slot) : Decidable s.fits := by cases s <;> unfold Slot.fits <;> infer_instance

/-- Every admitted expression has at least one nonwrapping assignment. -/
def Fits : Access → Prop
  | .cell r => r.fits
  | .literal r k => r.fits ∧ k < 2^64
  | .indexed f a => (Slot.frame f).fits ∧ (Slot.stack a).fits

instance (a : Access) : Decidable (Fits a) := by cases a <;> unfold Fits <;> infer_instance

/-- The displacement is zero at a direct read and fixed at an immediate.
Address addition is mathematical addition in the 64-bit address space. -/
def Admitted (a : Access) (base delta : Nat) : Prop :=
  base + delta < 2^64 ∧ match a with
    | .cell _ => delta = 0
    | .literal _ k => delta = k
    | .indexed _ _ => True

instance (a : Access) (base delta : Nat) : Decidable (Admitted a base delta) := by
  cases a <;> unfold Admitted <;> infer_instance

theorem inhabited {a : Access} (fit : Fits a) : ∃ b d, Admitted a b d := by
  cases a with
  | literal _ k => exact ⟨0, k, by simpa only [Nat.zero_add] using fit.2, rfl⟩
  | cell _ => exact ⟨0, 0, by decide, rfl⟩
  | indexed _ _ => exact ⟨0, 0, by decide, trivial⟩

/-- The displacement literal is the only possible extra word. -/
def width : Access → Nat
  | .literal _ _ => 2
  | _ => 1

/-- One input becomes one new reference with exactly the old nominal
identity and address. No other packet or write is admitted. -/
theorem materialize {a : Access} {b d : Nat} (ok : Admitted a b d) (id : Nat)
    (out : Store.Effect Nat) :
    Store.run ⟨id,1,true,false⟩ [(id,[b+d])] = some out ↔
      b+d < 2^64 ∧ out = ⟨0, [(id,[b+d])], [b+d], 1, 1⟩ := by
  simp [Store.run, Store.Legal, ok.1, eq_comm]

end HairyCairoSpec.Math.StoreCursor
