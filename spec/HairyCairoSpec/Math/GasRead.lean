/-! # Gas observations in integer arithmetic

The available counter is a 64-bit quantity. Reading it does not create
a second right to spend gas. The second result is an ordinary u128.
-/

namespace HairyCairoSpec.Math.GasRead

/-- Two read-only operations on a single implicit gas token. -/
def version := "hc-math/gas-read/v1"

/-- The reserve for an unspent read comes from the checked pricing solution. -/
inductive Op where
  /-- Observe the counter. -/
  | available
  /-- Include the prepaid reserve without changing the token. -/
  | unspent (reserve : Nat)
  deriving DecidableEq, Repr

/-- Exact operation name, independent of the compiler registry. -/
def Op.name : Op → String
  | .available => "get_available_gas"
  | .unspent _ => "get_unspent_gas"

/-- The reserve visible through this query only. -/
def Op.extra : Op → Nat
  | .available => 0
  | .unspent n => n

/-- Every legal gas token can be observed in a u128. -/
abbrev Fits (op : Op) := op.extra + 2^64 ≤ 2^128

/-- The value returned by the source read. -/
def observe (op : Op) (g : Nat) := g + op.extra

/-- The resource is unchanged. The nonnegative difference between the
u128 observation and the available gas equals the visible reserve. -/
def Law (op : Op) (g token value : Nat) : Prop :=
  g < 2^64 ∧ token = g ∧ value < 2^128 ∧ (value : Int) - g = op.extra

theorem exact_read {op : Op} {g t z : Nat} (fits : Fits op) :
    Law op g t z ↔ g < 2^64 ∧ t = g ∧ z = observe op g := by
  unfold Law observe
  unfold Fits at fits
  omega

/-- This is the exact reserve bound when the domain is all u64 inputs. -/
theorem total (op : Op) :
    (∀ g, g < 2^64 → ∃ t z, Law op g t z) ↔ Fits op := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,bound,eq⟩ := h (2^64-1) (by decide)
    unfold Fits
    omega
  · intro fits g hg
    exact ⟨g,observe op g,(exact_read fits).mpr ⟨hg,rfl,rfl⟩⟩

end HairyCairoSpec.Math.GasRead
