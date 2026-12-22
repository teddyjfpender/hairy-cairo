import HairyCairoSpec.Sierra.Libfuncs.Gas

/-! # Builtin charges

The verifier supplies a constant price and a vector of token counts.
The runtime supplies a table of prices in memory. These orders differ
for Poseidon, Bitwise and EcOp. The quantity to be withdrawn is the
integer sum of the constant and the products of counts and prices.
-/

namespace HairyCairoSpec.Sierra

namespace Price

/-- The slot of each token in upstream precost order. -/
def slots : List Nat := [0, 3, 1, 2, 4, 5, 6]

/-- Only nonzero contributions require a memory access. -/
def terms (counts : List Nat) : List (Nat × Nat) :=
  (slots.zip counts).filter fun term => term.2 != 0

/-- Runtime price of one token. Successful checks require each charged slot
to be present in the actual memory. -/
def read (H : Heap) (table : Felt) (slot : Nat) : Felt :=
  (H (table.val + slot)).getD 0

/-- **The price cap.** The one bound on a builtin price: the runner contract `Trust.BuiltinCosts`
puts every slot below it, and the gas composition checks every entry bound against it. -/
def cap : Nat := 2 ^ 32

/-- Sum over the selected tokens in mathematical integers. -/
def total (H : Heap) (table : Felt) (k : Nat) (charges : List (Nat × Nat)) : Nat :=
  charges.foldl (fun x term => x + (read H table term.1).val * term.2) k

/-- Sufficient bounds for a withdrawal. -/
def affordableInput (H : Heap) (table gas : Felt) (k : Nat) (counts : List Nat) : Prop :=
  gas.val < 2 ^ 128 ∧ total H table k (terms counts) < 2 ^ 128

end Price

/-- Withdrawal using the explicit price table provided as the third input. -/
def withdrawGasAll (k : Nat) (counts : List Nat) : HeapSem := fun H =>
  { branches := 2
    pre := fun ins => ∃ rc g p, ins = [[rc], [g], [p]] ∧ Price.affordableInput H p g k counts
    rel := fun br ins outs => ∃ rc g p, ins = [[rc], [g], [p]] ∧
      (withdrawGas (Price.total H p k (Price.terms counts))).rel br [[rc], [g]] outs }

theorem withdrawGasAll_det (k : Nat) (counts : List Nat) (H : Heap) :
    (withdrawGasAll k counts H).Deterministic := by
  rintro vs i j ws ws' ⟨p, g, table, rfl, hg, _⟩
    ⟨p', g', t', h, rel⟩ ⟨p'', g'', t'', h', rel'⟩
  simp only [List.cons.injEq, and_true] at h h'
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact withdrawGas_det _ _ _ _ _ _ ⟨_, _, rfl, hg⟩ rel rel'

end HairyCairoSpec.Sierra
