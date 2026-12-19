import HairyCairoSpec.Math.Field
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoSpec.Refine.Libfuncs.Felt252

namespace HairyCairoSpec.Refine.MathField

open Math.Field MathUnsigned Sierra

/-- The corresponding deferred reference operation. -/
def cell : Op → CellOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- Encode the bounded representative directly, without any second reduction. -/
def answer (op : Op) (x y : Felt) : Answer :=
  ⟨0, [[⟨residue op x.val y.val, bounded op x.val y.val⟩]]⟩

theorem binary_exact (op : Op) (x y : Felt) :
    Exact (felt252BinOp (cell op).fn) [[x], [y]] (answer op x y) := by
  refine ⟨⟨x, y, rfl⟩, Nat.zero_lt_one, ⟨rfl, x, y, rfl, ?_⟩, felt252BinOp_det _⟩
  apply congrArg (fun z : Felt => [[z]])
  apply Fin.ext
  cases op with
  | add => exact (Felt.val_add x y).symm
  | sub =>
    change (x.val + PRIME - y.val) % PRIME = (x - y).val
    rw [Felt.val_sub, Nat.add_sub_assoc (Nat.le_of_lt y.isLt), Nat.add_comm]
  | mul => exact (Felt.val_mul x y).symm

end HairyCairoSpec.Refine.MathField
