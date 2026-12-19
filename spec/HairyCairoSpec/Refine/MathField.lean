import HairyCairoSpec.Math.Field
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoSpec.Refine.Libfuncs.Arith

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

/-- The candidate occupies one field cell without a second reduction. -/
def quotient (x y : Felt) : Felt :=
  ⟨candidate x.val y.val, Nat.mod_lt _ (by decide : 0 < modulus)⟩

theorem reconstruct (x y : Felt) (nz : y ≠ 0) : quotient x y * y = x := by
  have inv : y ^ (PRIME - 2) * y = 1 := by
    rw [← Fin.pow_succ, show (PRIME - 2) + 1 = PRIME - 1 by decide]
    apply Fin.ext
    rw [Fin.val_pow, CairoPrime.fermat nz]
    rfl
  change x * y ^ (PRIME - 2) * y = x
  rw [Fin.mul_assoc, inv, Fin.mul_one]

/-- The bounded reconstruction equation characterizes the unique accepted quotient. -/
theorem divide_iff (x y q : Nat) :
    divide x y = some q ↔
      (x < modulus ∧ 0 < y ∧ y < modulus) ∧ q < modulus ∧ q * y % modulus = x := by
  unfold divide
  split
  next valid =>
    let a : Felt := ⟨x, valid.1⟩
    let b : Felt := ⟨y, valid.2.2⟩
    have nz : b ≠ 0 := fun h => Nat.ne_of_gt valid.2.1 (congrArg Fin.val h)
    have sol := reconstruct a b nz
    constructor
    · rintro h
      cases h
      exact ⟨valid, (quotient a b).isLt, congrArg Fin.val sol⟩
    · rintro ⟨_, bound, eq⟩
      have other : (⟨q, bound⟩ : Felt) * b = a := Fin.ext eq
      have unique := CairoPrime.mul_cancel nz
        (show b * quotient a b = b * ⟨q, bound⟩ by rw [Fin.mul_comm b, sol, Fin.mul_comm b, other])
      exact congrArg some (congrArg Fin.val unique)
  next invalid => simp [invalid]

theorem division_exact (x y : Felt) (nz : y ≠ 0) :
    Exact felt252Div [[x], [y]] ⟨0, [[quotient x y]]⟩ :=
  ⟨⟨x, y, rfl, nz⟩, Nat.zero_lt_one, ⟨rfl, x, y, _, rfl, rfl, reconstruct x y nz⟩, felt252Div_det⟩

end HairyCairoSpec.Refine.MathField
