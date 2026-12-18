import HairyCairoSpec.Sierra.Libfunc

/-! # Signed multiplication, differences and range iteration

Small unsigned and signed integers use the same field encoding. Since all
integer widths in these operations are at most 128, a representative below
2^128 denotes itself. A negative integer denotes its residue modulo the prime.
The arithmetic relations below use integers, including for the wrap amount
on a negative difference. Neither comparison hint contributes a premise.
-/

namespace HairyCairoSpec.Sierra

/-- The integer value of an encoded Cairo signed or unsigned machine integer. -/
def asInt (x : Felt) : Int := if x.val < 2 ^ 128 then x.val else (x.val : Int) - PRIME

theorem asInt_mod (x : Felt) : asInt x % (PRIME : Int) = (x.val : Int) := by
  have hx := x.isLt
  unfold asInt
  split <;> simp only [PRIME_eq] at * <;> omega

theorem asInt_ofInt {n : Int} (lo : -(2 ^ 128) ≤ n) (hi : n < 2 ^ 128) :
    asInt (Felt.ofInt n) = n := by
  unfold asInt
  rw [Felt.val_ofInt, PRIME_eq]
  split <;> omega

theorem ofInt_asInt (x : Felt) : Felt.ofInt (asInt x) = x := by
  apply Fin.ext
  rw [Felt.val_ofInt, asInt_mod, Int.toNat_natCast]

theorem asInt_sub (x y : Felt) : (x - y).val = ((asInt x - asInt y) % (PRIME : Int)).toNat := by
  rw [Int.sub_emod, asInt_mod, asInt_mod, Felt.val_sub]
  have := x.isLt
  have := y.isLt
  simp only [PRIME_eq] at *
  omega

theorem asInt_mul (x y : Felt) : x * y = Felt.ofInt (asInt x * asInt y) := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofInt, Int.mul_emod, asInt_mod, asInt_mod,
    ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]

/-- A wide product expressed using signed integers in both arguments. -/
def intWideMul : LibfuncSem where
  branches := 1
  pre vs := ∃ x y, vs = [[x], [y]]
  rel b vs ws := b = 0 ∧ ∃ x y, vs = [[x], [y]] ∧ ws = [[Felt.ofInt (asInt x * asInt y)]]

/-- The span of a pair of typed integers lies strictly between -L and L. -/
def Near (L : Nat) (x y : Felt) : Prop :=
  -(L : Int) < asInt x - asInt y ∧ asInt x - asInt y < L

/-- The signed difference with unsigned output. On underflow wrap by L. -/
def intDiff (L : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ rc x y, vs = [[rc], [x], [y]] ∧ Near L x y
  rel br vs ws := ∃ rc x y, vs = [[rc], [x], [y]] ∧
    ((br = 0 ∧ asInt y ≤ asInt x ∧ ws = [[rc + 1], [Felt.ofInt (asInt x - asInt y)]]) ∨
     (br = 1 ∧ asInt x < asInt y ∧ ws = [[rc + 1], [Felt.ofInt (asInt x - asInt y + L)]]))

theorem intDiff_det (L : Nat) : (intDiff L).Deterministic := by
  rintro vs b b' ws ws' - ⟨p, x, y, rfl, h⟩ ⟨p', x', y', he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases h' with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

/-- Build [x,y) if x ≤ y. Otherwise return [y,y) on the failure branch. -/
def intRangeTryNew : LibfuncSem where
  branches := 2
  pre vs := ∃ rc x y, vs = [[rc], [x], [y]] ∧ Near (2 ^ 128) y x
  rel br vs ws := ∃ rc x y, vs = [[rc], [x], [y]] ∧
    ((br = 0 ∧ asInt x ≤ asInt y ∧ ws = [[rc + 1], [x, y]]) ∨
     (br = 1 ∧ asInt y < asInt x ∧ ws = [[rc + 1], [y, y]]))

theorem intRangeTryNew_det : intRangeTryNew.Deterministic := by
  rintro vs b b' ws ws' - ⟨p, x, y, rfl, h⟩ ⟨p', x', y', he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases h' with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

/-- Return the head and advance a nonempty range, or terminate on an empty range. -/
def intRangePop : LibfuncSem where
  branches := 2
  pre vs := ∃ x y, vs = [[x, y]]
  rel br vs ws := ∃ x y, vs = [[x, y]] ∧
    ((br = 0 ∧ x = y ∧ ws = []) ∨ (br = 1 ∧ x ≠ y ∧ ws = [[x + 1, y], [x]]))

/-- Set aside y units of the gas counter if affordable, otherwise keep the counter. -/
def gasReserveCreate : LibfuncSem where
  branches := 2
  pre vs := ∃ rc x y, vs = [[rc], [x], [y]] ∧ x.val < 2 ^ 128 ∧ y.val < 2 ^ 128
  rel br vs ws := ∃ rc x y, vs = [[rc], [x], [y]] ∧
    ((br = 0 ∧ y.val ≤ x.val ∧ ws = [[rc + 1], [Felt.ofNat' (x.val - y.val)], [y]]) ∨
     (br = 1 ∧ x.val < y.val ∧ ws = [[rc + 1], [x]]))

theorem gasReserveCreate_det : gasReserveCreate.Deterministic := by
  rintro vs b b' ws ws' - ⟨p, x, y, rfl, h⟩ ⟨p', x', y', he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases h' with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

end HairyCairoSpec.Sierra
