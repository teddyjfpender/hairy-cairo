/-! # Arithmetic on closed integer intervals

Operands and results are mathematical integers. A specialization is legal
only when all three intervals admit an injective encoding by residues. The
result interval is tight at both endpoints, including all signs of products.
-/

namespace HairyCairoSpec.Math.BoundedArithmetic

/-- Version of the direct interval arithmetic rules. -/
def version := "hc-math/bounded-arithmetic/v2"

/-- A pair of inclusive endpoints. -/
structure Interval where
  /-- Least element. -/
  lo : Int
  /-- Greatest element. -/
  hi : Int
  deriving DecidableEq, Repr

/-- Raw interval membership. -/
abbrev Interval.contains (i : Interval) (x : Int) := i.lo ≤ x ∧ x ≤ i.hi

/-- An injective interval with canonical legal endpoints. -/
abbrev Interval.valid (i : Interval) (p : Int) :=
  -p < i.lo ∧ i.lo ≤ i.hi ∧ i.hi < p ∧ i.hi - i.lo < p

/-- A fixed-width operand uses the full machine interval for its signedness. -/
def machine (signed : Bool) (bits : Nat) : Interval :=
  if signed then
    let half : Int := ((2 ^ (bits - 1) : Nat) : Int)
    ⟨-half, half - 1⟩
  else ⟨0, ((2 ^ bits : Nat) : Int) - 1⟩

theorem unsigned_membership (bits : Nat) (x : Int) :
    (machine false bits).contains x ↔ 0 ≤ x ∧ x < ((2 ^ bits : Nat) : Int) := by
  simp only [machine, Interval.contains, Bool.false_eq_true, ↓reduceIte]
  omega

theorem signed_membership (bits : Nat) (x : Int) :
    let h : Int := ((2 ^ (bits - 1) : Nat) : Int)
    (machine true bits).contains x ↔ -h ≤ x ∧ x < h := by
  simp only [machine, Interval.contains, ↓reduceIte]
  omega

/-- Operators producing one ordinary bounded integer. -/
inductive Op where
  /-- Integer sum. -/
  | add
  /-- Integer difference in argument order. -/
  | sub
  /-- Integer product. -/
  | mul
  deriving DecidableEq, Repr

/-- Mathematical result, before field encoding. -/
def value (op : Op) (x y : Int) : Int := match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

/-- The declaration fixes both operand intervals independently. -/
structure Rule where
  /-- Which arithmetic operation is required. -/
  op : Op
  /-- Interval of the first operand. -/
  left : Interval
  /-- Interval of the second operand. -/
  right : Interval
  deriving DecidableEq, Repr

/-- The least closed integer interval enclosing the results. -/
def output (k : Rule) : Interval :=
  let a := k.left.lo
  let b := k.left.hi
  let c := k.right.lo
  let d := k.right.hi
  match k.op with
  | .add => ⟨a + c, b + d⟩
  | .sub => ⟨a - d, b - c⟩
  | .mul =>
    ⟨min (min (a*c) (a*d)) (min (b*c) (b*d)),
      max (max (a*c) (a*d)) (max (b*c) (b*d))⟩

/-- Legality checks the result as well as both inputs. -/
abbrev Legal (p : Int) (k : Rule) :=
  k.left.valid p ∧ k.right.valid p ∧ (output k).valid p

/-- Exact raw operand domain. -/
abbrev Admits (k : Rule) (x y : Int) := k.left.contains x ∧ k.right.contains y

private theorem segment {i out : Interval} {x t : Int} (hx : i.contains x)
    (lower : out.contains (i.lo * t)) (upper : out.contains (i.hi * t)) :
    out.contains (x * t) := by
  by_cases ht : 0 ≤ t
  · exact ⟨Int.le_trans lower.1 (Int.mul_le_mul_of_nonneg_right hx.1 ht),
      Int.le_trans (Int.mul_le_mul_of_nonneg_right hx.2 ht) upper.2⟩
  · have neg : t ≤ 0 := by omega
    exact ⟨Int.le_trans upper.1 (Int.mul_le_mul_of_nonpos_right hx.2 neg),
      Int.le_trans (Int.mul_le_mul_of_nonpos_right hx.1 neg) lower.2⟩

theorem enclosed {k : Rule} {x y : Int} (members : Admits k x y) :
    (output k).contains (value k.op x y) := by
  rcases k with ⟨op, l, r⟩
  change l.contains x ∧ r.contains y at members
  cases op with
  | add | sub =>
    simp only [output, value, Interval.contains, Int.sub_eq_add_neg] at *
    omega
  | mul =>
    change (output ⟨.mul, l, r⟩).contains (x * y)
    rw [Int.mul_comm]
    apply segment members.2
    all_goals rw [Int.mul_comm]; apply segment members.1
    all_goals simp only [output, Interval.contains]; omega

/-- Both endpoints occur for actual admitted inputs. Interior products may
have gaps, so membership in the interval alone cannot justify an answer. -/
theorem tight {k : Rule} (left : k.left.lo ≤ k.left.hi) (right : k.right.lo ≤ k.right.hi) :
    ∀ z, z = (output k).lo ∨ z = (output k).hi →
      ∃ x y, Admits k x y ∧ value k.op x y = z := by
  rcases k with ⟨op, l, r⟩
  simp only at left right
  intro z endpoint
  suffices corners : value op l.lo r.lo = z ∨ value op l.lo r.hi = z ∨
      value op l.hi r.lo = z ∨ value op l.hi r.hi = z by
    rcases corners with h | h | h | h
    · exact ⟨l.lo, r.lo, ⟨⟨Int.le_refl _, left⟩, ⟨Int.le_refl _, right⟩⟩, h⟩
    · exact ⟨l.lo, r.hi, ⟨⟨Int.le_refl _, left⟩, ⟨right, Int.le_refl _⟩⟩, h⟩
    · exact ⟨l.hi, r.lo, ⟨⟨left, Int.le_refl _⟩, ⟨Int.le_refl _, right⟩⟩, h⟩
    · exact ⟨l.hi, r.hi, ⟨⟨left, Int.le_refl _⟩, ⟨right, Int.le_refl _⟩⟩, h⟩
  cases op <;> simp only [output, value] at endpoint ⊢ <;> omega

end HairyCairoSpec.Math.BoundedArithmetic
