import HairyCairoChecker.Math.HeapRelation
import HairyCairoChecker.Math.CurvePoint
import HairyCairoSpec.Refine.Curve

/-! # A curve point from its abscissa

`ec_point_from_x_nz` returns the point with the smaller ordinate when
`x^3 + x + β` is a square, and otherwise only the unchanged range-check
pointer. The failure branch claims that no ordinate exists at all.

The evaluator computes the square root (Tonelli and Shanks). The
multiplicative group has order `2^192 * (2^59 + 17)`, so `root` starts from
`a^(2^58 + 9)` and corrects the remaining power of two with the nonresidue
three. `root_complete` proves that it finds a root of every square, which
decides both branches.
-/

namespace HairyCairoChecker.Math.CurveRoot

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/curve-root/v1"

/-! ## Square roots in the field -/

/-- `n` successive squarings. -/
def squares (x : Felt) : Nat → Felt
  | 0 => x
  | n + 1 => squares x n * squares x n

/-- The power by the odd part `2^59 + 17` of the group order. -/
def odd (x : Felt) : Felt := squares x 59 * squares x 4 * x

/-- Correct a power-of-two order: `fix k b` is an inverse square root of `b`. -/
def fix : Nat → Felt → Felt
  | 0, _ => 1
  | k + 1, b =>
    if squares b k = 1 then fix k b
    else
      let w := squares (odd 3) (190 - k)
      fix k (b * (w * w)) * w

/-- A square root of every square. -/
def root (a : Felt) : Felt := squares a 58 * squares a 3 * a * fix 191 (odd a)

private theorem squares_pow (x : Felt) (n : Nat) : squares x n = x ^ (2 ^ n) := by
  induction n with
  | zero => apply Fin.ext; rw [Fin.val_pow, squares, Nat.pow_zero, Nat.pow_one, Nat.mod_eq_of_lt x.isLt]
  | succ n ih =>
    apply Fin.ext
    rw [squares, ih, Felt.val_mul, Fin.val_pow, Fin.val_pow, ← Nat.mul_mod, ← Nat.pow_add,
      Nat.pow_succ, Nat.mul_two]

private theorem squares_mul (x y : Felt) (n : Nat) :
    squares (x * y) n = squares x n * squares y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [squares, ih]; grind

private theorem squares_add (x : Felt) (m n : Nat) : squares (squares x m) n = squares x (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [squares, ih, ← Nat.add_assoc, squares]

private theorem odd_mul (x y : Felt) : odd (x * y) = odd x * odd y := by
  simp only [odd, squares_mul]; grind

private theorem odd_pow (x : Felt) : ∀ m n : Nat,
    squares x m * squares x n * x = x ^ (2 ^ m + 2 ^ n + 1) := by
  intro m n
  apply Fin.ext
  rw [squares_pow, squares_pow, Felt.val_mul, Felt.val_mul, Fin.val_pow, Fin.val_pow, Fin.val_pow,
    ← Nat.mul_mod, ← Nat.pow_add, Nat.mod_mul_mod, ← Nat.pow_succ]

private theorem order (x : Felt) (nz : x ≠ 0) (m n k : Nat)
    (whole : (2 ^ m + 2 ^ n + 1) * 2 ^ k = PRIME - 1) :
    squares (squares x m * squares x n * x) k = 1 := by
  apply Fin.ext
  rw [squares_pow, odd_pow, Fin.val_pow, Fin.val_pow, ← Nat.pow_mod, ← Nat.pow_mul, whole,
    CairoPrime.fermat nz]
  rfl

/-- The whole group order. -/
private theorem odd_order {x : Felt} (nz : x ≠ 0) : squares (odd x) 192 = 1 :=
  order x nz 59 4 192 (by decide)

private theorem minus : squares (odd 3) 191 = 0 - 1 := by decide +kernel

private theorem fix_sound : ∀ (k : Nat) (b : Felt), k ≤ 191 → squares b k = 1 →
    fix k b * fix k b * b = 1
  | 0, b, _, h => by
    have e : b = 1 := h
    subst e
    decide
  | k + 1, b, le, h => by
    unfold fix
    split
    · next one => exact fix_sound k b (by omega) one
    · next no =>
      have cases : (squares b k - 1) * (squares b k + 1) = 0 := by
        have e : squares b k * squares b k = 1 := h
        grind
      have neg : squares b k = 0 - 1 := by
        rcases CairoPrime.mul_zero cases with z | z
        · exact absurd (by rw [← CairoPrime.sub_add (squares b k) 1, z, Fin.zero_add]) no
        · exact CairoPrime.add_cancel (z.trans (by decide))
      have turn : squares (squares (odd 3) (190 - k) * squares (odd 3) (190 - k)) k = 0 - 1 := by
        rw [show squares (odd 3) (190 - k) * squares (odd 3) (190 - k) =
          squares (odd 3) (190 - k + 1) from rfl, squares_add, show 190 - k + 1 + k = 191 by omega, minus]
      have ih := fix_sound k (b * (squares (odd 3) (190 - k) * squares (odd 3) (190 - k))) (by omega)
        (by rw [squares_mul, neg, turn]; decide)
      dsimp only
      generalize squares (odd 3) (190 - k) = w at *
      generalize fix k (b * (w * w)) = c at *
      grind

/-- The computed root of a nonzero square is a root. -/
theorem root_complete {a y : Felt} (nz : a ≠ 0) (h : y * y = a) : root a * root a = a := by
  have ynz : y ≠ 0 := by
    rintro rfl
    exact nz (h.symm.trans (Fin.zero_mul _))
  have unit : squares (odd a) 191 = 1 := by
    rw [← h, odd_mul, show odd y * odd y = squares (odd y) 1 from rfl, squares_add]
    exact odd_order ynz
  have fixed := fix_sound 191 (odd a) (Nat.le_refl _) unit
  have high : squares a 59 = squares a 58 * squares a 58 := rfl
  have low : squares a 4 = squares a 3 * squares a 3 := rfl
  have split : odd a = squares a 58 * squares a 58 * (squares a 3 * squares a 3) * a := by
    rw [odd, high, low]
  unfold root
  generalize fix 191 (odd a) = c at *
  rw [split] at fixed
  generalize squares a 58 = u at *
  generalize squares a 3 = v at *
  grind

/-- The smaller of the two roots. -/
def least (y : Felt) : Felt := if y.val < (PRIME + 1) / 2 then y else 0 - y

/-- The canonical ordinate, whenever some ordinate exists. -/
theorem least_canonical {x z : Felt} (h : Curve.On x z) :
    Curve.Canonical x (least (root (Curve.rhs x))) := by
  have found := root_complete (CurveProof.Cubic.no_root x) h
  generalize root (Curve.rhs x) = y at *
  unfold least
  split
  · next small => exact ⟨found, small⟩
  · next big =>
    refine ⟨CurveProof.neg_on found, ?_⟩
    have lt := y.isLt
    rw [Felt.val_sub, show (0 : Felt).val = 0 by rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have := PRIME_eq
    omega

/-! ## The operation -/

/-- The canonical ordinate at `x`, if there is an ordinate. -/
@[irreducible] def ordinate (x : Felt) : Felt := least (root (Curve.rhs x))

/-- The two facts of `Curve.Canonical`, in the form the evaluator tests. -/
theorem ordinate_complete {x z : Felt} (h : Curve.On x z) : Curve.Canonical x (ordinate x) := by
  unfold ordinate
  exact least_canonical h

instance (x y : Felt) : Decidable (Curve.Canonical x y) :=
  inferInstanceAs (Decidable (y * y = Curve.rhs x ∧ y.val < (PRIME + 1) / 2))

/-- The point with the canonical ordinate, or a proof that no ordinate exists. -/
def answer : (l : Unit) → (H : Heap) → Felt → (xs : List Value) →
    Option (Executable.Witness Curve.fromX xs)
  | _, _, _, [[p], [x]] =>
    if h : Curve.Canonical x (ordinate x) then
      some ⟨0, [[p + Felt.ofNat' 3], [x, ordinate x]], ⟨p, x, rfl⟩,
        ⟨p, x, rfl, .inl ⟨rfl, _, rfl, h⟩⟩⟩
    else
      some ⟨1, [[p]], ⟨p, x, rfl⟩,
        ⟨p, x, rfl, .inr ⟨rfl, rfl, fun ⟨_, on⟩ => h (ordinate_complete on)⟩⟩⟩
  | _, _, _, _ => none

private theorem total (H : Heap) (xs : List Value) (pre : Curve.fromX.pre xs) :
    (answer () H 0 xs).isSome := by
  obtain ⟨p, x, rfl⟩ := pre
  change Option.isSome (if h : Curve.Canonical x (ordinate x) then some _ else some _) = true
  split <;> rfl

/-- The family record. -/
def relation : HeapRelation where
  key := "curveRoot"
  version := version
  L := Unit
  deq := inferInstance
  inventory := ["ec_point_from_x_nz"]
  names := fun _ => ["ec_point_from_x_nz"]
  arity := fun _ => 0
  select := fun _ i => match i with
    | .ecFromX => some ()
    | _ => none
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := fun _ => .ecFromX
  sem := fun _ _ => Curve.fromX
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun _ _ =>
    have pre : Curve.fromX.pre [[0], [0]] := ⟨0, 0, rfl⟩
    let ⟨w, _⟩ := Option.isSome_iff_exists.mp (total (fun _ => none) _ pre)
    ⟨fun _ => none, _, _, _, pre, w.valid⟩
  answer := answer
  total := fun _ _ H xs _ _ pre _ => ⟨0, total H xs pre⟩
  Law := fun _ _ xs b ys => Curve.fromX.rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- The outcome is unique, so no hint can choose the branch or the ordinate. -/
theorem unique : Curve.fromX.Deterministic := CurveProof.fromX_det

open Direct (slot)
open CurvePoint (gx gy)

/-- The curve generator is recovered from its abscissa. -/
theorem witness : HeapRelation.Realized relation () [[200], [gx]] := by
  derive_heap_frame .ecFromX on [slot 0, slot 1]
    cells [(50, 200), (51, gx), (60, gy * gy), (61, gx * gx), (62, gx * gx * gx),
      (63, gx + Felt.ofInt Curve.beta), (64, gy), (65, gy * gy), (66, 0),
      (67, 28713432262116987570302157906950854821), (68, 4933673783452068859485544662516161567),
      (69, 28713432262116987570302157906950854821 * 5316911983139663648412552867652567040),
      (70, 339899128721250868674447599226631805982), (200, 28713432262116987570302157906950854821),
      (201, 4933673783452068859485544662516161567), (202, 339899128721250868674447599226631805982)]
    to ⟨24, 71, 50⟩ steps 14 typed ⟨200, gx, rfl⟩

end HairyCairoChecker.Math.CurveRoot
