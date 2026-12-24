import HairyCairoChecker.Math.Relation

/-! # Local operations on affine curve points

Point values are two coordinates and the accumulator is a point followed by
its offset pointer.

* `ec_point_zero`: the sentinel `(0, 0)`;
* `ec_neg`, `ec_neg_nz`: the same abscissa and the additive inverse of the ordinate;
* `ec_point_is_zero`: the first branch exactly for the sentinel. Domain: an
  operand with ordinate zero is the sentinel;
* `ec_point_unwrap`: the two coordinates;
* `ec_point_try_new_nz`: the point exactly when `y^2 = x^3 + x + β`;
* `ec_state_add`: the secant sum of two points on the curve. Domain: distinct
  abscissae and a sum on the curve.

That the secant formula is the group law, that operands of the other
operations lie on the curve, and the random initial accumulator are not
claimed here.
-/

namespace HairyCairoChecker.Math.CurvePoint

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/curve-point/v1"

/-- The operations. -/
inductive Shape where
  /-- The point at infinity. -/
  | zero
  /-- Negation, on points or on nonzero points. -/
  | neg (nonzero : Bool)
  /-- Test for the point at infinity. -/
  | isZero
  /-- Read the coordinates. -/
  | coordinates
  /-- Checked construction. -/
  | make
  /-- Secant addition into the accumulator. -/
  | add
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .zero => ["ec_point_zero"]
  | .neg false => ["ec_neg"]
  | .neg true => ["ec_neg_nz"]
  | .isZero => ["ec_point_is_zero"]
  | .coordinates => ["ec_point_unwrap"]
  | .make => ["ec_point_try_new_nz"]
  | .add => ["ec_state_add"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .zero => .constCells [0, 0]
  | .neg _ => .ecNeg
  | .isZero => .ecIsZero
  | .coordinates => .structDeconstruct [1, 1]
  | .make => .ecTryNew
  | .add => .ecAdd

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .zero => constCells [0, 0]
  | .neg _ => ecNeg
  | .isZero => ecIsZero
  | .coordinates => structDeconstruct [1, 1]
  | .make => Curve.tryNew
  | .add => Curve.add

/-- The layout behind a registry selection. The generic name separates the
two negations; admission compares the implementation again. -/
def select (name : String) : Impl → Option Shape
  | .constCells _ => some .zero
  | .ecNeg => some (.neg (name == "ec_neg_nz"))
  | .ecIsZero => some .isZero
  | .structDeconstruct _ => some .coordinates
  | .ecTryNew => some .make
  | .ecAdd => some .add
  | _ => none

private theorem det (l : Shape) : (sem l).Deterministic := by
  cases l with
  | zero => exact constCells_det _
  | neg _ =>
    rintro vs b b' ws ws' - ⟨rfl, x, y, rfl, rfl⟩ ⟨rfl, x', y', e, rfl⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, rfl⟩
  | isZero =>
    rintro vs b b' ws ws' - (⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩) (⟨rfl, h', rfl⟩ | ⟨rfl, h', rfl⟩) <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd h h' | exact absurd h' h
  | coordinates => exact structDeconstruct_det _
  | make => exact Curve.tryNew_det
  | add =>
    rintro vs b b' ws ws' - ⟨rfl, u, v, p, x, y, s, t, rfl, rfl, _, sum, _⟩
      ⟨rfl, u', v', p', x', y', s', t', e, rfl, _, sum', _⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := e
    cases sum.symm.trans sum'
    exact ⟨rfl, rfl⟩

/-- The abscissa of the Stark curve generator. -/
def gx : Felt := Felt.ofNat' 874739451078007766457464989774322083649278607533249481151382481072868806602
/-- Its ordinate. -/
def gy : Felt := Felt.ofNat' 152666792071518830868575557812948353041420400780739481342941381225525861407
/-- The abscissa of twice the generator. -/
def dx : Felt := Felt.ofNat' 3324833730090626974525872402899302150520188025637965566623476530814354734325
/-- Its ordinate. -/
def dy : Felt := Felt.ofNat' 3147007486456030910661996439995670279305852583596209647900952752170983517249
/-- The abscissa of three times the generator. -/
def tx : Felt := Felt.ofNat' 1839793652349538280924927302501143912227271479439798783640887258675143576352
/-- Its ordinate. -/
def ty : Felt := Felt.ofNat' 3564972295958783757568195431080951091358810058262272733141798511604612925062

private theorem on_g : Curve.On gx gy := by unfold Curve.On; decide +kernel
private theorem on_d : Curve.On dx dy := by unfold Curve.On; decide +kernel

private theorem sample (l : Shape) : ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | zero => exact ⟨[], 0, _, rfl, rfl, rfl, rfl⟩
  | neg _ => exact ⟨[[0, 0]], 0, _, ⟨0, 0, rfl⟩, rfl, 0, 0, rfl, rfl⟩
  | isZero => exact ⟨[[0, 0]], 0, _, ⟨0, 0, rfl, fun _ => rfl⟩, .inl ⟨rfl, rfl, rfl⟩⟩
  | coordinates => exact ⟨[[0, 0]], 0, _, ⟨[0, 0], rfl, rfl⟩, rfl, [0, 0], rfl, rfl⟩
  | make => exact ⟨[[gx], [gy]], 0, _, ⟨gx, gy, rfl⟩, gx, gy, rfl, .inl ⟨rfl, rfl, on_g⟩⟩
  | add =>
    exact ⟨[[gx, gy, 0], [dx, dy]], 0, _, ⟨gx, gy, 0, dx, dy, rfl, on_g, on_d⟩, rfl,
      gx, gy, 0, dx, dy, tx, ty, rfl, rfl, by decide +kernel, by decide +kernel,
      by unfold Curve.On; decide +kernel⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value) (b : Nat)
    (ys : List Value) (pre : (sem l).pre xs) (rel : (sem l).rel b xs ys) :
    (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | zero =>
    cases pre
    rfl
  | neg _ =>
    obtain ⟨x, y, rfl⟩ := pre
    rfl
  | isZero =>
    obtain ⟨x, y, rfl, finite⟩ := pre
    change Option.isSome (if h : y = 0 then if hx : x = 0 then some _ else none else some _) = true
    split
    · next h =>
      rw [dite_eq_left_of_eq_true (eq_true (finite h))]
      rfl
    · rfl
  | coordinates =>
    obtain ⟨v, rfl, len⟩ := pre
    change Option.isSome (if h : v.length = [1, 1].sum then some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true len)]
    rfl
  | make =>
    obtain ⟨x, y, rfl⟩ := pre
    change Option.isSome (if h : y * y = Curve.rhs x then some _ else some _) = true
    split <;> rfl
  | add =>
    obtain ⟨u, v, p, x, y, rfl, left, right⟩ := pre
    obtain ⟨_, _, _, _, _, _, s, t, e, _, apart, sum, on⟩ := rel
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := e
    exact Executable.add_total R fresh left right apart sum on

/-- The family record. -/
def relation : Direct.Relation where
  key := "curvePoint"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["ec_point_zero", "ec_neg", "ec_neg_nz", "ec_point_is_zero", "ec_point_unwrap",
    "ec_point_try_new_nz", "ec_state_add"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  det := fun l _ => det l
  sample := fun l _ => sample l
  total := fun l _ => total l

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

open Direct (slot slots codeOf)

/-- The sentinel is two immediate output cells. No code runs. -/
theorem witness_zero : Direct.Realized rule Shape.zero [] := by
  derive_frame (.constCells [0, 0]) on [] cells [] to ⟨1, 60, 50⟩ steps 0 legal trivial typed rfl

/-- Negation of `(3, 5)`, under either name. No code runs. -/
theorem witness_neg (nonzero : Bool) : Direct.Realized rule (Shape.neg nonzero) [[3, 5]] := by
  derive_frame .ecNeg on [slots 0] cells [(50, 3), (51, 5)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨3, 5, rfl⟩

/-- A finite point is not the sentinel. -/
theorem witness_finite : Direct.Realized rule Shape.isZero [[3, 5]] := by
  derive_frame .ecIsZero on [slots 0] cells [(50, 3), (51, 5)]
    to ⟨1001, 60, 50⟩ steps 1 legal trivial typed ⟨3, 5, rfl, by decide⟩

/-- The coordinates of `(3, 5)`. No code runs. -/
theorem witness_coordinates : Direct.Realized rule Shape.coordinates [[3, 5]] := by
  derive_frame (.structDeconstruct [1, 1]) on [slots 0] cells [(50, 3), (51, 5)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨[3, 5], rfl, rfl⟩

/-- The generator satisfies the curve equation. -/
theorem witness_make : Direct.Realized rule Shape.make [[gx], [gy]] := by
  derive_frame .ecTryNew on [slot 0, slot 1]
    cells [(50, gx), (51, gy), (60, gy * gy), (61, gy * gy), (62, gx * gx), (63, gx * gx * gx),
      (64, gx + Felt.ofInt Curve.beta), (65, 0)]
    to ⟨10, 66, 50⟩ steps 7 legal trivial typed ⟨gx, gy, rfl⟩

/-- The slope hint of the sum below. -/
def slope : Felt :=
  Felt.ofNat' 3079698363690691973781581404839687257245297727866833285021158374995271916698

/-- The generator plus its double. -/
theorem witness_add : Direct.Realized rule Shape.add [[gx, gy, 90], [dx, dy]] := by
  derive_frame .ecAdd on [[.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩], slots 3]
    cells [(50, gx), (51, gy), (52, 90), (53, dx), (54, dy), (60, dx - gx), (61, dy - gy),
      (62, slope), (63, slope * slope), (64, gx + dx), (65, dx - tx), (66, slope * (dx - tx)),
      (67, tx), (68, ty)]
    to ⟨14, 69, 50⟩ steps 10 legal trivial typed ⟨gx, gy, 90, dx, dy, rfl, on_g, on_d⟩

end HairyCairoChecker.Math.CurvePoint
