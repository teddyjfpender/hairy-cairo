import HairyCairoChecker.Math.HeapRelation

/-! # Division by a u256

`u256_safe_divmod` and `u512_safe_divmod_by_u256` for limbs below `2^128` and
a nonzero divisor. The code checks everything except the products of quotient
and divisor limbs, which it returns as guarantees. The rule therefore states
the exact quotient and remainder under those products (`double_reading`),
and the verifier of the guarantees owes them. The evaluator returns the honest
quotient, remainder and products, which satisfy every verifier (`product`).
-/

namespace HairyCairoChecker.Math.WideDivision

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/wide-division/v1"

/-- The two dividend widths. The divisor has two limbs. -/
inductive Shape where
  /-- Two-limb dividend. -/
  | double
  /-- Four-limb dividend. -/
  | quad
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .double => ["u256_safe_divmod"]
  | .quad => ["u512_safe_divmod_by_u256"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .double => .doubleDiv
  | .quad => .quadDiv

/-- Sierra relation of the producer. -/
def sem : Shape → LibfuncSem
  | .double => doubleDivWitness
  | .quad => quadDivWitness

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .doubleDiv => some .double
  | .quadDiv => some .quad
  | _ => none

/-- Limb `i` of a natural number. -/
def limb (n i : Nat) : Felt := ⟨n / (2 ^ 128) ^ i % 2 ^ 128, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

theorem limb_lt (n i : Nat) : (limb n i).val < 2 ^ 128 := Nat.mod_lt _ (by decide)

theorem wide_limbs {n : Nat} (h : n < 2 ^ 256) : wideValue (limb n 0) (limb n 1) = n := by
  simp only [wideValue, limb, Nat.pow_zero, Nat.div_one, Nat.pow_one]
  omega

set_option exponentiation.threshold 600 in
theorem quad_limbs {n : Nat} (h : n < 2 ^ 512) :
    quadValue (limb n 0) (limb n 1) (limb n 2) (limb n 3) = n := by
  simp only [quadValue, limb, Nat.pow_zero, Nat.div_one, Nat.pow_one,
    show ((2 : Nat) ^ 128) ^ 2 = 2 ^ 256 by decide, show ((2 : Nat) ^ 128) ^ 3 = 2 ^ 384 by decide,
    show (2 : Nat) ^ 128 * 2 ^ 128 = 2 ^ 256 by decide,
    show (2 : Nat) ^ 256 * 2 ^ 128 = 2 ^ 384 by decide]
  omega

private theorem wide_bound {x y : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128) :
    wideValue x y < 2 ^ 256 := by
  unfold wideValue
  omega

set_option exponentiation.threshold 600 in
private theorem quad_bound {x y z w : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (hz : z.val < 2 ^ 128) (hw : w.val < 2 ^ 128) : quadValue x y z w < 2 ^ 512 := by
  simp only [quadValue, show (2 : Nat) ^ 128 * 2 ^ 128 = 2 ^ 256 by decide,
    show (2 : Nat) ^ 256 * 2 ^ 128 = 2 ^ 384 by decide]
  omega

/-- The honest double division satisfies its specification. -/
theorem double_result {x y d e : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128) (pos : 0 < wideValue d e) :
    DoubleDivResult x y d e (limb (wideValue x y / wideValue d e) 0) (limb (wideValue x y / wideValue d e) 1)
      (limb (wideValue x y % wideValue d e) 0) (limb (wideValue x y % wideValue d e) 1) :=
  ⟨limb_lt _ _, limb_lt _ _, limb_lt _ _, limb_lt _ _,
    wide_limbs (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (wide_bound hx hy)),
    wide_limbs (Nat.lt_trans (Nat.mod_lt _ pos) (wide_bound hd he))⟩

/-- The honest four-limb division satisfies its specification. -/
theorem quad_result {x y z w d e : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (hz : z.val < 2 ^ 128) (hw : w.val < 2 ^ 128) (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128)
    (pos : 0 < wideValue d e) :
    QuadDivResult x y z w d e (limb (quadValue x y z w / wideValue d e) 0)
      (limb (quadValue x y z w / wideValue d e) 1) (limb (quadValue x y z w / wideValue d e) 2)
      (limb (quadValue x y z w / wideValue d e) 3) (limb (quadValue x y z w % wideValue d e) 0)
      (limb (quadValue x y z w % wideValue d e) 1) :=
  ⟨limb_lt _ _, limb_lt _ _, limb_lt _ _, limb_lt _ _, limb_lt _ _, limb_lt _ _,
    quad_limbs (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (quad_bound hx hy hz hw)),
    wide_limbs (Nat.lt_trans (Nat.mod_lt _ pos) (wide_bound hd he))⟩

/-- High and low limb of an exact product. -/
def high (a b : Felt) : Felt := limb (a.val * b.val) 1

/-- Low limb of an exact product. -/
def low (a b : Felt) : Felt := limb (a.val * b.val) 0

/-- The computed limbs pass the product verifier. -/
theorem product {a b : Felt} (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128) :
    MulOK a b (high a b) (low a b) := by
  have small : a.val * b.val < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (by decide)
  refine ⟨limb_lt _ _, limb_lt _ _, ?_⟩
  have eq := wide_limbs small
  unfold wideValue at eq
  unfold high low
  omega

private def halves (p x y d e : Felt) : Option (Executable.Witness doubleDivWitness [[p], [x, y], [d, e]]) :=
  if h : x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ d.val < 2 ^ 128 ∧ e.val < 2 ^ 128 ∧ 0 < wideValue d e then
    let n := wideValue x y
    let m := wideValue d e
    let q := limb (n / m) 0
    some ⟨0, [[p + Felt.ofNat' 6], [q, limb (n / m) 1], [limb (n % m) 0, limb (n % m) 1],
      [q, d, high q d, low q d]], ⟨p, x, y, d, e, rfl, h⟩,
      ⟨rfl, p, x, y, d, e, _, _, _, _, _, _, rfl, rfl, limb_lt _ _,
        fun _ => double_result h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩⟩
  else none

private def quarters (p x y z w d e : Felt) :
    Option (Executable.Witness quadDivWitness [[p], [x, y, z, w], [d, e]]) :=
  if h : x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ z.val < 2 ^ 128 ∧ w.val < 2 ^ 128 ∧ d.val < 2 ^ 128 ∧
      e.val < 2 ^ 128 ∧ 0 < wideValue d e then
    let n := quadValue x y z w
    let m := wideValue d e
    let q := limb (n / m) 0
    let t := limb (n / m) 1
    let u := limb (n / m) 2
    some ⟨0, [[p + Felt.ofNat' 12], [q, t, u, limb (n / m) 3], [limb (n % m) 0, limb (n % m) 1],
      [q, d, high q d, low q d], [q, e, high q e, low q e], [t, d, high t d, low t d],
      [t, e, high t e, low t e], [u, d, high u d, low u d]], ⟨p, x, y, z, w, d, e, rfl, h⟩,
      ⟨rfl, p, x, y, z, w, d, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl,
        limb_lt _ _, limb_lt _ _, limb_lt _ _,
        fun _ => quad_result h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩⟩
  else none

/-- Divide with the honest product hints. -/
def answer : (l : Shape) → (H : Heap) → Felt → (xs : List Value) →
    Option (Executable.Witness (sem l) xs)
  | .double, _, _, [[p], [x, y], [d, e]] => halves p x y d e
  | .quad, _, _, [[p], [x, y, z, w], [d, e]] => quarters p x y z w d e
  | _, _, _, _ => none

private theorem total (l : Shape) (H : Heap) (vs : List Value) (pre : (sem l).pre vs) :
    (answer l H 0 vs).isSome := by
  cases l with
  | double =>
    obtain ⟨p, x, y, d, e, rfl, h⟩ := pre
    change (halves p x y d e).isSome
    unfold halves
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl
  | quad =>
    obtain ⟨p, x, y, z, w, d, e, rfl, h⟩ := pre
    change (quarters p x y z w d e).isSome
    unfold quarters
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl

/-- The family record. -/
def relation : HeapRelation where
  key := "wideDivision"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["u256_safe_divmod", "u512_safe_divmod_by_u256"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := fun l _ => sem l
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  sample := fun l _ => by
    cases l with
    | double =>
      have h : (sem .double).pre [[0], [0, 0], [1, 0]] := ⟨0, 0, 0, 1, 0, rfl, by decide⟩
      obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp (total .double (fun _ => none) _ h)
      exact ⟨fun _ => none, _, _, _, h, w.valid⟩
    | quad =>
      have h : (sem .quad).pre [[0], [0, 0, 0, 0], [1, 0]] := ⟨0, 0, 0, 0, 0, 1, 0, rfl, by decide⟩
      obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp (total .quad (fun _ => none) _ h)
      exact ⟨fun _ => none, _, _, _, h, w.valid⟩
  answer := answer
  total := fun l _ H xs _ _ pre _ => ⟨0, total l H xs pre⟩
  Law := fun l _ xs b ys => (sem l).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- Once the returned product passes its verifier, quotient and remainder are exact. -/
theorem double_reading {H : Heap} {p x y d e : Felt} {b : Nat} {ws : List Value}
    (law : relation.Law Shape.double H [[p], [x, y], [d, e]] b ws) :
    ∃ q t r s hi lo, ws = [[p + Felt.ofNat' 6], [q, t], [r, s], [q, d, hi, lo]] ∧
      (MulOK q d hi lo → DoubleDivResult x y d e q t r s) := by
  obtain ⟨_, _, _, _, _, _, q, t, r, s, hi, lo, same, rfl, _, result⟩ := law
  simp only [List.cons.injEq, and_true] at same
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := same
  exact ⟨q, t, r, s, hi, lo, rfl, result⟩

/-- `derive_heap_frame` with the frame moved behind these longer fragments. -/
local macro "derive_far_frame " i:term:max &" on " rs:term:max &" cells " m:term:max &" to " t:term:max
    &" steps " n:term:max &" typed " typed:term:max : tactic => `(tactic| (
  refine HeapRelation.frame (T := 1000) (rs := $rs) (cells := $m) (ap := 160) (fp := 150) (t := $t)
    (n := $n) rfl (by unfold Loaded; decide +kernel) (by decide) (by decide +kernel) rfl $typed
    (by decide +kernel) ?_ (by decide +kernel)
  derive_family (Direct.codeOf $i $rs)))

open Direct (slot slots)

/-- 17 by 5 with the honest carries. -/
theorem witness_double :
    HeapRelation.Realized relation Shape.double [[300], [17, 0], [5, 0]] := by
  derive_far_frame .doubleDiv on [slot 0, slots 1, slots 3]
    cells [(150, 300), (151, 17), (152, 0), (153, 5), (154, 0), (160, 3), (161, 0), (162, 2), (163, 0), (167, 15),
      (168, 0), (171, 0), (174, 0), (300, 3), (301, 0), (302, 2), (303, 0), (164, 0), (165, 3),
      (166, 2), (304, 2), (169, 17), (170, 0), (172, 0), (173, 3),
      (175, 340282366920938463444927863358058659840),
      (305, 340282366920938463444927863358058659840), (176, 0), (177, 0), (178, 0)]
    to ⟨51, 179, 150⟩ steps 25 typed ⟨300, 17, 0, 5, 0, rfl, by decide⟩

set_option maxHeartbeats 1000000 in
/-- The same division in the four-limb code. -/
theorem witness_quad :
    HeapRelation.Realized relation Shape.quad [[300], [17, 0, 0, 0], [5, 0]] := by
  derive_far_frame .quadDiv on [slot 0, slots 1 ++ slots 3, slots 5]
    cells [(150, 300), (151, 17), (152, 0), (153, 0), (154, 0), (155, 5), (156, 0), (160, 3), (161, 0), (162, 0),
      (163, 0), (164, 2), (165, 0), (169, 15), (170, 0), (171, 0), (172, 0), (173, 0), (174, 0), (175, 0),
      (176, 0), (177, 0), (178, 0), (181, 0), (187, 0), (194, 0), (198, 0), (300, 3), (301, 0), (302, 0),
      (303, 0), (304, 2), (305, 0), (166, 0), (167, 3), (168, 2), (306, 2), (179, 17), (180, 0),
      (182, 0), (183, 0), (184, 0), (185, 0), (186, 0), (307, 0),
      (188, 340282366920938463463374607431768211452),
      (308, 340282366920938463463374607431768211452), (189, 0), (190, 0), (191, 0), (192, 0), (193, 0),
      (309, 0), (195, 340282366920938463463374607431768211452),
      (310, 340282366920938463463374607431768211452), (196, 0), (197, 0),
      (199, 340282366920938463444927863358058659840),
      (311, 340282366920938463444927863358058659840), (200, 0), (201, 0), (202, 0)]
    to ⟨75, 203, 150⟩ steps 46 typed ⟨300, 17, 0, 0, 0, 5, 0, rfl, by decide⟩

end HairyCairoChecker.Math.WideDivision
