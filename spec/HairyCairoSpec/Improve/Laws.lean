import HairyCairoSpec.Improve.Graph
import HairyCairoSpec.Opt.Limbs

/-!
# Laws for wide multiplication

`wide` is the decision tree of the compiler's overflowing `u256` product with three claims. Each
law replaces it by a tree with fewer claims under a fact about the operands. A checker compares
the trees of the actual functions with these, so the laws are about shipped code.
-/

namespace HairyCairoSpec.Improve.Laws

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Opt

/-- Limb `j` of operand 1 or 2. Operand 0 is the range-check pointer. -/
private abbrev l (i j : Nat) : Tm := .limb i j

/-- The low half of a product. -/
def lower (x y : Tm) : Tm := .mod (.mul x y) .bound

/-- The high half of a product. -/
def upper (x y : Tm) : Tm := .div (.mul x y) .bound

/-- The sum of two words, and what remains of it. -/
def wrap (x y : Tm) : Tm := .mod (.add x y) .bound

/-- The pointer, the product and the overflow flag. -/
def result (lo hi : Tm) (over : Nat) : Dec :=
  .leaf [.param 0, .cons (.cons (.word lo) (.cons (.word hi) .nil)) (.cons (.variant over .nil) .nil)]

/-- The last addition of the general product. -/
private def last (x y : Tm) (over : Nat) : Dec :=
  .br (.add x y) .bound (result (lower (l 1 0) (l 2 0)) (wrap x y) over)
    (result (lower (l 1 0) (l 2 0)) (wrap x y) 1)

/-- Both operands have to be well typed. -/
private def typed (body : Dec) : Dec := .need 1 (.need 2 body)

private def wideBody : Dec :=
  let first := Tm.add (upper (l 1 0) (l 2 0)) (lower (l 1 0) (l 2 1))
  let go := last (.mod first .bound) (lower (l 1 1) (l 2 0))
  .br first .bound
    (.br (upper (l 1 0) (l 2 1)) (.lit 1)
      (.br (upper (l 1 1) (l 2 0)) (.lit 1)
        (.br (.lit 0) (l 1 1) (.br (.lit 0) (l 2 1) (go 1) (go 0)) (go 0))
        (go 1))
      (go 1))
    (go 1)

private def narrowBody : Dec := result (lower (l 1 0) (l 2 0)) (upper (l 1 0) (l 2 0)) 0

private def crossBody (x y : Tm) : Dec :=
  let sum := Tm.add (upper (l 1 0) (l 2 0)) (lower x y)
  let done := result (lower (l 1 0) (l 2 0)) (.mod sum .bound)
  .br sum .bound (.br (upper x y) (.lit 1) (done 0) (done 1)) (done 1)

private def squareBody : Dec :=
  let part := lower (l 2 0) (l 2 1)
  let first := Tm.add (upper (l 1 0) (l 1 0)) part
  let second := Tm.add (.mod first .bound) part
  let done := .br (l 1 1) (.lit 1) (result (lower (l 1 0) (l 1 0)) (.mod second .bound) 0)
    (result (lower (l 1 0) (l 1 0)) (.mod second .bound) 1)
  .br first .bound (.br second .bound done done) (.br second .bound done done)

/-- Three claims. -/
def wide : Dec := typed wideBody

/-- One claim, for two operands below `2^128`. -/
def narrow : Dec := typed narrowBody

/-- Two claims, when one operand is below `2^128`. The cross product is `x * y`. -/
def cross (x y : Tm) : Dec := typed (crossBody x y)

/-- Two claims, when the operands are equal. -/
def square : Dec := typed squareBody

private theorem limb_lt (v : Val) (j : Nat) : v.limb j < wordBound := by
  unfold Val.limb
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

private theorem limb_zero {v : Val} (h : (Fact.high 0 0).Holds (fun _ => .token) v) :
    v.limb 1 = 0 := by
  unfold Val.limb
  split
  · have := h _ rfl
    simp only [Nat.one_ne_zero, ite_false]
    rw [Nat.le_zero.mp this.2]; decide
  · rfl

private theorem typed_eval {ρ : Actuals} {x y : Dec} (h : x.eval ρ = y.eval ρ) :
    (typed x).eval ρ = (typed y).eval ρ := by simp only [typed, Dec.eval, h]

private theorem upper_lt {a c : Nat} (ha : a < wordBound) (hc : c < wordBound) :
    a * c / wordBound < wordBound := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hc)

private theorem choose {P : Prop} [Decidable P] {α : Type} {x y z : α} (h : P → x = z)
    (g : ¬ P → y = z) : (if P then x else y) = z := by
  by_cases p : P
  · rw [ite_eq_left p, h p]
  · rw [ite_eq_right p, g p]

/-- What every tree here returns. -/
private def answer (rc : Val) (lo hi over : Nat) : Option (List Val) :=
  some [rc, .cons (.wide lo hi) (.cons (.variant over .nil) .nil)]

private theorem result_eval (ρ : Actuals) (lo hi : Tm) (over : Nat) :
    (result lo hi over).eval ρ = answer (ρ.at 0) (lo.eval ρ) (hi.eval ρ) over := rfl

/-- The five products of the general tree, with the flag that it computes. -/
private theorem wide_eval (ρ : Actuals) (over : Nat)
    (set : Limbs.overflow ((ρ.at 1).limb 0) ((ρ.at 1).limb 1) ((ρ.at 2).limb 0) ((ρ.at 2).limb 1) →
      over = 1)
    (clear : ¬ Limbs.overflow ((ρ.at 1).limb 0) ((ρ.at 1).limb 1) ((ρ.at 2).limb 0)
      ((ρ.at 2).limb 1) → over = 0) :
    wideBody.eval ρ = answer (ρ.at 0) ((ρ.at 1).limb 0 * (ρ.at 2).limb 0 % wordBound)
      ((((ρ.at 1).limb 0 * (ρ.at 2).limb 0 / wordBound + (ρ.at 1).limb 0 * (ρ.at 2).limb 1 % wordBound)
        % wordBound + (ρ.at 1).limb 1 * (ρ.at 2).limb 0 % wordBound) % wordBound) over := by
  simp only [wideBody, last, wrap, lower, upper, Dec.eval, Tm.eval, result_eval]
  unfold Limbs.overflow Limbs.carry at set clear
  repeat' first
    | refine choose (fun _ => ?_) fun _ => ?_
    | refine congrArg (answer _ _ _) (set ?_).symm
    | refine congrArg (answer _ _ _) (clear ?_).symm
  all_goals simp only [wordBound] at *; omega

/-- A product by the general tree equals any other correct computation of it. -/
private theorem same_product {ρ : Actuals} {body : Dec} {lo hi over : Nat} {flag : Prop}
    (eval : body.eval ρ = answer (ρ.at 0) lo hi over)
    (right : Limbs.Correct (Limbs.pack ((ρ.at 1).limb 0) ((ρ.at 1).limb 1) *
      Limbs.pack ((ρ.at 2).limb 0) ((ρ.at 2).limb 1)) lo hi flag)
    (set : flag → over = 1) (clear : ¬ flag → over = 0) : wide.eval ρ = (typed body).eval ρ := by
  refine typed_eval ?_
  have general := Limbs.mul ((ρ.at 1).limb 0) ((ρ.at 1).limb 1) ((ρ.at 2).limb 0) ((ρ.at 2).limb 1)
  have flags := general.2.2.2.trans right.2.2.2.symm
  rw [wide_eval ρ over (fun h => set (flags.mp h)) (fun h => clear fun g => h (flags.mpr g)), eval]
  have word := general.2.2.1.trans right.2.2.1.symm
  have a := general.1; have b := general.2.1; have c := right.1; have d := right.2.1
  rw [← Limbs.high_steps] at word b
  unfold Limbs.low Limbs.pack at *
  have e1 : (ρ.at 1).limb 0 * (ρ.at 2).limb 0 % wordBound = lo := by simp only [wordBound]; omega
  have e2 : (((ρ.at 1).limb 0 * (ρ.at 2).limb 0 / wordBound +
      (ρ.at 1).limb 0 * (ρ.at 2).limb 1 % wordBound) % wordBound +
        (ρ.at 1).limb 1 * (ρ.at 2).limb 0 % wordBound) % wordBound = hi := by simp only [wordBound]; omega
  rw [e1, e2]

/-- One claim is enough when both high limbs are zero. -/
theorem narrow_eval {ρ : Actuals} (h : (ρ.at 1).limb 1 = 0) (g : (ρ.at 2).limb 1 = 0) :
    wide.eval ρ = narrow.eval ρ := by
  refine same_product (flag := False) (over := 0) rfl ?_ nofun fun _ => rfl
  have := Limbs.narrowBoth (limb_lt (ρ.at 1) 0) (limb_lt (ρ.at 2) 0)
  simpa [h, g, Limbs.pack, Limbs.low, lower, upper, Tm.eval] using this

private theorem cross_eval (ρ : Actuals) (x y : Tm) (over : Nat)
    (set : 0 < x.eval ρ * y.eval ρ / wordBound ∨ wordBound ≤ (ρ.at 1).limb 0 * (ρ.at 2).limb 0 /
      wordBound + x.eval ρ * y.eval ρ % wordBound → over = 1)
    (clear : ¬ (0 < x.eval ρ * y.eval ρ / wordBound ∨ wordBound ≤ (ρ.at 1).limb 0 *
      (ρ.at 2).limb 0 / wordBound + x.eval ρ * y.eval ρ % wordBound) → over = 0) :
    (crossBody x y).eval ρ = answer (ρ.at 0) ((ρ.at 1).limb 0 * (ρ.at 2).limb 0 % wordBound)
      (((ρ.at 1).limb 0 * (ρ.at 2).limb 0 / wordBound + x.eval ρ * y.eval ρ % wordBound) %
        wordBound) over := by
  simp only [crossBody, lower, upper, Dec.eval, Tm.eval, result_eval]
  repeat' first
    | refine choose (fun _ => ?_) fun _ => ?_
    | refine congrArg (answer _ _ _) (set ?_).symm
    | refine congrArg (answer _ _ _) (clear ?_).symm
  all_goals simp only [wordBound] at *; omega

/-- The flag of a tree as a number. -/
private theorem as_flag (P : Prop) : ∃ over : Nat, (P → over = 1) ∧ (¬ P → over = 0) := by
  by_cases h : P
  · exact ⟨1, fun _ => rfl, fun g => (g h).elim⟩
  · exact ⟨0, fun g => (h g).elim, fun _ => rfl⟩

/-- Two claims are enough when the first high limb is zero. -/
theorem left_eval {ρ : Actuals} (h : (ρ.at 1).limb 1 = 0) :
    wide.eval ρ = (cross (l 1 0) (l 2 1)).eval ρ := by
  obtain ⟨over, set, clear⟩ := as_flag (0 < (ρ.at 1).limb 0 * (ρ.at 2).limb 1 / wordBound ∨
    wordBound ≤ (ρ.at 1).limb 0 * (ρ.at 2).limb 0 / wordBound +
      (ρ.at 1).limb 0 * (ρ.at 2).limb 1 % wordBound)
  refine same_product (cross_eval ρ (l 1 0) (l 2 1) over set clear) ?_ set clear
  have := Limbs.narrowLeft ((ρ.at 1).limb 0) ((ρ.at 2).limb 0) ((ρ.at 2).limb 1)
  rw [h, show Limbs.pack ((ρ.at 1).limb 0) 0 = (ρ.at 1).limb 0 by simp [Limbs.pack]]
  exact this

/-- Two claims are enough when the second high limb is zero. -/
theorem right_eval {ρ : Actuals} (h : (ρ.at 2).limb 1 = 0) :
    wide.eval ρ = (cross (l 1 1) (l 2 0)).eval ρ := by
  obtain ⟨over, set, clear⟩ := as_flag (0 < (ρ.at 1).limb 1 * (ρ.at 2).limb 0 / wordBound ∨
    wordBound ≤ (ρ.at 1).limb 0 * (ρ.at 2).limb 0 / wordBound +
      (ρ.at 1).limb 1 * (ρ.at 2).limb 0 % wordBound)
  refine same_product (cross_eval ρ (l 1 1) (l 2 0) over set clear) ?_ set clear
  have := Limbs.narrowRight (limb_lt (ρ.at 1) 0) (limb_lt (ρ.at 2) 0) ((ρ.at 1).limb 1)
  rw [h, show Limbs.pack ((ρ.at 2).limb 0) 0 = (ρ.at 2).limb 0 by simp [Limbs.pack]]
  exact this

/-- A square shares its cross product, and overflows if the high limb is not zero. -/
theorem square_eval {ρ : Actuals} (h : ρ.at 1 = ρ.at 2) : wide.eval ρ = square.eval ρ := by
  obtain ⟨over, set, clear⟩ := as_flag ((ρ.at 1).limb 1 ≠ 0)
  have right := Limbs.square (limb_lt (ρ.at 1) 0) ((ρ.at 1).limb 1)
  rw [← Nat.mod_add_mod] at right
  refine same_product ?_ (show Limbs.Correct (_ * Limbs.pack ((ρ.at 2).limb 0) ((ρ.at 2).limb 1)) _ _ _
    by rw [← h]; exact right) set clear
  simp only [squareBody, lower, upper, Dec.eval, Tm.eval, result_eval, ← h]
  repeat' first
    | refine choose (fun _ => ?_) fun _ => ?_
    | refine congrArg (answer _ _ _) (set ?_).symm
    | refine congrArg (answer _ _ _) (clear ?_).symm
  all_goals omega

/-! ## The library -/

/-- An operand below `2^128`, by position. -/
private abbrev short (i : Nat) : Nat × Fact := (i, .high 0 0)

/-- The laws that a replacement may name, by position. -/
def library : Array Law := #[
  { old := wide, new := narrow, results := 2, pre := [short 1, short 2], same := [], wide := by decide
    sound := fun _ p _ => narrow_eval (limb_zero (p (short 1) (by simp))) (limb_zero (p (short 2) (by simp))) },
  { old := wide, new := cross (l 1 0) (l 2 1), results := 2, pre := [short 1], same := []
    wide := by decide, sound := fun _ p _ => left_eval (limb_zero (p (short 1) (by simp))) },
  { old := wide, new := cross (l 1 1) (l 2 0), results := 2, pre := [short 2], same := []
    wide := by decide, sound := fun _ p _ => right_eval (limb_zero (p (short 2) (by simp))) },
  { old := wide, new := square, results := 2, pre := [], same := [(1, 2)]
    wide := by decide, sound := fun _ _ s => square_eval (s (1, 2) (by simp)) }]

end HairyCairoSpec.Improve.Laws
