import HairyCairoSpec.Cairo.Value

/-!
# Numbers of several limbs, and square roots

`u256` and `u512` are structs of `u128` limbs with the lowest one first. `whole` gives the number that limbs
stand for, and `limbs` gives the limbs of a number. `root` is the integer square root. Every operation on
wide numbers is defined through these three. Trusted specification; see
docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-- `u256`, a struct with `low` first. -/
abbrev Ty.u256 : Ty := .tup [.int u128, .int u128]
/-- `u512`, a struct with `limb0` first. -/
abbrev Ty.u512 : Ty := .tup [.int u128, .int u128, .int u128, .int u128]

/-- One more than the greatest limb. -/
abbrev limbSize : Int := 2 ^ 128

/-- The number that limbs stand for. -/
def whole : List Val → Int
  | .int _ x :: vs => x + limbSize * whole vs
  | _ => 0

/-- The lowest `n` limbs of a number. -/
def limbs : Nat → Int → List Val
  | 0, _ => []
  | n + 1, z => .int u128 (z % limbSize) :: limbs n (z / limbSize)

/-- The struct with `n` limbs. -/
abbrev Val.wide (n : Nat) (z : Int) : Val := .tup (limbs n z)

/-- The greatest number whose square is at most `x`, for `x` below `4 ^ k`: one binary digit in each step. -/
def root : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    let r := 2 * root k (x / 4)
    if (r + 1) * (r + 1) ≤ x then r + 1 else r

/-! ## Laws -/

theorem u128_has_iff {z : Int} : u128.has z = true ↔ 0 ≤ z ∧ z < limbSize := by
  rw [IntTy.has_iff]
  simp only [IntTy.lo, IntTy.hi, Width.bits, limbSize, Bool.false_eq_true, ite_false]
  omega

/-- Limbs are always typed. -/
theorem limbs_typed : ∀ (n : Nat) (z : Int),
    Ty.hasAll (.replicate n (.int u128)) (limbs n z) = true
  | 0, _ => rfl
  | n + 1, z => by
    have a := Int.emod_nonneg z (show limbSize ≠ 0 by decide)
    have b := Int.emod_lt_of_pos z (show 0 < limbSize by decide)
    simp only [limbs, List.replicate_succ, Ty.hasAll, Ty.has, decide_true, u128_has_iff.mpr ⟨a, b⟩,
      Bool.and_self, limbs_typed n]

/-- Typed limbs stand for a number below `limbSize ^ n`, and they are its limbs. -/
theorem whole_typed : ∀ {n : Nat} {vs : List Val},
    Ty.hasAll (.replicate n (.int u128)) vs = true →
      0 ≤ whole vs ∧ whole vs < limbSize ^ n ∧ limbs n (whole vs) = vs
  | 0, [], _ => ⟨by decide, by decide, rfl⟩
  | 0, _ :: _, h => by simp [Ty.hasAll] at h
  | _ + 1, [], h => by simp [List.replicate_succ, Ty.hasAll] at h
  | n + 1, v :: vs, h => by
    simp only [List.replicate_succ, Ty.hasAll, Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    cases v <;> simp only [Ty.has, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    case int s x =>
      obtain ⟨rfl, hx⟩ := hv
      obtain ⟨x0, x1⟩ := u128_has_iff.mp hx
      obtain ⟨a, b, c⟩ := whole_typed hvs
      have pos : (0 : Int) < limbSize := by decide
      have q : (x + limbSize * whole vs) / limbSize = whole vs := by
        rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos), Int.ediv_eq_zero_of_lt x0 x1, Int.zero_add]
      have r : (x + limbSize * whole vs) % limbSize = x := by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt x0 x1]
      refine ⟨?_, ?_, ?_⟩
      · exact Int.add_nonneg x0 (Int.mul_nonneg (by decide) a)
      · rw [Int.pow_succ, Int.mul_comm (limbSize ^ n)]
        have : limbSize * (whole vs + 1) ≤ limbSize * limbSize ^ n :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
        rw [Int.mul_add] at this
        simp only [whole]
        omega
      · simp only [whole, limbs, q, r, c]

/-- **One number has one list of limbs.** -/
theorem limbs_unique {n : Nat} {vs : List Val} {z : Int}
    (h : Ty.hasAll (.replicate n (.int u128)) vs = true) (e : whole vs = z) : limbs n z = vs :=
  e ▸ (whole_typed h).2.2

/-- A multiple of the size above the limbs does not change them. -/
theorem limbs_shift : ∀ (n : Nat) (z k : Int), limbs n (z + limbSize ^ n * k) = limbs n z
  | 0, _, _ => rfl
  | n + 1, z, k => by
    have e : z + limbSize ^ (n + 1) * k = z + limbSize * (limbSize ^ n * k) := by
      rw [Int.pow_succ, Int.mul_comm (limbSize ^ n), Int.mul_assoc]
    simp only [limbs, e, Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ (show limbSize ≠ 0 by decide), limbs_shift n]

/-- The limbs of a number below the bound stand for it. -/
theorem whole_limbs : ∀ {n : Nat} {z : Int}, 0 ≤ z → z < limbSize ^ n → whole (limbs n z) = z
  | 0, z, a, b => by
    simp only [Int.pow_zero] at b
    simp only [limbs, whole]; omega
  | n + 1, z, a, b => by
    have pos : (0 : Int) < limbSize := by decide
    have q : z / limbSize < limbSize ^ n :=
      Int.ediv_lt_of_lt_mul pos (by rwa [Int.pow_succ] at b)
    simp only [limbs, whole, whole_limbs (Int.ediv_nonneg a (Int.le_of_lt pos)) q]
    exact Int.emod_add_mul_ediv z limbSize

/-- **The integer square root.** -/
theorem root_spec : ∀ {k x : Nat}, x < 4 ^ k →
    root k x * root k x ≤ x ∧ x < (root k x + 1) * (root k x + 1)
  | 0, x, h => by simp only [Nat.pow_zero] at h; simp only [root]; omega
  | k + 1, x, h => by
    obtain ⟨a, b⟩ := root_spec (k := k) (x := x / 4) (by rw [Nat.pow_succ] at h; omega)
    simp only [root]
    generalize root k (x / 4) = s at *
    have e : 2 * s * (2 * s) = 4 * (s * s) := by grind
    have f : (2 * s + 1 + 1) * (2 * s + 1 + 1) = 4 * ((s + 1) * (s + 1)) := by grind
    split <;> next q => refine ⟨?_, ?_⟩ <;> omega

/-- No other number is the square root. -/
theorem root_unique {k x r : Nat} (h : x < 4 ^ k) (lo : r * r ≤ x) (hi : x < (r + 1) * (r + 1)) :
    root k x = r := by
  obtain ⟨a, b⟩ := root_spec h
  have small : ¬ root k x + 1 ≤ r := fun q =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_self_le_mul_self q) lo) b
  have big : ¬ r + 1 ≤ root k x := fun q =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_self_le_mul_self q) a) hi
  omega

/-- The square root has half as many bits. -/
theorem root_lt {k x b : Nat} (h : x < 4 ^ k) (small : x < b * b) : root k x < b := by
  have a := (root_spec h).1
  refine Nat.lt_of_not_le fun q => ?_
  have := Nat.mul_self_le_mul_self q
  omega

/-! ## Controls -/

example : limbs 2 (2 ^ 128 + 7) = [.int u128 7, .int u128 1] ∧ limbs 1 (2 ^ 128) = [.int u128 0] ∧
    whole [.int u128 7, .int u128 1] = 2 ^ 128 + 7 := by decide +kernel

example : root 4 0 = 0 ∧ root 4 255 = 15 ∧ root 4 225 = 15 ∧ root 4 224 = 14 ∧
    root 128 (2 ^ 256 - 1) = 2 ^ 128 - 1 := by decide +kernel

end HairyCairoSpec.Cairo
