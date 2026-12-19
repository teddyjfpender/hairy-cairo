import HairyCairoSpec.Refine.Libfuncs.Guarantee

/-! # A six-cell range-check witness for unsigned 128-bit multiplication

Write `B = 2^64`, `D = B²` and `a = a₁ B + a₀`. Biasing the middle
coefficient by B makes a *single* unsigned witness sufficient. The two
partial products and their accompanying sums fit below the field prime,
even when the full product exceeds it.

The theorem concerns the arithmetic relation `Sierra.MulOK`. Accounting
for the changed range-check pointer and relocating the surrounding code
are separate obligations of a replacement verifier.
-/

namespace HairyCairoSpec.Opt.Wide

open HairyCairoSpec

local notation "B" => (2 ^ 64 : Nat)
local notation "D" => (2 ^ 128 : Nat)
local notation "scale" => (Felt.ofInt (2 ^ 64))
local notation "bias" => (Felt.ofInt (2 ^ 128))

/-- The unsigned witness. For a genuine product the subtraction is exact. -/
def witness (hi a₁ b : Nat) : Nat := hi * B + B - a₁ * b

/-- The two equations checked in place of a full-width field product. -/
def Equations (a₀ a₁ b hi lo x : Nat) : Prop :=
  hi * B + B = x + a₁ * b ∧ x * B + lo = a₀ * b + D

private theorem shuffle {u v w x y z : Nat} (h : u + v = x + y) :
    y + z = u + w ↔ x + w = z + v := by omega

private theorem scale_upper {hi x a₁ b : Nat} (upper : hi * B + B = x + a₁ * b) :
    hi * D + D = x * B + a₁ * b * B := by
  have res := congrArg (· * B) upper
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc hi, show B * B = D from rfl] at res
  exact res

/-- Cancel the common middle coefficient over the naturals. No bound or
field assumption is needed for this direction. -/
theorem product_sound {a a₀ a₁ b hi lo x : Nat} (split : a = a₁ * B + a₀)
    (eqs : Equations a₀ a₁ b hi lo x) : a * b = hi * D + lo := by
  obtain ⟨upper, lower⟩ := eqs
  have scaled := scale_upper upper
  rw [split, Nat.add_mul, Nat.mul_right_comm a₁ B b]
  exact (shuffle scaled).mpr lower

/-- The first equation alone determines the witness. -/
theorem witness_unique {a₀ a₁ b hi lo x : Nat} (eqs : Equations a₀ a₁ b hi lo x) :
    x = witness hi a₁ b := by
  rw [witness, eqs.1, Nat.add_sub_cancel]

/-- Since `lo < D`, the biased residual is positive. For the upper bound,
`a₀*b ≤ (B−1)(D−1)` leaves room for the entire bias D below B⋅D. -/
theorem witness_complete {a a₀ a₁ b hi lo : Nat} (split : a = a₁ * B + a₀)
    (h₀ : a₀ < B) (hb : b < D) (hl : lo < D) (product : a * b = hi * D + lo) :
    0 < witness hi a₁ b ∧ witness hi a₁ b < D ∧
      Equations a₀ a₁ b hi lo (witness hi a₁ b) := by
  have bound := Nat.mul_le_mul (show a₀ ≤ B - 1 by omega) (show b ≤ D - 1 by omega)
  rw [split, Nat.add_mul, Nat.mul_right_comm a₁ B b] at product
  have positive : a₁ * b < hi * B + B := by omega
  have upper : hi * B + B = witness hi a₁ b + a₁ * b :=
    (Nat.sub_add_cancel (Nat.le_of_lt positive)).symm
  have scaled := scale_upper upper
  have lower : witness hi a₁ b * B + lo = a₀ * b + D := (shuffle scaled).mp product
  exact ⟨by omega, by omega, upper, lower⟩

/-- Exact characterization with one bounded unsigned witness. The upper
split limb need not be bounded for this natural-number identity. -/
theorem product_iff {a a₀ a₁ b hi lo : Nat} (split : a = a₁ * B + a₀)
    (h₀ : a₀ < B) (hb : b < D) (hl : lo < D) :
    a * b = hi * D + lo ↔ ∃ x, x < D ∧ Equations a₀ a₁ b hi lo x := by
  constructor
  · intro product
    exact ⟨_, (witness_complete split h₀ hb hl product).2⟩
  · rintro ⟨x, _, eqs⟩
    exact product_sound split eqs

private theorem val_scale : (scale).val = B := by decide
private theorem val_bias : (bias).val = D := by decide

/-- A plain range check plus a shifted copy enforces a 64-bit low limb. -/
theorem shifted_iff {a₀ : Felt} (h : a₀.val < D) :
    (a₀ + Felt.ofInt (2 ^ 128 - 2 ^ 64)).val < D ↔ a₀.val < B := by
  have hp := two_pow_251_lt_PRIME
  have fix : (Felt.ofInt (2 ^ 128 - 2 ^ 64)).val = D - B := by decide
  rw [Felt.val_add, fix, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The initial field split is exact with only a 128-bit check of a₁.
The input bound then forces the *stronger* 64-bit bound on that limb. -/
theorem split_iff {a a₀ a₁ : Felt} (ha : a.val < D) (h₀ : a₀.val < B) (h₁ : a₁.val < D) :
    a = a₁ * scale + a₀ ↔ a.val = a₁.val * B + a₀.val ∧ a₁.val < B := by
  constructor
  · intro split
    have exactSplit := Refine.exact_split64 h₁ h₀ split
    exact ⟨exactSplit, by omega⟩
  · rintro ⟨eq, _⟩
    have hp := two_pow_251_lt_PRIME
    apply Fin.ext
    rw [Felt.val_add, Refine.exact_scale64 h₁, Nat.mod_eq_of_lt (by omega)]
    exact eq

private theorem sum_iff {p q r s : Felt} (left : p.val + q.val < PRIME)
    (right : r.val + s.val < PRIME) :
    p + q = r + s ↔ p.val + q.val = r.val + s.val := by
  constructor
  · intro h
    have eq := congrArg Fin.val h
    rw [Felt.val_add_of_lt left, Felt.val_add_of_lt right] at eq
    exact eq
  · intro eq
    apply Fin.ext
    rw [Felt.val_add_of_lt left, Felt.val_add_of_lt right]
    exact eq

/-- The high equation is equivalent over the field and the naturals. -/
theorem upper_iff {a₁ b hi x : Felt} (h₁ : a₁.val < B) (hb : b.val < D)
    (hh : hi.val < D) (hx : x.val < D) :
    hi * scale + scale = x + a₁ * b ↔ hi.val * B + B = x.val + a₁.val * b.val := by
  have hp := two_pow_251_lt_PRIME
  obtain ⟨mul, small⟩ := Refine.exact_product h₁ hb
  have left : (hi * scale).val + (scale).val < PRIME := by
    rw [Refine.exact_scale64 hh, val_scale]
    omega
  have right : x.val + (a₁ * b).val < PRIME := by omega
  rw [sum_iff left right, Refine.exact_scale64 hh, val_scale, mul]

/-- The low equation is equivalent over the field and the naturals. -/
theorem lower_iff {a₀ b lo x : Felt} (h₀ : a₀.val < B) (hb : b.val < D)
    (hl : lo.val < D) (hx : x.val < D) :
    x * scale + lo = a₀ * b + bias ↔ x.val * B + lo.val = a₀.val * b.val + D := by
  have hp := two_pow_251_lt_PRIME
  obtain ⟨mul, small⟩ := Refine.exact_product h₀ hb
  have left : (x * scale).val + lo.val < PRIME := by
    rw [Refine.exact_scale64 hx]
    omega
  have right : (a₀ * b).val + (bias).val < PRIME := by
    rw [val_bias]
    omega
  rw [sum_iff left right, Refine.exact_scale64 hx, mul, val_bias]

/-- All constraints on the three auxiliary cells. Exactly six values
must be within the range-check builtin's unsigned 128-bit domain. -/
structure Checked (a b hi lo a₀ a₁ x : Felt) : Prop where
  /-- Low split limb. -/
  limb₀ : a₀.val < D
  /-- Shifted low limb, excluding values at or above B. -/
  shifted : (a₀ + Felt.ofInt (2 ^ 128 - 2 ^ 64)).val < D
  /-- High split limb, initially bounded only by D. -/
  limb₁ : a₁.val < D
  /-- Biased middle coefficient. -/
  middle : x.val < D
  /-- High output from the original multiplication hint. -/
  high : hi.val < D
  /-- Low output from the original multiplication hint. -/
  low : lo.val < D
  /-- Split of the first operand. -/
  split : a = a₁ * scale + a₀
  /-- High partial product. -/
  upper : hi * scale + scale = x + a₁ * b
  /-- Low partial product. -/
  lower : x * scale + lo = a₀ * b + bias

variable {a b hi lo a₀ a₁ x : Felt}

theorem Checked.natural (checks : Checked a b hi lo a₀ a₁ x) (ha : a.val < D) (hb : b.val < D) :
    a₀.val < B ∧ a₁.val < B ∧ a.val = a₁.val * B + a₀.val ∧
      Equations a₀.val a₁.val b.val hi.val lo.val x.val := by
  have h₀ := (shifted_iff checks.limb₀).mp checks.shifted
  obtain ⟨split, h₁⟩ := (split_iff ha h₀ checks.limb₁).mp checks.split
  exact ⟨h₀, h₁, split, (upper_iff h₁ hb checks.high checks.middle).mp checks.upper,
    (lower_iff h₀ hb checks.low checks.middle).mp checks.lower⟩

/-- The verifier precondition needs bounds only for the original operands.
The checks themselves establish the output ranges and full product. -/
theorem Checked.sound (checks : Checked a b hi lo a₀ a₁ x) (ha : a.val < D) (hb : b.val < D) :
    Sierra.MulOK a b hi lo := by
  obtain ⟨_, _, split, eqs⟩ := checks.natural ha hb
  exact ⟨checks.high, checks.low, product_sound split eqs⟩

/-- No assignment can alter a split limb or the middle coefficient. -/
theorem Checked.canonical (checks : Checked a b hi lo a₀ a₁ x) (ha : a.val < D) (hb : b.val < D) :
    a₀.val = a.val % B ∧ a₁.val = a.val / B ∧ x.val = witness hi.val (a.val / B) b.val := by
  obtain ⟨h₀, _, split, eqs⟩ := checks.natural ha hb
  have q : a₁.val = a.val / B := by omega
  exact ⟨by omega, q, by rw [witness_unique eqs, q]⟩

private theorem lift_exact {n : Nat} (h : n < D) : (Felt.ofNat' n).val = n := by
  have hp := two_pow_251_lt_PRIME
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Conversely every valid product has a satisfying assignment. This
equivalence is independent of the algorithm used to supply the hints. -/
theorem mulOK_iff (ha : a.val < D) (hb : b.val < D) :
    Sierra.MulOK a b hi lo ↔ ∃ a₀ a₁ x, Checked a b hi lo a₀ a₁ x := by
  constructor
  · rintro ⟨hh, hl, product⟩
    let lowCell := Felt.ofNat' (a.val % B)
    let highCell := Felt.ofNat' (a.val / B)
    have lowVal : lowCell.val = a.val % B := lift_exact (by omega)
    have highVal : highCell.val = a.val / B := lift_exact (by omega)
    have h₀ : lowCell.val < B := by omega
    have h₁ : highCell.val < B := by omega
    have split : a.val = highCell.val * B + lowCell.val := by omega
    obtain ⟨n, bound, upper, lower⟩ := (product_iff split h₀ hb hl).mp product
    let middle := Felt.ofNat' n
    have val : middle.val = n := lift_exact bound
    have hx : middle.val < D := by rw [val]; exact bound
    have l : lowCell.val < D := by omega
    have h : highCell.val < D := by omega
    refine ⟨lowCell, highCell, middle, l, (shifted_iff l).mpr h₀, h, hx, hh, hl,
      (split_iff ha h₀ h).mpr ⟨split, h₁⟩, ?_, ?_⟩
    · apply (upper_iff h₁ hb hh hx).mpr
      rw [val]
      exact upper
    · apply (lower_iff h₀ hb hl hx).mpr
      rw [val]
      exact lower
  · rintro ⟨_, _, _, checks⟩
    exact checks.sound ha hb

end HairyCairoSpec.Opt.Wide
