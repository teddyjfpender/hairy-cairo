import HairyCairoSpec.Math.ScalarConstant
import HairyCairoSpec.Math.PairConstant

/-! # Integer inclusion and removal of a nonzero wrapper

An upcast is valid on an entire interval. Both endpoints are checked before
looking at the argument. The operation keeps the mathematical integer and
its cell encoding. A field result denotes the residue of that integer.
-/

namespace HairyCairoSpec.Math.Cast

/-- One version for the two representation-preserving conversions. -/
def version := "hc-math/cast/v1"

/-- Unwrapping is a distinct operation even for strictly positive types. -/
inductive Op where
  /-- Inclusion of the complete input interval in a scalar target. -/
  | upcast
  /-- Return the same value without its NonZero wrapper. -/
  | unwrap
  deriving DecidableEq, Repr

/-- Scalar numeric types and the two-word unsigned integer. -/
inductive Kind where
  /-- A single signed or unsigned field cell. -/
  | scalar (k : ScalarConstant.Kind)
  /-- A u256 in little-endian limb order. -/
  | pair
  deriving DecidableEq, Repr

/-- The base types of input and result before adding any wrapper. -/
structure Rule where
  /-- Conversion requested. -/
  op : Op
  /-- Input base type. -/
  source : Kind
  /-- Result type. -/
  target : Kind
  deriving DecidableEq, Repr

/-- The source bounds of a field permit both signed integer representatives. -/
def bounds (p : Int) : Kind → Int × Int
  | .scalar k => ScalarConstant.interval p k
  | .pair => (0, 2^256-1)

/-- Supported numeric endpoints. Address types are outside this domain. -/
def Supported (p : Int) : Kind → Prop
  | .scalar k => ScalarConstant.Legal p k ∧ ScalarConstant.wrappable k = true
  | .pair => True

instance (p : Int) (k : Kind) : Decidable (Supported p k) := by
  cases k <;> unfold Supported <;> infer_instance

/-- Raw representability before field encoding. -/
abbrev Fits (p : Int) (k : Kind) (z : Int) :=
  (bounds p k).1 ≤ z ∧ z ≤ (bounds p k).2

/-- Entire-interval inclusion, including either endpoint. -/
abbrev Included (p : Int) (s t : Kind) :=
  (bounds p t).1 ≤ (bounds p s).1 ∧ (bounds p s).2 ≤ (bounds p t).2

/-- A nonzero type has to contain some nonzero integer. The pair is
available only for unwrapping with its exact type preserved. -/
abbrev Legal (p : Int) (r : Rule) :=
  2^128 < p ∧ Supported p r.source ∧ Supported p r.target ∧ Included p r.source r.target ∧
    (r.op = .upcast → r.source ≠ .pair ∧ r.target ≠ .pair) ∧
    (r.op = .unwrap → r.source = r.target ∧
      ((bounds p r.source).1 < 0 ∨ 0 < (bounds p r.source).2))

/-- A field input uses its unique canonical representative. -/
abbrev Input (p : Int) (r : Rule) (z : Int) :=
  Fits p r.source z ∧ (r.op = .unwrap → z ≠ 0) ∧ (r.source = .scalar .field → 0 ≤ z)

/-- Numeric encoding without any implicit truncation of a machine integer. -/
def encode (p : Int) : Kind → Int → List Nat
  | .scalar _, z => [(ScalarConstant.residue p z).toNat]
  | .pair, z => PairConstant.split z.toNat

/-- The mathematical interpretation of cells at a specified endpoint. -/
def read (p : Int) : Kind → List Nat → Int
  | .scalar k, cells =>
    let n : Int := (cells[0]?.getD 0 : Nat)
    if k = .field then n else ScalarConstant.decode p k n
  | .pair, cells => ((cells[0]?.getD 0 + 2^128 * cells[1]?.getD 0 : Nat) : Int)

/-- Field values are read as canonical residues. -/
def normalized (p : Int) (k : Kind) (z : Int) : Int :=
  if k = .scalar .field then ScalarConstant.residue p z else z

variable {p z : Int} {s t k : Kind} {r : Rule}

private theorem ordered (h : Supported p k) : (bounds p k).1 ≤ (bounds p k).2 := by
  cases k with
  | scalar _ => exact h.1.2.2.1
  | pair => change (0 : Int) ≤ 2^256-1; decide

theorem included_iff (h : Supported p s) :
    Included p s t ↔ ∀ n, Fits p s n → Fits p t n := by
  have := ordered h
  constructor
  · exact fun ⟨a, b⟩ _ ⟨c, d⟩ => ⟨Int.le_trans a c, Int.le_trans d b⟩
  · intro all
    exact ⟨(all _ ⟨Int.le_refl _, this⟩).1, (all _ ⟨this, Int.le_refl _⟩).2⟩

theorem inhabited (h : Legal p r) : ∃ n, Input p r n := by
  have order := ordered h.2.1
  have nz := h.2.2.2.2.2
  by_cases field : r.source = .scalar .field
  · refine ⟨1, ?_, fun _ => by decide, fun _ => by decide⟩
    rw [field]
    change 1 - p ≤ 1 ∧ 1 ≤ p - 1
    omega
  by_cases neg : (bounds p r.source).1 < 0
  · exact ⟨_, ⟨Int.le_refl _, order⟩, fun _ => Int.ne_of_lt neg, fun eq => False.elim (field eq)⟩
  · refine ⟨_, ⟨order, Int.le_refl _⟩, ?_, fun eq => False.elim (field eq)⟩
    intro unwrap
    have := nz unwrap
    omega

theorem fits_target (h : Legal p r) (inside : Input p r z) : Fits p r.target z :=
  (included_iff h.2.1).mp h.2.2.2.1 z inside.1

theorem same_cells (h : Legal p r) :
    encode p r.target z = encode p r.source z := by
  by_cases unwrap : r.op = .unwrap
  · rw [(h.2.2.2.2.2 unwrap).1]
  have up : r.op = .upcast := by cases op : r.op <;> simp_all
  obtain ⟨a, b⟩ := h.2.2.2.2.1 up
  cases left : r.source <;> cases right : r.target <;> first | rfl | contradiction

theorem small (hp : 2^128 < p) (h : Supported p k) (inside : Fits p k z) :
    ∀ n ∈ encode p k z, (n : Int) < p := by
  cases k with
  | scalar k =>
    have valid : ScalarConstant.Admits p k false z :=
      ⟨h.1, inside.1, inside.2, by simp⟩
    have range := ScalarConstant.canonical valid
    intro n hn
    simp only [encode, List.mem_singleton] at hn
    omega
  | pair =>
    change 0 ≤ z ∧ z ≤ 2^256-1 at inside
    intro n hn
    simp only [encode, PairConstant.split, List.mem_cons, List.not_mem_nil, or_false] at hn
    omega

/-- The nonzero premise can be observed in the physical cells. -/
theorem unwrap_nonzero (h : Legal p r) (inside : Input p r z) (op : r.op = .unwrap) :
    ∃ n ∈ encode p r.source z, n ≠ 0 := by
  have nz := inside.2.1 op
  have domain := h.2.1
  have range := inside.1
  cases k : r.source with
  | scalar s =>
    rw [k] at domain range
    have valid : ScalarConstant.Admits p s true z :=
      ⟨domain.1, range.1, range.2, fun _ => ⟨domain.2, nz⟩⟩
    have := ScalarConstant.nonzero valid
    have := (ScalarConstant.canonical valid).2.2.1
    exact ⟨_, List.mem_singleton_self _, by omega⟩
  | pair =>
    rw [k] at range
    change 0 ≤ z ∧ z ≤ 2^256-1 at range
    simp [encode, PairConstant.split]
    omega

theorem read_encode (h : Supported p k) (inside : Fits p k z) :
    read p k (encode p k z) = normalized p k z := by
  cases k with
  | scalar k =>
    have valid : ScalarConstant.Admits p k false z :=
      ⟨h.1, inside.1, inside.2, by simp⟩
    have nonneg := (ScalarConstant.canonical valid).2.2.1
    by_cases field : k = .field
    · simp [read, encode, normalized, field, Int.toNat_of_nonneg nonneg]
    · simp [read, encode, normalized, field, Int.toNat_of_nonneg nonneg,
        ScalarConstant.recovers valid field]
  | pair =>
    change 0 ≤ z ∧ z ≤ 2^256-1 at inside
    simp [read, encode, PairConstant.split, normalized, Nat.mod_add_div, Int.toNat_of_nonneg inside.1]

/-- For u256 the mathematical domain coincides exactly with the two
bounded limbs, with the nonzero requirement on their aggregate. -/
theorem pair_iff (p z : Int) :
    Input p ⟨.unwrap, .pair, .pair⟩ z ↔
      ∃ lo hi, PairConstant.Admits true lo hi ∧ z = (PairConstant.value lo hi : Int) ∧
        encode p .pair z = [lo.toNat, hi.toNat] := by
  constructor
  · intro inside
    have nz := inside.2.1 rfl
    have range : 0 ≤ z ∧ z ≤ 2^256-1 := inside.1
    obtain ⟨lo, hi, valid, same⟩ :=
      PairConstant.represents (wrapped := true) (n := z.toNat) (by omega) (by omega)
    refine ⟨lo, hi, valid, by omega, ?_⟩
    rw [encode, ← same]
    exact PairConstant.decode_encode valid
  · rintro ⟨lo, hi, valid, rfl, _⟩
    have low := PairConstant.nonzero valid
    have high := PairConstant.bounded valid
    exact ⟨by change 0 ≤ _ ∧ _ ≤ (2^256-1 : Int); omega, fun _ => by omega, fun _ => by omega⟩

theorem read_input (h : Legal p r) (inside : Input p r z) :
    read p r.source (encode p r.source z) = z := by
  rw [read_encode h.2.1 inside.1]
  unfold normalized
  split
  next field => simp [ScalarConstant.residue, Int.not_lt_of_ge (inside.2.2 field)]
  next => rfl

theorem unique {w : Int} (h : Legal p r) (hz : Input p r z) (hw : Input p r w)
    (same : encode p r.source z = encode p r.source w) : z = w := by
  rw [← read_input h hz, ← read_input h hw, same]

end HairyCairoSpec.Math.Cast
