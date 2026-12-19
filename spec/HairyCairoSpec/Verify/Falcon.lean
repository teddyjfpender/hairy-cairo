import HairyCairoSpec.Felt

/-! # Falcon-512 public product verification

Specification of the two verification paths in OpenZeppelin Contracts
for Cairo 4.0.1, packages/account/src/falcon_512. The public key contains
the forward transform of the key polynomial. No private inputs occur.

Theorems below relate the *acceptance predicates*. They account for the
packed output split and offset in ntt/falcon512_packed.cairo, 16-lane
field sums in falcon.cairo, signed squaring and unreduced hash words in
zq.cairo, and the two signature layouts in verifier_impls.cairo.

The transform laws, canonical decoder agreement and a common hash-to-point
are explicit interfaces. Connecting those interfaces and the loop and
decoder models to the Cairo implementations and compiled instructions
requires separate proofs. This file makes no unforgeability claim.
-/

namespace HairyCairoSpec.Verify.Falcon

/-- Falcon-512 coefficient modulus. -/
def q : Nat := 12289

/-- Canonically decoded residue. -/
abbrev Coeff := Fin q

/-- Exactly 512 coefficients, indexed in the implementation's order. -/
abbrev Poly := Fin 512 → Coeff

/-- Accepted unreduced hash-to-point words satisfy 0 ≤ word < 5q. -/
abbrev MsgWord := Fin (5 * q)

/-- The complete hash-to-point output before deferred reduction. -/
abbrev Message := Fin 512 → MsgWord

/-- Pointwise products before reduction, as accepted by the inverse engine. -/
abbrev RawProducts := Fin 512 → Fin 151019521

/-- Upper endpoint of the release transform's bounded packed output. -/
def packedMax : Nat :=
  49024370611134669269799922931829256528406028171151256165276671757908967652

/-- A packed coordinate containing two shifted channels. -/
abbrev Packed := Fin (packedMax + 1)

/-- Split divisor in the generated packed transform. -/
def radix : Nat := 10633823966279326983230456482242756608

/-- Offset used before subtracting the high channel. -/
def offset : Nat := 4610229656480558268426730215781171709

/-- Low channel, congruent to the transformed signature coefficient. -/
def low (w : Packed) : Nat := w.val % radix

/-- High channel, congruent to the transformed product-hint coefficient. -/
def high (w : Packed) : Nat := w.val / radix

/-- Canonical reduction modulo the coefficient modulus. -/
def reduce (x : Nat) : Coeff := ⟨x % q, Nat.mod_lt _ (by decide)⟩

/-- Pointwise multiplication on canonical coefficients without early reduction. -/
def rawProducts (a b : Poly) : RawProducts := fun i =>
  ⟨(a i).val * (b i).val, by
    have h := Nat.mul_lt_mul_of_lt_of_lt (a i).isLt (b i).isLt
    exact h⟩

/-- Reduce every inverse-transform input. -/
def residues (p : RawProducts) : Poly := fun i => reduce (p i).val

/-- The four implementation-facing operations. -/
structure Transform where
  /-- Canonical forward transform. -/
  forward : Poly → Poly
  /-- Canonical inverse transform. -/
  inverse : Poly → Poly
  /-- Inverse transform taking the unreduced product words. -/
  inverseRaw : RawProducts → Poly
  /-- Two-channel forward transform used for the hint path. -/
  pair : Poly → Poly → Fin 512 → Packed

/-- Separate obligations for a concrete transform implementation. The
two round trips are stated for canonical coefficients. Neither one
assumes anything about a supplied hint or a verification outcome. -/
structure Laws (t : Transform) : Prop where
  /-- Recover a coefficient vector. -/
  inverse_forward : ∀ p, t.inverse (t.forward p) = p
  /-- Recover a transform-domain vector. -/
  forward_inverse : ∀ p, t.forward (t.inverse p) = p
  /-- The inverse engine can defer the input reduction. -/
  inverse_raw : ∀ p, t.inverseRaw p = t.inverse (residues p)
  /-- The first output channel agrees modulo q with the forward transform. -/
  first : ∀ a b i, low (t.pair a b i) % q = (t.forward a i).val
  /-- The second output channel agrees modulo q with the forward transform. -/
  second : ∀ a b i, high (t.pair a b i) % q = (t.forward b i).val

/-- Product derived by the direct verifier. The key is already transformed. -/
def product (t : Transform) (s key : Poly) : Poly :=
  t.inverseRaw (rawProducts (t.forward s) key)

/-- The exact direct bound is q² and is strictly below the 28-bit limit. -/
theorem rawProduct_bounds (p : RawProducts) (i : Fin 512) :
    (p i).val < q * q ∧ (p i).val < 2 ^ 28 ∧ (p i).val < PRIME := by
  have h := (p i).isLt
  exact ⟨h, Nat.lt_trans h (by decide), Nat.lt_trans h (by decide)⟩

/-- The generated subtraction in product_remainder. -/
def dividend (w : Packed) (key : Coeff) : Nat := low w * key.val + offset - high w

/-- Canonical remainder tested in each lane. -/
def remainder (w : Packed) (key : Coeff) : Nat := dividend w key % q

/-- The input fits a felt and splits exactly at bit 123. -/
theorem packed_layout (w : Packed) :
    w.val < PRIME ∧ radix = 2 ^ 123 ∧ low w + radix * high w = w.val :=
  ⟨Nat.lt_trans w.isLt (by decide), by decide, Nat.mod_add_div _ _⟩

/-- Splitting the bounded packed value yields the generated channel bounds. -/
theorem split_bounds (w : Packed) :
    low w < radix ∧ high w ≤ 4610229656480558268426730215781171428 := by
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  have h : w.val / radix < 4610229656480558268426730215781171429 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
    exact Nat.lt_of_lt_of_le w.isLt (by decide)
  exact Nat.le_of_lt_succ h

/-- Both the product with offset and the subsequent nonnegative
difference fit in the field. The quotient fits the native u128 division
path even though the input need not be a u128. -/
theorem dividend_bounds (w : Packed) (key : Coeff) :
    low w * key.val + offset < PRIME ∧ 281 ≤ dividend w key ∧
    dividend w key ≤ 696892263859772174404276392293994835411454 ∧
    dividend w key / q < 2 ^ 128 := by
  obtain ⟨lo, hi⟩ := split_bounds w
  have bound := Nat.mul_le_mul (Nat.le_sub_one_of_lt lo) (Nat.le_sub_one_of_lt key.isLt)
  have upper : low w * key.val + offset ≤ 696892263859772174404276392293994835411454 :=
    Nat.le_trans (Nat.add_le_add_right bound offset) (by decide)
  have lower : high w + 281 ≤ offset := Nat.le_trans (Nat.add_le_add_right hi 281) (by decide)
  have le : dividend w key ≤ 696892263859772174404276392293994835411454 :=
    Nat.le_trans (Nat.sub_le _ _) upper
  refine ⟨Nat.lt_of_le_of_lt upper (by decide), ?_, le, ?_⟩
  · unfold dividend
    omega
  · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < q)).mpr (Nat.lt_of_le_of_lt le (by decide))

private theorem modDiff {a b : Nat} (h : b ≤ a) :
    (a - b) % q = 0 ↔ a % q = b % q := by
  constructor
  · intro r
    calc
      a % q = (a - b + b) % q := by rw [Nat.sub_add_cancel h]
      _ = b % q := by rw [Nat.add_mod, r, Nat.zero_add, Nat.mod_mod]
  · intro e
    have ha := Nat.mod_add_div a q
    have hb := Nat.mod_add_div b q
    rw [e] at ha
    have diff : a - b = q * (a / q - b / q) := by
      rw [Nat.mul_sub]
      omega
    rw [diff, Nat.mul_mod_right]

/-- The fixed offset is a multiple of q. Checking the packed remainder
therefore enforces exactly one multiplication in the transform domain. -/
theorem remainder_zero_iff (w : Packed) (k : Coeff) :
    remainder w k = 0 ↔ high w % q = (low w % q * k.val) % q := by
  have hi := (split_bounds w).2
  have h : high w ≤ low w * k.val + offset :=
    Nat.le_trans (Nat.le_trans hi (by decide : 4610229656480558268426730215781171428 ≤ offset))
      (Nat.le_add_left _ _)
  unfold remainder dividend
  rw [modDiff h, Nat.add_mod, show offset % q = 0 by decide, Nat.add_zero, Nat.mod_mod,
      Nat.mod_mul_mod]
  exact eq_comm

/-- Natural sum of the first n entries, from an initial zero. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- The corresponding sequential felt252 accumulator. -/
def accumulate (f : Nat → Felt) : Nat → Felt
  | 0 => 0
  | n+1 => accumulate f n + f n

private theorem total_le {f : Nat → Nat} {cap : Nat} (h : ∀ i, f i ≤ cap) (n : Nat) :
    total f n ≤ n * cap := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add ih (h n)

private theorem total_zero (f : Nat → Nat) (n : Nat) :
    total f n = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨before, last⟩ i hi
      by_cases h : i = n
      · exact h.symm ▸ last
      · exact before i (by omega)
    · intro all
      exact ⟨fun i hi => all i (by omega), all n (by omega)⟩

private theorem accumulate_mod {g : Nat → Felt} {f : Nat → Nat}
    (same : ∀ i, (g i).val = f i) (n : Nat) :
    (accumulate g n).val = total f n % PRIME := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accumulate, total, Felt.val_add, ih, same, Nat.mod_add_mod]

-- The extension beyond the last coefficient is immaterial. Every loop
-- bound below is proved small enough to use the original index.
/-- Coordinate of a sequential loop index. -/
def index (i : Nat) : Fin 512 := ⟨i % 512, Nat.mod_lt _ (by decide)⟩

/-- Every valid lane of every one of the 32 iterations is in range. -/
theorem lane_index (b : Fin 32) (j : Fin 16) :
    (index (16 * b.val + j.val)).val = 16 * b.val + j.val :=
  Nat.mod_eq_of_lt (by have := b.isLt; have := j.isLt; omega)

/-- Natural value of one of the 16 remainder lanes. -/
def lane (t : Transform) (s key hint : Poly) (b : Fin 32) (j : Nat) : Nat :=
  let i := index (16 * b.val + j)
  remainder (t.pair s hint i) (key i)

/-- The first n terms of the felt252 product check in one block. -/
def laneSum (t : Transform) (s key hint : Poly) (b : Fin 32) (n : Nat) : Felt :=
  accumulate (fun j => Felt.ofNat' (lane t s key hint b j)) n

/-- No partial sum of 16 remainders can wrap. -/
theorem laneSum_exact (t : Transform) (s key hint : Poly) (b : Fin 32)
    {n : Nat} (hn : n ≤ 16) :
    (laneSum t s key hint b n).val = total (lane t s key hint b) n ∧
    total (lane t s key hint b) n ≤ 196608 := by
  have small : ∀ j, lane t s key hint b j ≤ 12288 := by
    intro j
    let i := index (16 * b.val + j)
    have h : dividend (t.pair s hint i) (key i) % q < q := Nat.mod_lt _ (by decide)
    exact Nat.le_sub_one_of_lt h
  have limit : total (lane t s key hint b) n ≤ 196608 :=
    Nat.le_trans (total_le small n) (Nat.mul_le_mul_right 12288 hn)
  have same : ∀ j, (Felt.ofNat' (lane t s key hint b j)).val = lane t s key hint b j := by
    intro j
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (small j) (by decide))]
  refine ⟨?_, limit⟩
  unfold laneSum
  rw [accumulate_mod same, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt limit (by decide))]

/-- All 32 blocks pass the production verifier's zero tests. -/
def ProductCheck (t : Transform) (s key hint : Poly) : Prop :=
  ∀ b : Fin 32, (laneSum t s key hint b 16).val = 0

/-- The unrolled zero checks are equivalent to testing every coordinate
separately. There is neither cancellation nor a leftover tail. -/
theorem productCheck_lanes (t : Transform) (s key hint : Poly) :
    ProductCheck t s key hint ↔
      ∀ i, remainder (t.pair s hint i) (key i) = 0 := by
  have block (b : Fin 32) :
      (laneSum t s key hint b 16).val = 0 ↔ ∀ j, j < 16 → lane t s key hint b j = 0 := by
    rw [(laneSum_exact t s key hint b (by decide : 16 ≤ 16)).1, total_zero]
  constructor
  · intro pass i
    let b : Fin 32 := ⟨i.val / 16, (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr i.isLt⟩
    have h := (block b).mp (pass b) (i.val % 16) (Nat.mod_lt _ (by decide))
    have pos : index (16 * b.val + i.val % 16) = i := by
      apply Fin.ext
      change (16 * (i.val / 16) + i.val % 16) % 512 = i.val
      rw [Nat.add_comm, Nat.mod_add_div, Nat.mod_eq_of_lt i.isLt]
    unfold lane at h
    rw [pos] at h
    exact h
  · intro h b
    apply (block b).mpr
    intro j _
    exact h (index (16 * b.val + j))

/-- The packed product check enforces the transform-domain equality.
Only channel agreement is used in this step. -/
theorem productCheck_forward {t : Transform} (laws : Laws t) (s key hint : Poly) :
    ProductCheck t s key hint ↔
      t.forward hint = residues (rawProducts (t.forward s) key) := by
  rw [productCheck_lanes]
  constructor
  · intro h
    funext i
    apply Fin.ext
    have eq := (remainder_zero_iff _ _).mp (h i)
    rw [laws.first, laws.second] at eq
    exact eq
  · intro h i
    apply (remainder_zero_iff _ _).mpr
    rw [laws.first, laws.second]
    exact congrArg (fun p : Poly => (p i).val) h

/-- A checked hint is exactly the independently computed direct product.
The inverse-after-forward law gives soundness. The opposite round trip
gives completeness for the correct supplied product. -/
theorem productCheck_iff {t : Transform} (laws : Laws t) (s key hint : Poly) :
    ProductCheck t s key hint ↔ hint = product t s key := by
  rw [productCheck_forward laws, product, laws.inverse_raw]
  constructor
  · intro h
    rw [← h, laws.inverse_forward]
  · intro h
    rw [h, laws.forward_inverse]

/-- Absolute value of the centered coefficient used by center_sq. -/
def magnitude (x : Coeff) : Nat := if x.val ≤ 6144 then x.val else q - x.val

/-- Reference squared centered norm of one coefficient. -/
def centerSq (x : Coeff) : Nat := magnitude x * magnitude x

/-- Canonical modular difference, including reduction of the raw word. -/
def difference (m : MsgWord) (b : Coeff) : Coeff := reduce (m.val + q - b.val)

/-- Branch-free signed residue squaring after the bounded division. -/
def shiftedSquare (r : Nat) : Felt :=
  Felt.ofInt ((r : Int) - 6144) * Felt.ofInt ((r : Int) - 6144)

/-- Arithmetic of center_sq_zq on the hint path. -/
def centerZq (x : Coeff) : Felt := shiftedSquare ((x.val + 6144) % q)

/-- Arithmetic of centered_difference_sq_raw on both paths. -/
def rawDifferenceSq (m : MsgWord) (b : Coeff) : Felt :=
  shiftedSquare ((m.val + 18433 - b.val) % q)

/-- Arithmetic of the direct path's comparison-based center_sq. -/
def centerDirect (x : Coeff) : Felt :=
  Felt.ofNat' (magnitude x) * Felt.ofNat' (magnitude x)

/-- Centering includes 6144 on the nonnegative side. -/
theorem magnitude_le (x : Coeff) : magnitude x ≤ 6144 := by
  unfold magnitude q
  split <;> omega

/-- Bound for either squared component of a norm summand. -/
theorem centerSq_le (x : Coeff) : centerSq x ≤ 6144 * 6144 :=
  Nat.mul_le_mul (magnitude_le x) (magnitude_le x)

/-- The shifted bounded coefficient needs only a one-bit quotient.
Every remainder produces a signed value in the declared interval. -/
theorem center_bounds (x : Coeff) :
    6144 ≤ x.val + 6144 ∧ x.val + 6144 ≤ 18432 ∧ (x.val + 6144) / q ≤ 1 ∧
    ∀ r : Coeff, -6144 ≤ (r.val : Int) - 6144 ∧ (r.val : Int) - 6144 ≤ 6144 := by
  have hx : x.val < 12289 := x.isLt
  unfold q
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro r
  have hr : r.val < 12289 := r.isLt
  omega

/-- Exact bounds from the bounded-integer operations on raw hash words. -/
theorem raw_bounds (m : MsgWord) (b : Coeff) :
    18433 ≤ m.val + 18433 ∧ m.val + 18433 ≤ 79877 ∧
    6145 ≤ m.val + 18433 - b.val ∧ (m.val + 18433 - b.val) / q ≤ 6 := by
  have hm : m.val < 61445 := m.isLt
  have hb : b.val < 12289 := b.isLt
  unfold q
  omega

private theorem intSquare (z : Int) :
    (Felt.ofInt z * Felt.ofInt z).val = (z * z % (PRIME : Int)).toNat := by
  have pos : 0 ≤ z % (PRIME : Int) := Int.emod_nonneg _ (by rw [PRIME_eq]; decide)
  have cast (x : Int) (hx : 0 ≤ x) : x.toNat % PRIME = (x % (PRIME : Int)).toNat := by
    have e := congrArg Int.toNat (Int.natCast_emod x.toNat PRIME)
    rw [Int.toNat_natCast, Int.toNat_of_nonneg hx] at e
    exact e
  rw [Felt.val_mul, Felt.val_ofInt, Int.mul_emod, ← Int.toNat_mul pos pos]
  exact cast _ (Int.mul_nonneg pos pos)

private theorem smallSquare (n : Nat) (hn : n ≤ 6144) :
    (((n : Int) * (n : Int)) % (PRIME : Int)).toNat = n * n := by
  have lt : n * n < PRIME := Nat.lt_of_le_of_lt (Nat.mul_le_mul hn hn) (by decide)
  rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt lt]

/-- The branch-free signed field square, including its negative inputs,
equals the same integer square as the reference branch. -/
theorem centerZq_val (x : Coeff) : (centerZq x).val = centerSq x := by
  have hx : x.val < 12289 := x.isLt
  unfold centerZq shiftedSquare centerSq magnitude
  rw [intSquare]
  by_cases h : x.val ≤ 6144
  · have eq : (((x.val + 6144) % q : Nat) : Int) - 6144 = (x.val : Int) := by
      rw [Nat.mod_eq_of_lt (by unfold q; omega)]
      omega
    rw [ite_eq_left h, eq]
    exact smallSquare _ h
  · have eq : (((x.val + 6144) % q : Nat) : Int) - 6144 = -((q - x.val : Nat) : Int) := by
      unfold q
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ite_eq_right h, eq, Int.neg_mul_neg]
    exact smallSquare _ (by unfold q; omega)

/-- Direct comparison and multiplication have no modular wrap. -/
theorem centerDirect_val (x : Coeff) : (centerDirect x).val = centerSq x := by
  have lt : magnitude x < PRIME := Nat.lt_of_le_of_lt (magnitude_le x) (by decide)
  have sq : magnitude x * magnitude x < PRIME := Nat.lt_of_le_of_lt (centerSq_le x) (by decide)
  unfold centerDirect centerSq
  rw [Felt.val_mul, Felt.val_ofNat', Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt sq]

/-- The unreduced hash word is centered and reduced in a single division.
Adding q before the subtraction prevents natural-number underflow. -/
theorem rawDifferenceSq_val (m : MsgWord) (b : Coeff) :
    (rawDifferenceSq m b).val = centerSq (difference m b) := by
  have hb : b.val < 12289 := b.isLt
  have plus : m.val + 18433 - b.val = m.val + q - b.val + 6144 := by
    unfold q
    omega
  rw [← centerZq_val, rawDifferenceSq, centerZq, plus]
  change (shiftedSquare ((m.val + q - b.val + 6144) % q)).val =
    (shiftedSquare (((m.val + q - b.val) % q + 6144) % q)).val
  rw [Nat.mod_add_mod]

/-- Natural reference summand at coefficient i. -/
def term (s p : Poly) (m : Message) (i : Nat) : Nat :=
  let j := index i
  centerSq (difference (m j) (p j)) + centerSq (s j)

/-- Field arithmetic of one summand. True selects the canonical
bounded-integer center_sq_zq path. -/
def fieldTerm (hinted : Bool) (s p : Poly) (m : Message) (i : Nat) : Felt :=
  let j := index i
  rawDifferenceSq (m j) (p j) + (if hinted then centerZq (s j) else centerDirect (s j))

/-- Each summand consists of two centered squares. -/
theorem term_bound (s p : Poly) (m : Message) (i : Nat) :
    term s p m i ≤ 2 * (6144 * 6144) := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (centerSq_le _) (centerSq_le _)

/-- Both paths compute the same reference summand in the Cairo field. -/
theorem fieldTerm_val (hinted : Bool) (s p : Poly) (m : Message) (i : Nat) :
    (fieldTerm hinted s p m i).val = term s p m i := by
  have lt : term s p m i < PRIME := Nat.lt_of_le_of_lt (term_bound s p m i) (by decide)
  cases hinted
  · change (rawDifferenceSq (m (index i)) (p (index i)) + centerDirect (s (index i))).val = _
    rw [Felt.val_add, rawDifferenceSq_val, centerDirect_val]
    exact Nat.mod_eq_of_lt lt
  · change (rawDifferenceSq (m (index i)) (p (index i)) + centerZq (s (index i))).val = _
    rw [Felt.val_add, rawDifferenceSq_val, centerZq_val]
    exact Nat.mod_eq_of_lt lt

/-- The actual sequential accumulator for either verifier after n lanes. -/
def counter (hinted : Bool) (s p : Poly) (m : Message) (n : Nat) : Felt :=
  accumulate (fieldTerm hinted s p m) n

/-- At every prefix the field accumulator equals the integer sum, is
below 2^36, and fits the final checked u64 conversion. -/
theorem accumulator_bounds (hinted : Bool) (s p : Poly) (m : Message) {n : Nat} (hn : n ≤ 512) :
    (counter hinted s p m n).val = total (term s p m) n ∧
    total (term s p m) n ≤ 512 * 2 * 6144^2 ∧
    total (term s p m) n < 2^36 ∧ total (term s p m) n < 2^64 := by
  have bound : total (term s p m) n ≤ 512 * 2 * 6144^2 :=
    Nat.le_trans (total_le (term_bound s p m) n)
      (Nat.le_trans (Nat.mul_le_mul_right (2 * (6144 * 6144)) hn) (by decide))
  have lt : total (term s p m) n < PRIME := Nat.lt_of_le_of_lt bound (by decide)
  refine ⟨?_, bound, Nat.lt_of_le_of_lt bound (by decide), Nat.lt_of_le_of_lt bound (by decide)⟩
  unfold counter
  rw [accumulate_mod (fieldTerm_val hinted s p m), Nat.mod_eq_of_lt lt]

/-- The inclusive Falcon-512 squared-norm threshold. -/
def limit : Nat := 34034726

/-- Mathematical norm of a proposed product and the signature. -/
def norm (s p : Poly) (m : Message) : Nat := total (term s p m) 512

/-- Direct verification after decoding and hash-to-point. -/
def Direct (t : Transform) (s key : Poly) (m : Message) : Prop :=
  (counter false s (product t s key) m 512).val ≤ limit

/-- Verification with a public product supplied by the signer. -/
def Hinted (t : Transform) (s key hint : Poly) (m : Message) : Prop :=
  ProductCheck t s key hint ∧ (counter true s hint m 512).val ≤ limit

/-- The direct comparison uses the mathematical norm, with equality accepted. -/
theorem direct_iff (t : Transform) (s key : Poly) (m : Message) :
    Direct t s key m ↔ norm s (product t s key) m ≤ limit := by
  unfold Direct norm
  rw [(accumulator_bounds false s (product t s key) m (by decide : 512 ≤ 512)).1]

/-- Main equivalence. The additional check binds the supplied polynomial
to the direct result even in cases where a different polynomial might
pass the norm test alone. -/
theorem verify_iff {t : Transform} (laws : Laws t) (s key hint : Poly) (m : Message) :
    Hinted t s key hint m ↔ hint = product t s key ∧ Direct t s key m := by
  rw [Hinted, productCheck_iff laws, direct_iff, norm,
      (accumulator_bounds true s hint m (by decide : 512 ≤ 512)).1]
  constructor
  · rintro ⟨eq, h⟩
    exact ⟨eq, eq ▸ h⟩
  · rintro ⟨eq, h⟩
    exact ⟨eq, eq.symm ▸ h⟩

/-- Both directions for the correct supplied hint. -/
theorem correct_hint {t : Transform} (laws : Laws t) (s key : Poly) (m : Message) :
    Hinted t s key (product t s key) m ↔ Direct t s key m := by
  simp only [verify_iff laws, true_and]

/-- An incorrect hint cannot pass, independently of the norm. -/
theorem reject_wrong_hint {t : Transform} (laws : Laws t) {s key hint : Poly} (m : Message)
    (bad : hint ≠ product t s key) : ¬ Hinted t s key hint m :=
  fun h => bad ((verify_iff laws s key hint m).mp h).1

/-- Removing the existential public witness preserves the predicate. -/
theorem exists_hint {t : Transform} (laws : Laws t) (s key : Poly) (m : Message) :
    (∃ hint, Hinted t s key hint m) ↔ Direct t s key m := by
  constructor
  · rintro ⟨hint, h⟩
    exact ((verify_iff laws s key hint m).mp h).2
  · intro h
    exact ⟨product t s key, (correct_hint laws s key m).mpr h⟩

/-- Neither comparison rounds the threshold down to a strict bound. -/
theorem exact_boundary {t : Transform} (laws : Laws t) {s key : Poly} {m : Message}
    (h : norm s (product t s key) m = 34034726) :
    Direct t s key m ∧ Hinted t s key (product t s key) m := by
  have direct := (direct_iff t s key m).mpr (Nat.le_of_eq h)
  exact ⟨direct, (correct_hint laws s key m).mpr direct⟩

/-! ## Public wire layouts

The direct signature has 29 packed coefficient words and two salt words.
The hint variant appends 29 more words. The key is a separately decoded
29-word transform. An absent decoding or hash result is a rejection.
Key registration and the account's authorization rules are outside the
signature verifier modeled here.
-/

/-- Codec and challenge-generation interface. The shared challenge
function receives exactly the message hash and two salt words. -/
structure Codec where
  /-- Canonical polynomial unpacked by the u16 decoder. -/
  unpackDirect : List Felt → Option Poly
  /-- Canonical polynomial unpacked by the bounded-integer decoder. -/
  unpackHint : List Felt → Option Poly
  /-- SHAKE hash-to-point result, including the possibility of failure. -/
  challenge : Felt → Felt → Felt → Option Message

/-- Data common to the two verification paths. -/
structure Input where
  /-- Signature polynomial. -/
  s : Poly
  /-- Transformed public key. -/
  key : Poly
  /-- Unreduced accepted challenge words. -/
  msg : Message

/-- Decode the 31-word body and the separate key. -/
def decode (c : Codec) (unpack : List Felt → Option Poly) (hash : Felt)
    (key body : List Felt) : Option Input := do
  guard (key.length == 29 && body.length == 31)
  let h ← unpack key
  let s ← unpack (body.take 29)
  let a ← body[29]?
  let b ← body[30]?
  let m ← c.challenge hash a b
  return ⟨s, h, m⟩

/-- Acceptance of the 31-felt public signature. -/
def PublicDirect (t : Transform) (c : Codec) (hash : Felt) (key sig : List Felt) : Prop :=
  ∃ d, decode c c.unpackDirect hash key sig = some d ∧ Direct t d.s d.key d.msg

/-- Acceptance of the 60-felt public signature. -/
def PublicHinted (t : Transform) (c : Codec) (hash : Felt) (key sig : List Felt) : Prop :=
  sig.length = 60 ∧ ∃ d hint,
    decode c c.unpackHint hash key (sig.take 31) = some d ∧
    c.unpackHint (sig.drop 31) = some hint ∧ Hinted t d.s d.key hint d.msg

/-- Full public-predicate characterization. Decoder agreement includes
agreement on malformed encodings. The suffix has to decode to precisely
the product computed from the accepted common body. -/
theorem public_iff {t : Transform} (laws : Laws t) {c : Codec}
    (same : c.unpackHint = c.unpackDirect) (hash : Felt) (key sig : List Felt) :
    PublicHinted t c hash key sig ↔
      sig.length = 60 ∧ ∃ d,
        decode c c.unpackDirect hash key (sig.take 31) = some d ∧
        c.unpackHint (sig.drop 31) = some (product t d.s d.key) ∧
        Direct t d.s d.key d.msg := by
  rw [PublicHinted, same]
  constructor
  · rintro ⟨len, d, hint, body, suffix, ok⟩
    obtain ⟨eq, direct⟩ := (verify_iff laws d.s d.key hint d.msg).mp ok
    exact ⟨len, d, body, by rw [suffix, eq], direct⟩
  · rintro ⟨len, d, body, suffix, direct⟩
    exact ⟨len, d, product t d.s d.key, body, suffix, (correct_hint laws _ _ _).mpr direct⟩

/-- Strip the 29-felt hint from any accepted signature. No assumption
about a canonical encoder or existence of a chosen hint is needed. -/
theorem public_sound {t : Transform} (laws : Laws t) {c : Codec}
    (same : c.unpackHint = c.unpackDirect) {hash : Felt} {key sig : List Felt}
    (ok : PublicHinted t c hash key sig) : PublicDirect t c hash key (sig.take 31) := by
  obtain ⟨_, d, body, _, direct⟩ := (public_iff laws same hash key sig).mp ok
  exact ⟨d, body, direct⟩

/-- Invalid packing or an incorrect public product cannot be hidden in
the suffix, even if the common signature would pass direct verification. -/
theorem public_reject_wrong_hint {t : Transform} (laws : Laws t) {c : Codec}
    (same : c.unpackHint = c.unpackDirect) {hash : Felt} {key sig : List Felt} {d : Input}
    (body : decode c c.unpackDirect hash key (sig.take 31) = some d)
    (bad : c.unpackHint (sig.drop 31) ≠ some (product t d.s d.key)) :
    ¬ PublicHinted t c hash key sig := by
  intro ok
  obtain ⟨_, e, other, suffix, _⟩ := (public_iff laws same hash key sig).mp ok
  rw [body] at other
  have eq := Option.some.inj other
  subst e
  exact bad suffix

/-- Public equality when the supplied suffix encodes the direct product.
Failure of body decoding or hash-to-point still rejects both variants. -/
theorem public_correct_hint {t : Transform} (laws : Laws t) {c : Codec}
    (same : c.unpackHint = c.unpackDirect) {hash : Felt} {key sig : List Felt}
    (len : sig.length = 60)
    (correct : ∀ d, decode c c.unpackDirect hash key (sig.take 31) = some d →
      c.unpackHint (sig.drop 31) = some (product t d.s d.key)) :
    PublicHinted t c hash key sig ↔ PublicDirect t c hash key (sig.take 31) := by
  constructor
  · exact public_sound laws same
  · rintro ⟨d, body, direct⟩
    exact (public_iff laws same hash key sig).mpr ⟨len, d, body, correct d body, direct⟩

/-- If every canonical polynomial has a 29-felt encoding, existence of
an acceptable extension of a direct signature is equivalent to direct
acceptance. The hypothesis concerns encoding only. -/
theorem public_exists_hint {t : Transform} (laws : Laws t) {c : Codec}
    (same : c.unpackHint = c.unpackDirect)
    (encodable : ∀ p, ∃ words, List.length words = 29 ∧ c.unpackHint words = some p)
    (hash : Felt) (key body : List Felt) (len : body.length = 31) :
    (∃ suffix, List.length suffix = 29 ∧ PublicHinted t c hash key (body ++ suffix)) ↔
      PublicDirect t c hash key body := by
  constructor
  · rintro ⟨suffix, _, ok⟩
    have direct := public_sound laws same ok
    rw [List.take_left' len] at direct
    exact direct
  · rintro ⟨d, decoded, direct⟩
    obtain ⟨words, size, packed⟩ := encodable (product t d.s d.key)
    refine ⟨words, size, (public_iff laws same hash key _).mpr ?_⟩
    rw [List.length_append, len, size, List.take_left' len, List.drop_left' len]
    exact ⟨rfl, d, decoded, packed, direct⟩

end HairyCairoSpec.Verify.Falcon
