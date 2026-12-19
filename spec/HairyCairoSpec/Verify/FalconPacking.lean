import HairyCairoSpec.Verify.Falcon

/-! # Falcon-512 channel separation and canonical public encodings

The two OpenZeppelin SHAKE verification paths share a straight-line
forward graph. The release generator emits input selection, multiplication
by a nonnegative integer constant, addition and subtraction. Signed
intermediates are evaluated modulo the Cairo prime. Only the final
shifted words are split or reduced.

This file derives both channel laws from equalities on those full field
outputs, with two options for the range evidence. One uses successful
u128 conversions and the release bound on paired outputs. The other
checks inclusive integer intervals at the graph outputs.

The public decoding model follows packing.cairo. It separates the two
u128 halves of each felt and extracts base-12289 digits, retaining the
same canonicality checks for both conversions. Theorems at the end
instantiate the acceptance results in Falcon.lean. The graph, its
link to the two generated implementations, the inverse laws and a
common SHAKE hash-to-point are explicit parameters. There is no claim
of compiled-code correspondence or cryptographic security here.
-/

namespace HairyCairoSpec.Verify.Falcon.Packing

/-- Single-channel SHIFT in falcon512_fast.cairo. -/
def shift : Nat := 2305326338167692580222332728864932068

/-- Shift added to each packed output in falcon512_packed.cairo. -/
def packedShift : Nat :=
  24514434464902569737890716095450786234623858079711296900889232103843037412

/-- Maximum shifted channel value, the upper bound of Bound2562. -/
def channelMax : Nat := 4610229656480558268426730215781171428

/-- Check all three release constants against the modulus and the
123-bit split. The last equality is the exact joint bound, not a
separate upper bound on each decoded residue. -/
theorem constants :
    shift % q = 0 ∧ packedShift = shift + radix * shift ∧
    channelMax < radix ∧ packedMax = (1 + radix) * channelMax := by decide

/-! ## The signed linear calculation and its embedding in the field -/

/-- A single output expression. Sharing of subexpressions is irrelevant
to evaluation. No products of two data-dependent operands are allowed. -/
inductive Expr where
  /-- A particular coefficient of the input polynomial. -/
  | input (i : Fin 512)
  /-- Multiplication by the same fixed root in both evaluations. -/
  | scale (k : Nat) (x : Expr)
  /-- Addition in a butterfly. -/
  | plus (x y : Expr)
  /-- Subtraction in a butterfly. -/
  | minus (x y : Expr)

/-- One expression for each transformed coordinate in release order. -/
abbrev Graph := Fin 512 → Expr

/-- Inputs to the signed integer calculation. -/
abbrev Signed := Fin 512 → Int

/-- The signed values of canonical coefficients. -/
def signed (a : Poly) : Signed := fun i => (a i).val

/-- Pair two integer input channels. -/
def combine (x y : Signed) : Signed := fun i => x i + (radix : Int) * y i

/-- Exact signed evaluation, before any final shift. -/
def Expr.eval : Expr → Signed → Int
  | .input i, x => x i
  | .scale k u, x => (k : Int) * u.eval x
  | .plus u v, x => u.eval x + v.eval x
  | .minus u v, x => u.eval x - v.eval x

/-- The corresponding arithmetic in the Cairo field. -/
def Expr.evalF : Expr → (Fin 512 → Felt) → Felt
  | .input i, x => x i
  | .scale k u, x => Felt.ofNat' k * u.evalF x
  | .plus u v, x => u.evalF x + v.evalF x
  | .minus u v, x => u.evalF x - v.evalF x

/-- An arbitrary common graph preserves the separation of two inputs,
including signed differences, prior to the final shift. -/
theorem Expr.linear (e : Expr) (x y : Signed) :
    e.eval (combine x y) = e.eval x + (radix : Int) * e.eval y := by
  induction e with
  | input i => rfl
  | scale k u ih =>
    simp only [eval, ih]
    rw [Int.mul_add, Int.mul_left_comm (k : Int) (radix : Int)]
  | plus u v hu hv =>
    simp only [eval, hu, hv]
    rw [Int.mul_add]
    omega
  | minus u v hu hv =>
    simp only [eval, hu, hv]
    rw [Int.mul_sub]
    omega

private theorem val_int (x : Int) :
    ((Felt.ofInt x).val : Int) = x % (PRIME : Int) := by
  rw [Felt.val_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by rw [PRIME_eq]; decide))]

private theorem embed_add (x y : Int) :
    Felt.ofInt (x + y) = Felt.ofInt x + Felt.ofInt y := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [val_int, Felt.val_add, Int.natCast_emod, Int.natCast_add, val_int, val_int, Int.add_emod]

private theorem embed_mul (x y : Int) :
    Felt.ofInt (x * y) = Felt.ofInt x * Felt.ofInt y := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [val_int, Felt.val_mul, Int.natCast_emod, Int.natCast_mul, val_int, val_int, Int.mul_emod]

private theorem sub_of_add (x y z : Felt) (h : x + y = z) : x = z - y := by
  have hy := y.isLt
  apply Fin.ext
  rw [← h, Felt.val_sub, Felt.val_add, Nat.add_mod_mod,
      show PRIME - y.val + (x.val + y.val) = x.val + PRIME by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private theorem embed_sub (x y : Int) :
    Felt.ofInt (x - y) = Felt.ofInt x - Felt.ofInt y := by
  apply sub_of_add
  rw [← embed_add, Int.sub_add_cancel]

/-- Intermediate field reductions commute with signed evaluation.
In particular intermediate subtractions need not be nonnegative. -/
theorem Expr.field_eq (e : Expr) (x : Signed) :
    e.evalF (fun i => Felt.ofInt (x i)) = Felt.ofInt (e.eval x) := by
  induction e with
  | input i => rfl
  | scale k u ih => rw [evalF, eval, ih, embed_mul, Felt.ofInt_natCast]
  | plus u v hu hv => rw [evalF, eval, hu, hv, embed_add]
  | minus u v hu hv => rw [evalF, eval, hu, hv, embed_sub]

/-- Single-channel field input. -/
def singleInput (a : Poly) : Fin 512 → Felt := fun i => Felt.ofNat' (a i).val

/-- The two bounded operands in the release pack operation. -/
def pairInput (a b : Poly) : Fin 512 → Felt :=
  fun i => singleInput a i + Felt.ofNat' radix * singleInput b i

/-- The canonical input pair is below Bound1 and is represented exactly. -/
theorem pairInput_val (a b : Poly) (i : Fin 512) :
    (pairInput a b i).val = (a i).val + radix * (b i).val ∧
    (a i).val + radix * (b i).val ≤ 130668428897640369969935849253798993211392 := by
  have bound : (a i).val + radix * (b i).val ≤ 130668428897640369969935849253798993211392 :=
    Nat.add_le_add (Nat.le_sub_one_of_lt (a i).isLt)
      (Nat.mul_le_mul_left radix (Nat.le_sub_one_of_lt (b i).isLt))
  refine ⟨?_, bound⟩
  unfold pairInput singleInput
  rw [Felt.val_add, Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat',
      ← Nat.mul_mod, ← Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound (by decide))]

/-- The shifted word just before the direct transform's u128 downcast. -/
def singleWord (e : Expr) (a : Poly) : Felt :=
  e.evalF (singleInput a) + Felt.ofNat' shift

/-- The full shifted packed field output, before the split into channels. -/
def pairWord (e : Expr) (a b : Poly) : Felt :=
  e.evalF (pairInput a b) + Felt.ofNat' packedShift

private theorem single_eq (e : Expr) (a : Poly) :
    singleWord e a = Felt.ofInt (e.eval (signed a) + (shift : Int)) := by
  have eq : singleInput a = fun i => Felt.ofInt (signed a i) := by
    funext i
    exact (Felt.ofInt_natCast _).symm
  rw [singleWord, eq, Expr.field_eq, embed_add, Felt.ofInt_natCast]

private theorem pair_eq (e : Expr) (a b : Poly) :
    pairWord e a b = Felt.ofInt (e.eval (combine (signed a) (signed b)) + (packedShift : Int)) := by
  have eq : pairInput a b = fun i => Felt.ofInt (combine (signed a) (signed b) i) := by
    funext i
    unfold pairInput singleInput combine signed
    rw [embed_add, embed_mul, Felt.ofInt_natCast, Felt.ofInt_natCast, Felt.ofInt_natCast]
  rw [pairWord, eq, Expr.field_eq, embed_add, Felt.ofInt_natCast]

/-- The generated packed shift gives precisely the same linear combination
of the two shifted single-channel evaluations. This is a field identity
without any interval assumption. -/
theorem pairWord_linear (e : Expr) (a b : Poly) :
    pairWord e a b = singleWord e a + Felt.ofNat' radix * singleWord e b := by
  have shifted : (packedShift : Int) = (shift : Int) + (radix : Int) * shift := by decide
  have eq : e.eval (combine (signed a) (signed b)) + (packedShift : Int) =
      (e.eval (signed a) + (shift : Int)) + (radix : Int) * (e.eval (signed b) + (shift : Int)) := by
    rw [Expr.linear, shifted, Int.mul_add]
    omega
  rw [pair_eq, eq, embed_add, embed_mul, Felt.ofInt_natCast, single_eq, single_eq]

/-! ## Reconstruct channel agreement from the implementation boundaries -/

/-- Equalities to check for a common graph extracted from the two
implementations. These refer to the full shifted words, before the
packed div_rem, and contain no assertion about either split channel. -/
structure Equations (t : Transform) (g : Graph) : Prop where
  /-- The single-channel path reduces the checked u128 modulo q. -/
  direct : ∀ a i, (t.forward a i).val = (singleWord (g i) a).val % q
  /-- The packed path returns the bounded result of the field calculation. -/
  paired : ∀ a b i, Felt.ofNat' (t.pair a b i).val = pairWord (g i) a b

/-- The direct transform's conversion to u128 cannot fail. -/
def Fits (g : Graph) : Prop := ∀ a i, (singleWord (g i) a).val < 2 ^ 128

/-- Remaining transform obligations, independent of either packing scheme. -/
structure InverseLaws (t : Transform) : Prop where
  /-- Invert after a forward transform. -/
  inverse_forward : ∀ a, t.inverse (t.forward a) = a
  /-- Forward transform after inversion. -/
  forward_inverse : ∀ a, t.forward (t.inverse a) = a
  /-- The raw-product inverse agrees with canonical input reduction. -/
  inverse_raw : ∀ p, t.inverseRaw p = t.inverse (residues p)

/-- A 128-bit plus a 123-bit-shifted 128-bit value fits under the
specific Cairo prime, even before the tighter no-carry bound. -/
theorem pairWord_val {e : Expr} {a b : Poly}
    (ha : (singleWord e a).val < 2 ^ 128) (hb : (singleWord e b).val < 2 ^ 128) :
    (pairWord e a b).val = (singleWord e a).val + radix * (singleWord e b).val := by
  have bound := Nat.add_le_add (Nat.le_sub_one_of_lt ha)
    (Nat.mul_le_mul_left radix (Nat.le_sub_one_of_lt hb))
  have small : (singleWord e a).val + radix * (singleWord e b).val < PRIME :=
    Nat.lt_of_le_of_lt bound (by decide)
  rw [pairWord_linear, Felt.val_add, Felt.val_mul, Felt.val_ofNat',
      Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt small]

/-- The full natural-number equality follows from the checked field
equations. Carries between the channels are not yet ruled out. -/
theorem packed_value {t : Transform} {g : Graph} (code : Equations t g) (fit : Fits g)
    (a b : Poly) (i : Fin 512) :
    (t.pair a b i).val = (singleWord (g i) a).val + radix * (singleWord (g i) b).val := by
  have eq := congrArg Fin.val (code.paired a b i)
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (packed_layout (t.pair a b i)).1,
      pairWord_val (fit a i) (fit b i)] at eq
  exact eq

/-- Use the same input in both channels. The bounded output then
bounds each single-channel value by cancellation of 1 + radix.
This derives the no-carry condition without assuming it. -/
theorem channel_bound {t : Transform} {g : Graph} (code : Equations t g) (fit : Fits g)
    (a : Poly) (i : Fin 512) :
    (singleWord (g i) a).val ≤ channelMax := by
  have h : (t.pair a a i).val ≤ packedMax := Nat.le_of_lt_succ (t.pair a a i).isLt
  have factor (x : Nat) : x + radix * x = (1 + radix) * x := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [packed_value code fit, factor, constants.2.2.2] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

private theorem splitPair {base x y : Nat} (h : x < base) :
    (x + base * y) % base = x ∧ (x + base * y) / base = y := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le x) h
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt h, Nat.zero_add]

/-- The div_rem by 2^123 recovers both shifted outputs *exactly*,
before reduction modulo the Falcon coefficient modulus. -/
theorem limb_values {t : Transform} {g : Graph} (code : Equations t g) (fit : Fits g)
    (a b : Poly) (i : Fin 512) :
    low (t.pair a b i) = (singleWord (g i) a).val ∧
    high (t.pair a b i) = (singleWord (g i) b).val := by
  unfold low high
  rw [packed_value code fit]
  exact splitPair (Nat.lt_of_le_of_lt (channel_bound code fit a i) constants.2.2.1)

/-- The two channel laws in Falcon.lean are consequences of the graph
equations, the conversion bound, and the bounded output type. -/
theorem laws {t : Transform} {g : Graph} (code : Equations t g) (fit : Fits g)
    (inv : InverseLaws t) : Laws t where
  inverse_forward := inv.inverse_forward
  forward_inverse := inv.forward_inverse
  inverse_raw := inv.inverse_raw
  first := by
    intro a b i
    rw [(limb_values code fit a b i).1, code.direct]
  second := by
    intro a b i
    rw [(limb_values code fit a b i).2, code.direct]

/-! ## Checking the release intervals instead of assuming conversion success -/

/-- Inclusive bounds propagated through the same three operations as the
generator. The endpoints reverse on the right of a subtraction. -/
def Expr.interval : Expr → Int × Int
  | .input _ => (0, 12288)
  | .scale k u => ((k : Int) * u.interval.1, (k : Int) * u.interval.2)
  | .plus u v => (u.interval.1 + v.interval.1, u.interval.2 + v.interval.2)
  | .minus u v => (u.interval.1 - v.interval.2, u.interval.2 - v.interval.1)

/-- Every signed evaluation on canonical coefficients lies in the
computed interval, including all negative intermediate values. -/
theorem Expr.interval_sound (e : Expr) (a : Poly) :
    e.interval.1 ≤ e.eval (signed a) ∧ e.eval (signed a) ≤ e.interval.2 := by
  induction e with
  | input i =>
    have h : (a i).val < 12289 := (a i).isLt
    change (0 : Int) ≤ ((a i).val : Int) ∧ ((a i).val : Int) ≤ 12288
    omega
  | scale k u ih =>
    exact ⟨Int.mul_le_mul_of_nonneg_left ih.1 (Int.natCast_nonneg k),
           Int.mul_le_mul_of_nonneg_left ih.2 (Int.natCast_nonneg k)⟩
  | plus u v hu hv => exact ⟨Int.add_le_add hu.1 hv.1, Int.add_le_add hu.2 hv.2⟩
  | minus u v hu hv => exact ⟨Int.sub_le_sub hu.1 hv.2, Int.sub_le_sub hu.2 hv.1⟩

/-- Check both endpoints after adding the fixed release shift. -/
def Expr.check (e : Expr) : Bool :=
  decide (0 ≤ e.interval.1 + (shift : Int) ∧
    e.interval.2 + (shift : Int) ≤ (channelMax : Int))

/-- All 512 output intervals, independently of the proposed signature. -/
def checkGraph (g : Graph) : Bool := (List.finRange 512).all (fun i => (g i).check)

/-- The shifted output fits without reducing it modulo the Cairo prime. -/
theorem Expr.check_sound {e : Expr} (ok : e.check = true) (a : Poly) :
    (singleWord e a).val = (e.eval (signed a) + (shift : Int)).toNat ∧
    (singleWord e a).val ≤ channelMax := by
  unfold check at ok
  obtain ⟨lo, hi⟩ := of_decide_eq_true ok
  obtain ⟨lower, upper⟩ := e.interval_sound a
  have pos : 0 ≤ e.eval (signed a) + (shift : Int) := by omega
  have maxWord : e.eval (signed a) + (shift : Int) ≤ (channelMax : Int) := by omega
  have lt : e.eval (signed a) + (shift : Int) < (PRIME : Int) :=
    Int.lt_of_le_of_lt maxWord (by decide)
  rw [single_eq, Felt.val_ofInt_of_nonneg pos lt]
  exact ⟨rfl, by omega⟩

/-- Successful interval checks imply the generated u128 downcasts are safe. -/
theorem fits_of_check {g : Graph} (ok : checkGraph g = true) : Fits g := by
  intro a i
  have h : (g i).check = true := List.all_eq_true.mp ok i (List.mem_finRange i)
  exact Nat.lt_of_le_of_lt (Expr.check_sound h a).2 (by decide)

/-- The same checks also establish the declared bound of the full paired
word. This does not use the existence of an output in the Packed type. -/
theorem packed_bound_of_check {g : Graph} (ok : checkGraph g = true)
    (a b : Poly) (i : Fin 512) : (pairWord (g i) a b).val ≤ packedMax := by
  have h : (g i).check = true := List.all_eq_true.mp ok i (List.mem_finRange i)
  have fit := fits_of_check ok
  rw [pairWord_val (fit a i) (fit b i)]
  exact Nat.le_trans (Nat.add_le_add (Expr.check_sound h a).2
    (Nat.mul_le_mul_left radix (Expr.check_sound h b).2)) (by decide)

/-- Arithmetic model of a checked shared graph with the two inverse
interfaces supplied independently. -/
def fromGraph (g : Graph) (ok : checkGraph g = true) (inv : Poly → Poly)
    (raw : RawProducts → Poly) : Transform where
  forward a i := reduce (singleWord (g i) a).val
  inverse := inv
  inverseRaw := raw
  pair a b i := ⟨(pairWord (g i) a b).val, Nat.lt_succ_of_le (packed_bound_of_check ok a b i)⟩

/-- In the graph model, both raw field equations hold by construction.
Connecting other implementations to it is a separate code obligation. -/
theorem fromGraph_equations (g : Graph) (ok : checkGraph g = true) (inv : Poly → Poly)
    (raw : RawProducts → Poly) : Equations (fromGraph g ok inv raw) g where
  direct := by intros; rfl
  paired := by
    intro a b i
    apply Fin.ext
    change (Felt.ofNat' (pairWord (g i) a b).val).val = _
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (pairWord (g i) a b).isLt]

/-! ## Shared 29-felt public-key and signature-polynomial codec

The coefficient packing here uses 128-bit halves. This is distinct from
the 123-bit spacing of the internal forward-transform channels.
-/

/-- Split point of a public polynomial slot. -/
def halfBase : Nat := 2 ^ 128

/-- Read a slot. Canonicality checks require exactly 29 slots and all
indices used by the decoder are proved to be in range below. -/
def slot (words : List Felt) (i : Nat) : Nat := (words[i]?.getD 0).val

/-- First u128 half, containing the earlier coefficients. -/
def lower (words : List Felt) (i : Nat) : Nat := slot words i % halfBase

/-- Second u128 half. -/
def upper (words : List Felt) (i : Nat) : Nat := slot words i / halfBase

/-- Canonicality tests performed before extracting base-q digits.
The last slot uses eight coefficients and no high half. -/
def Canonical (words : List Felt) : Prop :=
  words.length = 29 ∧
  (∀ i : Fin 28, lower words i.val < q ^ 9 ∧ upper words i.val < q ^ 9) ∧
  lower words 28 < q ^ 8 ∧ upper words 28 = 0

/-- The predicate is decidable using just the supplied words. -/
instance decidableCanonical (words : List Felt) : Decidable (Canonical words) := by
  unfold Canonical
  infer_instance

/-- Extract a base-q digit by the successive divisions in packing.cairo.
The argument order is digit index, then half-word. -/
def digit : Nat → Nat → Coeff
  | 0, x => reduce x
  | j+1, x => digit j (x / q)

/-- At the last position the remaining quotient itself is a coefficient.
The decoder can append it without one more div_rem. -/
theorem final_digit (j x : Nat) (h : x < q ^ (j+1)) :
    (digit j x).val = x / q ^ j := by
  induction j generalizing x with
  | zero =>
    have lt : x < q := h
    change x % q = x / q ^ 0
    rw [Nat.mod_eq_of_lt lt, Nat.pow_zero, Nat.div_one]
  | succ j ih =>
    have next : x / q < q ^ (j+1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < q)).mpr
      rw [← Nat.pow_succ]
      exact h
    rw [digit, ih _ next, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- A flat coefficient index corresponds to an existing slot. Only
digits 0 through 7 can be used in the final slot. -/
theorem coefficient_index (i : Fin 512) :
    i.val / 18 < 29 ∧ (i.val / 18 = 28 → i.val % 18 < 8) := by
  have h := i.isLt
  omega

/-- Coefficient order of the 28 full slots followed by the short slot. -/
def coefficient (words : List Felt) (i : Fin 512) : Coeff :=
  if i.val % 18 < 9 then digit (i.val % 18) (lower words (i.val / 18))
  else digit (i.val % 18 - 9) (upper words (i.val / 18))

/-- The common unpack_512_as, parameterized by the final conversion. -/
def unpackAs {α : Type} (convert : Coeff → α) (words : List Felt) :
    Option (Fin 512 → α) :=
  if Canonical words then some (fun i => convert (coefficient words i)) else none

/-- Bounded coefficients retained by the packed verifier. -/
def unpackHint (words : List Felt) : Option Poly := unpackAs id words

/-- Exact unsigned 16-bit widening used on the direct path. -/
def widen (v : Coeff) : Fin 65536 := ⟨v.val, Nat.lt_trans v.isLt (by decide)⟩

/-- Direct decoder with its u16 output viewed as canonical coefficients. -/
def unpackDirect (words : List Felt) : Option Poly :=
  (unpackAs widen words).map (fun raw i => reduce (raw i).val)

/-- Both conversions accept and reject precisely the same inputs, with
the same coefficient values. The final reduction on the widened view
is the identity because the digit was already in range. -/
theorem decoder_agreement : unpackHint = unpackDirect := by
  funext words
  by_cases h : Canonical words
  · unfold unpackHint unpackDirect unpackAs
    rw [ite_eq_left h, ite_eq_left h]
    change some (coefficient words) = some (fun i => reduce (coefficient words i).val)
    apply congrArg some
    funext i
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (coefficient words i).isLt).symm
  · unfold unpackHint unpackDirect unpackAs
    rw [ite_eq_right h, ite_eq_right h, Option.map_none]

/-- A malformed slot or a wrong length is rejected by both decoders. -/
theorem reject_noncanonical {words : List Felt} (bad : ¬Canonical words) :
    unpackHint words = none ∧ unpackDirect words = none := by
  rw [← decoder_agreement, unpackHint, unpackAs, ite_eq_right bad]
  exact ⟨rfl, rfl⟩

/-- Little-endian Horner packing of count digits beginning at start. -/
def packHalf (a : Poly) : Nat → Nat → Nat
  | 0, _ => 0
  | count+1, start => (a (index start)).val + q * packHalf a count (start+1)

/-- A full or partial half-word fits its exact base-q interval. -/
theorem packHalf_lt (a : Poly) (count start : Nat) : packHalf a count start < q ^ count := by
  induction count generalizing start with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have lo := (a (index start)).isLt
    have hi := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (ih (start+1)))
    rw [Nat.mul_succ] at hi
    rw [packHalf, Nat.pow_succ']
    omega

/-- Every digit of a packed half is the original coefficient. -/
theorem digit_packHalf (a : Poly) (count start j : Nat) (h : j < count) :
    digit j (packHalf a count start) = a (index (start+j)) := by
  induction count generalizing start j with
  | zero => omega
  | succ n ih =>
    have split := splitPair (y := packHalf a n (start+1)) (a (index start)).isLt
    cases j with
    | zero =>
      rw [packHalf, digit, Nat.add_zero]
      apply Fin.ext
      exact split.1
    | succ j =>
      rw [packHalf, digit, split.2, ih (start+1) j (Nat.lt_of_succ_lt_succ h)]
      rw [show start + 1 + j = start + j.succ by omega]

/-- Conversely there is only one canonical half-word for its digits. -/
theorem packHalf_digits (a : Poly) (count start x : Nat) (hx : x < q ^ count)
    (digits : ∀ j, j < count → a (index (start+j)) = digit j x) :
    packHalf a count start = x := by
  induction count generalizing start x with
  | zero =>
    rw [Nat.pow_zero] at hx
    rw [packHalf]
    omega
  | succ n ih =>
    have next : x / q < q ^ n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < q)).mpr
      rw [← Nat.pow_succ]
      exact hx
    have tail (j : Nat) (hj : j < n) : a (index (start+1+j)) = digit j (x / q) := by
      rw [show start+1+j = start + j.succ by omega]
      exact digits j.succ (Nat.succ_lt_succ hj)
    have head := digits 0 (Nat.zero_lt_succ n)
    rw [Nat.add_zero, digit] at head
    rw [packHalf, head, ih (start+1) (x / q) next tail]
    exact Nat.mod_add_div _ _

/-- Both halves of a full slot fit u128 and their concatenation fits
a single canonical Cairo field element. -/
theorem full_slot_bound {x y : Nat} (hx : x < q ^ 9) (hy : y < q ^ 9) :
    x < halfBase ∧ y < halfBase ∧ x + halfBase * y < PRIME := by
  have bound := Nat.add_le_add (Nat.le_sub_one_of_lt hx)
    (Nat.mul_le_mul_left halfBase (Nat.le_sub_one_of_lt hy))
  exact ⟨Nat.lt_trans hx (by decide), Nat.lt_trans hy (by decide),
    Nat.lt_of_le_of_lt bound (by decide)⟩

/-- Full slots contain 18 coefficients. The last begins at 28*18 = 504. -/
def encodeSlot (a : Poly) (i : Nat) : Felt :=
  if i < 28 then
    Felt.ofNat' (packHalf a 9 (18*i) + halfBase * packHalf a 9 (18*i+9))
  else
    Felt.ofNat' (packHalf a 8 504)

/-- The public encoding of a canonical polynomial. -/
def encode (a : Poly) : List Felt := (List.range 29).map (encodeSlot a)

/-- Exactly 29 field elements are emitted. -/
theorem encode_length (a : Poly) : (encode a).length = 29 := by
  rw [encode, List.length_map, List.length_range]

private theorem encodedSlot (a : Poly) (i : Nat) (h : i < 29) :
    slot (encode a) i = (encodeSlot a i).val := by
  unfold slot encode
  rw [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]

/-- The canonical field representation preserves both full halves. -/
theorem full_halves (a : Poly) {i : Nat} (hi : i < 28) :
    lower (encode a) i = packHalf a 9 (18*i) ∧
    upper (encode a) i = packHalf a 9 (18*i+9) := by
  have bound := full_slot_bound (packHalf_lt a 9 (18*i)) (packHalf_lt a 9 (18*i+9))
  unfold lower upper
  rw [encodedSlot a i (by omega), encodeSlot, ite_eq_left hi, Felt.val_ofNat',
      Nat.mod_eq_of_lt bound.2.2]
  exact splitPair bound.1

/-- The unused high half of the final slot is exactly zero. -/
theorem last_halves (a : Poly) :
    lower (encode a) 28 = packHalf a 8 504 ∧ upper (encode a) 28 = 0 := by
  have small : packHalf a 8 504 < halfBase := Nat.lt_trans (packHalf_lt _ _ _) (by decide)
  have lt : packHalf a 8 504 < PRIME := Nat.lt_trans small (by decide)
  unfold lower upper
  rw [encodedSlot a 28 (by decide), encodeSlot, ite_eq_right (by decide : ¬28 < 28),
      Felt.val_ofNat', Nat.mod_eq_of_lt lt]
  exact ⟨Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small⟩

/-- No canonical polynomial is excluded by the decoder's range guards. -/
theorem encode_canonical (a : Poly) : Canonical (encode a) := by
  refine ⟨encode_length a, ?_, ?_, (last_halves a).2⟩
  · intro i
    rw [(full_halves a i.isLt).1, (full_halves a i.isLt).2]
    exact ⟨packHalf_lt _ _ _, packHalf_lt _ _ _⟩
  · rw [(last_halves a).1]
    exact packHalf_lt _ _ _

/-- Each of the 512 encoded positions decodes to its original value,
including the low/high and full/final slot boundaries. -/
theorem coefficient_encode (a : Poly) (i : Fin 512) :
    coefficient (encode a) i = a i := by
  have rem : i.val % 18 < 18 := Nat.mod_lt _ (by decide)
  have decomp := Nat.mod_add_div i.val 18
  have valid := coefficient_index i
  have position (n : Nat) (eq : n = i.val) : index n = i := by
    apply Fin.ext
    rw [eq]
    exact Nat.mod_eq_of_lt i.isLt
  unfold coefficient
  by_cases full : i.val / 18 < 28
  · obtain ⟨lo, hi⟩ := full_halves a full
    rw [lo, hi]
    by_cases early : i.val % 18 < 9
    · rw [ite_eq_left early, digit_packHalf a 9 _ _ early, position _ (by omega)]
    · have late : i.val % 18 - 9 < 9 := by omega
      rw [ite_eq_right early, digit_packHalf a 9 _ _ late, position _ (by omega)]
  · have last : i.val / 18 = 28 := by omega
    have short := valid.2 last
    rw [ite_eq_left (show i.val % 18 < 9 by omega), last, (last_halves a).1,
        digit_packHalf a 8 504 _ short, position _ (by omega)]

/-- Every coefficient vector has a 29-felt encoding accepted by the
bounded verifier, and hence by the direct decoder as well. -/
theorem unpack_encode (a : Poly) : unpackHint (encode a) = some a := by
  unfold unpackHint unpackAs
  rw [ite_eq_left (encode_canonical a)]
  apply congrArg some
  funext i
  exact coefficient_encode a i

private theorem read_lower (words : List Felt) (i j : Nat) (hj : j < 9)
    (inside : 18*i+j < 512) :
    coefficient words (index (18*i+j)) = digit j (lower words i) := by
  have pos : (index (18*i+j)).val = 18*i+j := Nat.mod_eq_of_lt inside
  have div : (18*i+j) / 18 = i := by omega
  have rem : (18*i+j) % 18 = j := by omega
  rw [coefficient, pos, div, rem, ite_eq_left hj]

private theorem read_upper (words : List Felt) (i j : Nat) (hj : j < 9)
    (inside : 18*i+9+j < 512) :
    coefficient words (index (18*i+9+j)) = digit j (upper words i) := by
  have pos : (index (18*i+9+j)).val = 18*i+9+j := Nat.mod_eq_of_lt inside
  have div : (18*i+9+j) / 18 = i := by omega
  have rem : (18*i+9+j) % 18 = 9+j := by omega
  rw [coefficient, pos, div, rem, ite_eq_right (show ¬9+j < 9 by omega), show 9+j-9 = j by omega]

private theorem reencoded_halves {words : List Felt} (ok : Canonical words)
    (i : Nat) (hi : i < 29) :
    lower (encode (coefficient words)) i = lower words i ∧
    upper (encode (coefficient words)) i = upper words i := by
  by_cases full : i < 28
  · have bounds := ok.2.1 ⟨i, full⟩
    obtain ⟨lo, up⟩ := full_halves (coefficient words) full
    rw [lo, up]
    constructor
    · apply packHalf_digits _ _ _ _ bounds.1
      intro j hj
      exact read_lower words i j hj (by omega)
    · apply packHalf_digits _ _ _ _ bounds.2
      intro j hj
      exact read_upper words i j hj (by omega)
  · have last : i = 28 := by omega
    subst i
    obtain ⟨lo, up⟩ := last_halves (coefficient words)
    rw [lo, up, ok.2.2.2]
    refine ⟨packHalf_digits _ _ _ _ ok.2.2.1 ?_, rfl⟩
    intro j hj
    exact read_lower words 28 j (by omega) (by omega)

private theorem slot_value (words : List Felt) (i : Nat) (h : i < words.length) :
    slot words i = (words[i]'h).val := by
  rw [slot, List.getElem?_eq_getElem h, Option.getD_some]

/-- Re-encoding a canonical 29-word input recovers the entire list.
This excludes alternate encodings with hidden high bits or tail digits. -/
theorem encode_coefficient {words : List Felt} (ok : Canonical words) :
    encode (coefficient words) = words := by
  apply List.ext_getElem ((encode_length _).trans ok.1.symm)
  intro i h₁ h₂
  apply Fin.ext
  rw [← slot_value _ _ h₁, ← slot_value _ _ h₂]
  have hi : i < 29 := Nat.lt_of_lt_of_eq h₂ ok.1
  have combineSlot (ws : List Felt) : lower ws i + halfBase * upper ws i = slot ws i :=
    Nat.mod_add_div _ _
  obtain ⟨lo, up⟩ := reencoded_halves ok i hi
  rw [← combineSlot (encode (coefficient words)), lo, up, combineSlot]

/-- The decoder accepts precisely the unique canonical encoding of a
given polynomial. There is no surjectivity or uniqueness hypothesis. -/
theorem unpack_iff (words : List Felt) (a : Poly) :
    unpackHint words = some a ↔ words = encode a := by
  constructor
  · intro h
    by_cases ok : Canonical words
    · unfold unpackHint unpackAs at h
      rw [ite_eq_left ok] at h
      have eq : coefficient words = a := Option.some.inj h
      rw [← eq, encode_coefficient ok]
    · rw [(reject_noncanonical ok).1] at h
      contradiction
  · rintro rfl
    exact unpack_encode a

/-! ## Public SHAKE verifier specialization -/

/-- Common SHAKE hash-to-point function, including failure. -/
abbrev Challenge := Felt → Felt → Felt → Option Message

/-- Instantiate both public decoders with the shared slot layout. -/
def codec (challenge : Challenge) : Codec :=
  ⟨unpackDirect, unpackHint, challenge⟩

/-- Acceptance of the 60-felt signature is equivalent to direct
acceptance with the exact canonical 29-felt product suffix. The two
channel equalities and equality of the public decoders are derived. -/
theorem release_iff {t : Transform} {g : Graph} (code : Equations t g)
    (fit : Fits g) (inv : InverseLaws t) (challenge : Challenge) (hash : Felt)
    (key sig : List Felt) :
    PublicHinted t (codec challenge) hash key sig ↔
      sig.length = 60 ∧ ∃ d,
        decode (codec challenge) unpackDirect hash key (sig.take 31) = some d ∧
        sig.drop 31 = encode (product t d.s d.key) ∧
        Direct t d.s d.key d.msg := by
  have same : (codec challenge).unpackHint = (codec challenge).unpackDirect := decoder_agreement
  rw [public_iff (laws code fit inv) same]
  simp only [codec, unpack_iff]

/-- An accepted direct body has an acceptable public extension, and
every accepted extension projects to an accepted direct body. -/
theorem release_exists_hint {t : Transform} {g : Graph} (code : Equations t g)
    (fit : Fits g) (inv : InverseLaws t) (challenge : Challenge) (hash : Felt)
    (key body : List Felt) (len : body.length = 31) :
    (∃ suffix, List.length suffix = 29 ∧
      PublicHinted t (codec challenge) hash key (body ++ suffix)) ↔
      PublicDirect t (codec challenge) hash key body := by
  have enc : ∀ p, ∃ words, List.length words = 29 ∧ unpackHint words = some p :=
    fun a => ⟨encode a, encode_length a, unpack_encode a⟩
  have same : (codec challenge).unpackHint = (codec challenge).unpackDirect := decoder_agreement
  refine public_exists_hint (laws code fit inv) same ?_ hash key body len
  simp only [codec]
  exact enc

/-- For a fixed body there is at most one accepted public extension.
No additional condition is needed on the hash challenge. -/
theorem release_unique_hint {t : Transform} {g : Graph} (code : Equations t g)
    (fit : Fits g) (inv : InverseLaws t) (challenge : Challenge) (hash : Felt)
    (key body left right : List Felt) (len : body.length = 31)
    (hl : PublicHinted t (codec challenge) hash key (body ++ left))
    (hr : PublicHinted t (codec challenge) hash key (body ++ right)) :
    left = right := by
  rw [release_iff code fit inv, List.take_left' len, List.drop_left' len] at hl hr
  obtain ⟨_, a, decoded, lhs, _⟩ := hl
  obtain ⟨_, b, other, rhs, _⟩ := hr
  rw [decoded] at other
  have same := Option.some.inj other
  subst b
  exact lhs.trans rhs.symm

/-- Specialization to a checked graph model. The only remaining
transform hypotheses are the inverse laws. Application to deployed
code still requires a correspondence proof for the extracted graph,
the codec implementation, and the hash-to-point interface. -/
theorem graph_public_iff (g : Graph) (ok : checkGraph g = true)
    (inverse : Poly → Poly) (raw : RawProducts → Poly)
    (inv : InverseLaws (fromGraph g ok inverse raw)) (challenge : Challenge)
    (hash : Felt) (key sig : List Felt) :
    let t := fromGraph g ok inverse raw
    PublicHinted t (codec challenge) hash key sig ↔
      sig.length = 60 ∧ ∃ d,
        decode (codec challenge) unpackDirect hash key (sig.take 31) = some d ∧
        sig.drop 31 = encode (product t d.s d.key) ∧
        Direct t d.s d.key d.msg :=
  release_iff (fromGraph_equations g ok inverse raw) (fits_of_check ok) inv challenge hash key sig

end HairyCairoSpec.Verify.Falcon.Packing
