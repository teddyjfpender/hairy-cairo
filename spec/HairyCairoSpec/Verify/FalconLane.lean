import HairyCairoSpec.Felt

/-! # Two-lane arithmetic of the public Falcon-512 SHAKE verifier

Correctness lemmas for the released OpenZeppelin Cairo 4.0.1 helpers
in hashing/shake256.cairo and hashing/hash_to_point.cairo. The public
sponge state packs two 64-bit lanes into each u128. Its byte order is
little-endian, whereas the verifier consumes big-endian 16-bit words.

These are implementation identities. Neither Keccak security nor the
complete permutation schedule is a premise or conclusion.
-/

namespace HairyCairoSpec.Verify.Falcon.Lane

/-- The spacing of the packed lanes. -/
def base : Nat := 2 ^ 64

/-- Little-endian representation of two 64-bit lanes. -/
def pack (lo hi : Nat) : Nat := lo + hi * base

/-- Field calculation performed by pack_lanes. -/
def feltPair (lo hi : Nat) : Felt :=
  Felt.ofNat' lo + Felt.ofNat' hi * Felt.ofNat' base

private theorem embed_add (a b : Nat) :
    Felt.ofNat' a + Felt.ofNat' b = Felt.ofNat' (a + b) := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]

private theorem embed_mul (a b : Nat) :
    Felt.ofNat' a * Felt.ofNat' b = Felt.ofNat' (a * b) := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.mul_mod]

/-- A pair fits u128 and the field calculation is its exact value. -/
theorem pack_lanes {lo hi : Nat} (hlo : lo < base) (hhi : hi < base) :
    (feltPair lo hi).val = pack lo hi ∧ pack lo hi < 2^128 := by
  have small : pack lo hi < 2^128 := by
    unfold pack base at *
    omega
  refine ⟨?_, small⟩
  rw [feltPair, embed_mul, embed_add, Felt.val_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))

/-- split_lanes returns low/high. The internal split_pair returns high/low. -/
theorem split_lanes {lo : Nat} (hlo : lo < base) (hi : Nat) :
    pack lo hi % base = lo ∧ pack lo hi / base = hi := by
  unfold pack
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_right _ _
    (by decide : 0 < base), Nat.div_eq_of_lt hlo, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- duplicate_lane multiplies once to fill both positions. -/
theorem duplicate_lane (a : Nat) :
    a * 0x10000000000000001 = pack a a := by
  unfold pack base
  omega

/-- Decompose a word at a power of two under a bitwise operation that
maps two zero bits to zero. -/
private theorem split_bits (f : Bool → Bool → Bool) (ff : f false false = false)
    (n x y : Nat) :
    Nat.bitwise f x y =
      Nat.bitwise f (x % 2^n) (y % 2^n) + 2^n * Nat.bitwise f (x / 2^n) (y / 2^n) := by
  simpa only [Nat.bitwise_mod_two_pow ff, Nat.bitwise_div_two_pow ff] using
    (Nat.mod_add_div (Nat.bitwise f x y) (2^n)).symm

/-! ## Reading big-endian 16-bit words from little-endian pairs -/

/-- One byte of the public SHAKE stream. -/
abbrev Byte := Fin 256

/-- One 16-bit candidate before rejection sampling. -/
abbrev Word := Fin 65536

/-- Decode bytes as a little-endian lane or lane pair. -/
def le : List Byte → Nat
  | [] => 0
  | b :: bs => b.val + 256 * le bs

/-- Concatenating the byte strings places the second after the first. -/
theorem le_append (xs ys : List Byte) :
    le (xs ++ ys) = le xs + 256 ^ xs.length * le ys := by
  induction xs with
  | nil => simp [le]
  | cons b xs ih =>
    simp only [List.cons_append, List.length_cons, le, ih, Nat.pow_succ',
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- A string of n bytes takes at most 8n bits. -/
theorem le_lt (xs : List Byte) : le xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have h := b.isLt
    rw [le, List.length_cons, Nat.pow_succ']
    omega

/-- Big-endian interpretation of the next two stream bytes. -/
def word (a b : Byte) : Word :=
  ⟨a.val * 256 + b.val, by have ha := a.isLt; have hb := b.isLt; omega⟩

/-- Candidate words in increasing stream position. A trailing single
byte is unused. All production inputs here have even length. -/
def bigWords : List Byte → List Word
  | [] => []
  | [_] => []
  | a :: b :: bs => word a b :: bigWords bs

/-- Concatenation at a word boundary preserves the candidate sequence. -/
theorem bigWords_append {xs ys : List Byte} (even : xs.length % 2 = 0) :
    bigWords (xs ++ ys) = bigWords xs ++ bigWords ys := by
  match xs with
  | [] => rfl
  | [_] => simp at even
  | a :: b :: bs =>
    simp only [List.length_cons] at even
    have tail := bigWords_append (xs := bs) (ys := ys) (by omega)
    simp only [List.cons_append, bigWords, tail]

/-- Two bytes per complete candidate. -/
theorem bigWords_length (xs : List Byte) : (bigWords xs).length = xs.length / 2 := by
  match xs with
  | [] => rfl
  | [_] => simp [bigWords]
  | a :: b :: bs =>
    rw [bigWords, List.length_cons, bigWords_length bs, List.length_cons, List.length_cons]
    omega

/-- Quotient chain used by words8 and its four-word prefix words4. -/
def words : Nat → Nat → List Word
  | 0, _ => []
  | n+1, w => ⟨w % 65536, Nat.mod_lt _ (by decide)⟩ :: words n (w/65536)

/-- Assemble the desired words, low word first. -/
def assemble : List Word → Nat
  | [] => 0
  | w :: ws => w.val + 65536 * assemble ws

private theorem assemble_lt (xs : List Word) : assemble xs < 65536 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := x.isLt
    rw [assemble, List.length_cons, Nat.pow_succ']
    omega

private theorem read_assemble (xs : List Word) (n : Nat) (enough : n ≤ xs.length) :
    words n (assemble xs) = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at enough
    | cons x xs =>
      simp only [List.length_cons] at enough
      have tail := ih xs (by omega)
      have hi : assemble (x :: xs) / 65536 = assemble xs := by
        rw [assemble, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt x.isLt,
          Nat.zero_add]
      rw [words, List.take_succ_cons, hi, tail]
      apply congrArg (fun a => a :: xs.take n)
      apply Fin.ext
      change assemble (x :: xs) % 65536 = x.val
      rw [assemble, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

/-- Mask for the low byte of each of n successive 16-bit chunks. -/
def evenMask : Nat → Nat
  | 0 => 0
  | n+1 => 255 + 65536 * evenMask n

private theorem mask_step (a b : Byte) (bs : List Byte) (n : Nat) :
    (le (a :: b :: bs) &&& evenMask (n+1)) = a.val + 65536 * (le bs &&& evenMask n) := by
  have ha := a.isLt
  have hb := b.isLt
  have lo : le (a :: b :: bs) % 2^16 = a.val + 256 * b.val := by
    rw [le, le]
    omega
  have hi : le (a :: b :: bs) / 2^16 = le bs := by
    rw [le, le]
    omega
  have ml : evenMask (n+1) % 2^16 = 255 := by rw [evenMask]; omega
  have mh : evenMask (n+1) / 2^16 = evenMask n := by rw [evenMask]; omega
  have mask : (a.val + 256 * b.val) &&& 255 = a.val := by
    rw [show 255 = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have parts := split_bits (fun x y => x && y) rfl 16 (le (a :: b :: bs)) (evenMask (n+1))
  rw [lo, hi, ml, mh] at parts
  exact parts.trans (congrArg (fun x => x + 65536 * (le bs &&& evenMask n)) mask)

/-- Multiplying the masked bytes by 65535 and adding the original word
gives exactly 256 times the desired result. No carry remains unaccounted for. -/
theorem swap_numerator (n : Nat) (xs : List Byte) (len : xs.length = 2*n) :
    le xs + (le xs &&& evenMask n) * 65535 = 256 * assemble (bigWords xs) := by
  induction n generalizing xs with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero len
    subst xs
    rfl
  | succ n ih =>
    match xs with
    | [] => simp at len
    | [_] => simp only [List.length_cons, List.length_nil] at len; omega
    | a :: b :: bs =>
      simp only [List.length_cons] at len
      have tail := ih bs (by omega)
      rw [mask_step, le, le, bigWords, assemble]
      change a.val + 256 * (b.val + 256 * le bs) +
        (a.val + 65536 * (le bs &&& evenMask n)) * 65535 =
        256 * (a.val * 256 + b.val + 65536 * assemble (bigWords bs))
      omega

/-- The exact release multiplier for alignment in the Cairo field. -/
def inv256 : Nat :=
  0x7f8000000000010ef0000000000000000000000000000000000000000000001

/-- Field arithmetic and bitwise mask of hash_to_point.swap_words. -/
def swapWords (w : Nat) : Nat :=
  ((Felt.ofNat' w + Felt.ofNat' (w &&& 0xff00ff00ff00ff00ff00ff00ff00ff) *
    Felt.ofNat' 65535) * Felt.ofNat' inv256).val

/-- The actual mask selects all eight low bytes. The inverse multiplier
cancels the scale in the field, and the downcast to u128 always fits. -/
theorem swap_words {xs : List Byte} (len : xs.length = 16) :
    swapWords (le xs) = assemble (bigWords xs) ∧ swapWords (le xs) < 2^128 := by
  have bound := assemble_lt (bigWords xs)
  rw [bigWords_length, len] at bound
  have small : assemble (bigWords xs) < 2^128 := bound
  have safe : assemble (bigWords xs) < PRIME := Nat.lt_trans small (by decide)
  have h : swapWords (le xs) = assemble (bigWords xs) := by
    rw [swapWords, embed_mul, embed_add, embed_mul, Felt.val_ofNat',
        show 0xff00ff00ff00ff00ff00ff00ff00ff = evenMask 8 by decide,
        swap_numerator 8 xs len, Nat.mul_comm 256, Nat.mul_assoc,
        ← Nat.mul_mod_mod, show 256 * inv256 % PRIME = 1 by decide,
        Nat.mul_one, Nat.mod_eq_of_lt safe]
  exact ⟨h, h.symm ▸ small⟩

/-- All eight candidates for a full packed pair. -/
theorem words8 {xs : List Byte} (h : xs.length = 16) :
    words 8 (swapWords (le xs)) = bigWords xs := by
  have len : (bigWords xs).length = 8 := by rw [bigWords_length, h]
  rw [(swap_words h).1, read_assemble _ _ (Nat.le_of_eq len.symm), List.take_of_length_le
    (Nat.le_of_eq len)]

/-- Only the low lane of the final column pair contributes to the rate. -/
theorem words4 {xs : List Byte} (h : xs.length = 16) :
    words 4 (swapWords (le xs)) = (bigWords xs).take 4 := by
  rw [(swap_words h).1, read_assemble]
  rw [bigWords_length, h]
  decide

/-! ## Scalar and two-lane rotations -/

/-- Ordinary left rotation on a single 64-bit word. -/
def rotate (x n : Nat) : Nat := ((BitVec.ofNat 64 x).rotateLeft n).toNat

/-- Every rotated value is again a lane. -/
theorem rotate_lt (x n : Nat) : rotate x n < base :=
  ((BitVec.ofNat 64 x).rotateLeft n).isLt

/-- The arithmetic shared by the release's rot_generic and specialized
constant rotations. The top n bits are the quotient, the rest the remainder. -/
def splitRotate (x n : Nat) : Nat :=
  x % 2^(64-n) * 2^n + x / 2^(64-n)

/-- For every legal rotation distance, all inputs in the 64-bit range
produce exactly the standard bitvector rotation. -/
theorem split_rotate {x n : Nat} (hx : x < base) (hn : n < 64) :
    splitRotate x n = rotate x n := by
  have width : 2^n * 2^(64-n) = 2^64 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hn)]
  have top : x / 2^(64-n) < 2^n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), width]
    exact hx
  have shifted : (x * 2^n) % 2^64 = 2^n * (x % 2^(64-n)) := by
    rw [Nat.mul_comm x, ← width, Nat.mul_mod_mul_left]
  have valid : x < 2^64 := hx
  rw [rotate, BitVec.rotateLeft_def, Nat.mod_eq_of_lt hn, BitVec.toNat_or,
      BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt valid, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      shifted, ← Nat.two_pow_add_eq_or_of_lt top, splitRotate, Nat.mul_comm _ (2^n)]

/-- The actual divisors from rot_constants in the public implementation,
including both specialized and generic call sites. -/
def rotConstants : List (Nat × Nat) :=
  [(4, 0x1000000000000000), (13, 0x8000000000000), (19, 0x200000000000),
   (37, 0x8000000), (42, 0x400000), (54, 0x400), (60, 0x10),
   (18, 70368744177664), (56, 256), (61, 8), (6, 0x400000000000000),
   (8, 72057594037927936), (20, 17592186044416), (21, 8796093022208),
   (25, 549755813888), (28, 68719476736), (39, 33554432), (41, 8388608),
   (43, 2097152), (45, 524288), (62, 4), (11, 9007199254740992),
   (12, 4503599627370496), (17, 0x800000000000), (22, 4398046511104),
   (23, 2199023255552), (26, 274877906944), (30, 17179869184), (34, 1073741824),
   (35, 536870912), (38, 67108864), (40, 16777216), (47, 131072), (48, 65536),
   (59, 32), (16, 281474976710656), (53, 2048)]

/-- Every listed divisor is nonzero and gives the correct split. -/
theorem rot_constants {x n d : Nat} (hx : x < base) (entry : (n, d) ∈ rotConstants) :
    0 < d ∧ x % d * 2^n + x / d = rotate x n := by
  have ok : rotConstants.all (fun p => decide (p.1 < 64 ∧ p.2 = 2^(64-p.1))) = true :=
    by decide +kernel
  have checked : n < 64 ∧ d = 2^(64-n) := of_decide_eq_true (List.all_eq_true.mp ok _ entry)
  rw [checked.2]
  exact ⟨Nat.two_pow_pos _, split_rotate hx checked.1⟩

/-- Specialized one-bit rotation on a single lane. -/
def rotOne (x : Nat) : Nat :=
  if x < 2^63 then x + x else x + x - 0xffffffffffffffff

/-- Both top-bit branches give the usual 64-bit rotation by one. -/
theorem rot_one {x : Nat} (hx : x < base) : rotOne x = rotate x 1 := by
  rw [← split_rotate hx (by decide : 1 < 64)]
  unfold rotOne splitRotate
  unfold base at hx
  split <;> omega

/-- The four subtraction constants in rotl1_pair_ll, lh, hl and hh,
in low lane then high lane order. -/
def correction (a b : Nat) : Nat :=
  if a < 2^63 then
    if b < 2^63 then 0 else 0xffffffffffffffff0000000000000000
  else
    if b < 2^63 then 0xffffffffffffffff else 0xffffffffffffffffffffffffffffffff

/-- Avoid truncating the potentially negative intermediate in the hl
branch. This identity is over the naturals before performing subtraction. -/
theorem correction_eq {a b : Nat} (ha : a < base) (hb : b < base) :
    b * 0x20000000000000000 + a + a = correction a b + pack (rotate a 1) (rotate b 1) := by
  rw [← rot_one ha, ← rot_one hb]
  unfold pack correction rotOne
  unfold base at *
  by_cases xa : a < 2^63 <;> by_cases xb : b < 2^63 <;>
    simp only [xa, xb, ite_true, ite_false] <;> omega

private theorem move_sub (x y z : Felt) : x - z + y = x + y - z := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_sub, Felt.val_sub, Felt.val_add, Nat.mod_add_mod,
      Nat.add_mod_mod, Nat.add_assoc]

private theorem cancel (k p : Felt) : k + p - k = p := by
  have h := k.isLt
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_add, Nat.add_mod_mod, ← Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_of_lt h), Nat.add_mod_left, Nat.mod_eq_of_lt p.isLt]

/-- The bounded-int subtraction can produce a negative intermediate.
Model the release expression directly in the Cairo field. -/
def rotPair (a b : Nat) : Felt :=
  Felt.ofNat' b * Felt.ofNat' 0x20000000000000000 + Felt.ofNat' a -
    Felt.ofNat' (correction a b) + Felt.ofNat' a

/-- The packed rotation returns exactly two independent rotated lanes.
The final upcast fits even when an earlier field subtraction wrapped. -/
theorem rot_pair {a b : Nat} (ha : a < base) (hb : b < base) :
    (rotPair a b).val = pack (rotate a 1) (rotate b 1) ∧ (rotPair a b).val < 2^128 := by
  have bound := (pack_lanes (rotate_lt a 1) (rotate_lt b 1)).2
  have small : pack (rotate a 1) (rotate b 1) < PRIME := Nat.lt_trans bound (by decide)
  rw [rotPair, move_sub, embed_mul, embed_add, embed_add, correction_eq ha hb,
      ← embed_add, cancel, Felt.val_ofNat', Nat.mod_eq_of_lt small]
  exact ⟨rfl, bound⟩

/-- Split at bit 65 and fold the carry bit into bit 63 of the high lane. -/
def splitCarry (w : Nat) : Nat × Nat :=
  let q := w / 2^65
  let rem := w % 2^65
  if rem < base then (rem, q) else (rem - base, q + 2^63)

/-- The fused split leaves the low lane intact and rotates the high
lane right once. Used by split_pair_carry and rotl1_pair_split. -/
theorem split_pair_carry {a b : Nat} (ha : a < base) (hb : b < base) :
    splitCarry (pack a b) = (a, rotate b 63) := by
  rw [← split_rotate hb (by decide : 63 < 64)]
  unfold splitCarry pack splitRotate
  unfold base at *
  dsimp only
  split <;> apply Prod.ext <;> dsimp only <;> omega

/-! ## Bitwise operations and the packed chi selectors -/

/-- One bitvector lane. -/
abbrev W64 := BitVec 64

/-- Pack two 64-bit vectors in the same order as the numeric implementation. -/
def pair (a b : W64) : Nat := pack a.toNat b.toNat

/-- Ordinary quotient and remainder recover both lane values. -/
theorem unpair (a b : W64) :
    pair a b % base = a.toNat ∧ pair a b / base = b.toNat :=
  split_lanes a.isLt b.toNat

/-- The packed input to every bitwise operation is within the builtin width. -/
theorem pair_bound (a b : W64) : pair a b < 2^128 := (pack_lanes a.isLt b.isLt).2

private theorem pair_bits (f : Bool → Bool → Bool) (ff : f false false = false)
    (a b c d : W64) :
    Nat.bitwise f (pair a b) (pair c d) =
      pack (Nat.bitwise f a.toNat c.toNat) (Nat.bitwise f b.toNat d.toNat) := by
  have h := split_bits f ff 64 (pair a b) (pair c d)
  have ab := unpair a b
  have cd := unpair c d
  unfold base at ab cd
  rw [ab.1, ab.2, cd.1, cd.2] at h
  refine h.trans ?_
  unfold pack base
  rw [Nat.mul_comm (2^64)]

/-- Packed XOR is a pair of independent lane XORs. -/
theorem pair_xor (a b c d : W64) :
    pair a b ^^^ pair c d = pair (a ^^^ c) (b ^^^ d) :=
  pair_bits (fun x y => x != y) rfl a b c d

/-- Packed AND is a pair of independent lane ANDs. -/
theorem pair_and (a b c d : W64) :
    pair a b &&& pair c d = pair (a &&& c) (b &&& d) :=
  pair_bits (fun x y => x && y) rfl a b c d

/-- Packed OR is a pair of independent lane ORs. -/
theorem pair_or (a b c d : W64) :
    pair a b ||| pair c d = pair (a ||| c) (b ||| d) :=
  pair_bits (fun x y => x || y) rfl a b c d

/-- Arithmetic subtraction from the 128-bit mask complements both lanes. -/
theorem pair_not (a b : W64) :
    0xffffffffffffffffffffffffffffffff - pair a b = pair (~~~a) (~~~b) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [pair, pair, BitVec.toNat_not, BitVec.toNat_not]
  unfold pack base
  omega

/-- The natural rotation of the lane value is the bitvector rotation. -/
theorem rotate_val (a : W64) (n : Nat) : rotate a.toNat n = (a.rotateLeft n).toNat := by
  simp [rotate]

/-- The arithmetic rotation of two lanes recovers the vector pair directly. -/
theorem pair_rotation (a b : W64) :
    (rotPair a.toNat b.toNat).val = pair (a.rotateLeft 1) (b.rotateLeft 1) := by
  rw [(rot_pair a.isLt b.isLt).1, rotate_val, rotate_val, pair]

/-- After splitting at bit 65 the upper half has already turned by −1. -/
theorem pair_carry (a b : W64) :
    splitCarry (pair a b) = (a.toNat, (b.rotateLeft 63).toNat) := by
  rw [pair, split_pair_carry a.isLt b.isLt, rotate_val]

/-- The standard three-input chi expression for one lane. -/
def chi (a b c : W64) : W64 := a ^^^ (~~~b &&& c)

/-- The final-round chi expression over paired values. -/
def packedChi (a b c : Nat) : Nat :=
  a ^^^ ((0xffffffffffffffffffffffffffffffff - b) &&& c)

/-- The pairs in chi_final and chi_row4 return two standard chi results. -/
theorem pair_chi (a b c d e f : W64) :
    packedChi (pair a b) (pair c d) (pair e f) =
      pair (chi a c e) (chi b d f) := by
  rw [packedChi, pair_not, pair_and, pair_xor]
  rfl

/-- The AND form of chi with a pre-complemented middle input. -/
theorem chi_and (a b c : W64) :
    a ^^^ (b &&& c) = chi a (~~~b) c := by
  rw [chi, BitVec.not_not]

/-- The OR form of chi with first and last inputs complemented. -/
theorem chi_or (a b c : W64) :
    a ^^^ (b ||| c) = chi (~~~a) b (~~~c) := by
  rw [chi, ← BitVec.not_or, ← BitVec.not_xor_left, ← BitVec.not_xor_right, BitVec.not_not]

/-- Complementing the first input complements the chi result. -/
theorem chi_not (a b c : W64) : chi (~~~a) b c = ~~~(chi a b c) := by
  rw [chi, chi, BitVec.not_xor_left]

/-- Packed OR selection for the even positions in an intermediate row. -/
theorem pair_chi_or (a b c d e f : W64) :
    pair a b ^^^ (pair c d ||| pair e f) =
      pair (chi (~~~a) c (~~~e)) (chi (~~~b) d (~~~f)) := by
  rw [pair_or, pair_xor, chi_or, chi_or]

/-- Packed AND selection for the odd positions in an intermediate row. -/
theorem pair_chi_and (a b c d e f : W64) :
    pair a b ^^^ (pair c d &&& pair e f) =
      pair (chi a (~~~c) e) (chi b (~~~d) f) := by
  rw [pair_and, pair_xor, chi_and, chi_and]

/-- The alternate fifth-column selection in rows two and four, with
the last input explicitly complemented. -/
theorem pair_chi_column (a b c d e f : W64) :
    pair a b ^^^ (pair c d ||| (0xffffffffffffffffffffffffffffffff - pair e f)) =
      pair (chi (~~~a) c e) (chi (~~~b) d f) := by
  rw [pair_not, pair_chi_or, BitVec.not_not, BitVec.not_not]

/-- The folded parity of the column-4 pairs and the single last lane is
the ordinary five-lane column parity. -/
theorem parity_column (a b c d e : W64) :
    ((pair a b ^^^ pair c d) / base ^^^ (pair a b ^^^ pair c d) % base ^^^ e.toNat) =
      (a ^^^ b ^^^ c ^^^ d ^^^ e).toNat := by
  rw [pair_xor, (unpair _ _).1, (unpair _ _).2]
  simp only [BitVec.toNat_xor]
  ac_rfl

end HairyCairoSpec.Verify.Falcon.Lane
