import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Byte reversal on a u128

A stage swaps adjacent blocks of 8, 16, 32 or 64 bits. The mathematical
specification is the destination of each bit. Upstream leaves the result
of each stage shifted. Its next mask has the same shift. A final field
multiplication removes the accumulated shift.

The only external premise is the Bitwise AIR relation on four records
at the actual consecutive pointers. We derive the complete permutation
from the AND lanes of those records.
-/

namespace HairyCairoSpec.Sierra.Reverse

/-- Low blocks before introducing the cumulative shift. -/
def m8 : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff
/-- Low halfwords. -/
def m16 : Nat := 0x0000ffff0000ffff0000ffff0000ffff
/-- Low words. -/
def m32 : Nat := 0x00000000ffffffff00000000ffffffff
/-- Low double word. -/
def m64 : Nat := 0x0000000000000000ffffffffffffffff

/-- The mask picks the low half of each pair of adjacent blocks. -/
structure Mask (n m : Nat) : Prop where
  /-- Together the two halves fill the word. -/
  full : m ||| (m <<< n) = 2 ^ 128 - 1
  /-- No bit belongs to both halves. -/
  separate : m &&& (m <<< n) = 0

theorem mask8 : Mask 8 m8 := ⟨by decide, by decide⟩
theorem mask16 : Mask 16 m16 := ⟨by decide, by decide⟩
theorem mask32 : Mask 32 m32 := ⟨by decide, by decide⟩
theorem mask64 : Mask 64 m64 := ⟨by decide, by decide⟩

/-- The conventional fixed-width swap, before any accumulated shifts. -/
def swap (n m x : Nat) : Nat :=
  ((x >>> n) &&& m) ||| ((x &&& m) <<< n)

/-- Unshifted natural-number algorithm. -/
def rev (x : Nat) : Nat := swap 64 m64 (swap 32 m32 (swap 16 m16 (swap 8 m8 x)))

/-- Count the shared bits twice. -/
theorem bit_sum (a b : Nat) : (a ||| b) + (a &&& b) = a + b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain rfl | pos := Nat.eq_zero_or_pos b
    · simp
    have h := ih pos (a := a / 2)
    have orBits := Nat.mod_add_div (a ||| b) 2
    have andBits := Nat.mod_add_div (a &&& b) 2
    rw [Nat.or_mod_two, Nat.or_div_two] at orBits
    rw [Nat.and_div_two,
      show (a &&& b) % 2 = (a % 2 &&& b % 2) from Nat.and_mod_two_pow (n := 1)] at andBits
    obtain ha | ha := Nat.mod_two_eq_zero_or_one a <;>
      obtain hb | hb := Nat.mod_two_eq_zero_or_one b <;>
      rw [ha, hb] at orBits andBits <;>
      simp only [Nat.zero_or, Nat.or_zero, Nat.zero_and, Nat.and_zero, Nat.or_self, Nat.and_self] at orBits andBits <;>
      omega

theorem disjoint_sum {x y : Nat} (h : x &&& y = 0) : x ||| y = x + y := by
  simpa [h] using bit_sum x y

theorem high_bits (n m x : Nat) : ((x >>> n) &&& m) <<< n = x &&& (m <<< n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : n ≤ i
  · simp [h, Nat.add_sub_of_le h]
  · simp [h]

variable {n m x : Nat}

theorem Mask.clear (mask : Mask n m) (x y : Nat) :
    (x &&& m) &&& (y &&& (m <<< n)) = 0 := by
  rw [Nat.and_assoc, Nat.and_comm y, ← Nat.and_assoc m, mask.separate]
  simp

theorem Mask.split (mask : Mask n m) (bound : x < 2 ^ 128) :
    x = (x &&& m) + ((x >>> n) &&& m) * 2 ^ n := by
  rw [← Nat.shiftLeft_eq, high_bits, ← disjoint_sum (mask.clear _ _),
    ← Nat.and_or_distrib_left, mask.full, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]

theorem Mask.swapped (mask : Mask n m) (x : Nat) :
    swap n m x = ((x >>> n) &&& m) + (x &&& m) * 2 ^ n := by
  unfold swap
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_and_distrib, disjoint_sum (mask.clear _ _)]

theorem Mask.bound (mask : Mask n m) (x : Nat) : swap n m x < 2 ^ 128 := by
  rw [mask.swapped]
  have sum := disjoint_sum mask.separate
  rw [mask.full, Nat.shiftLeft_eq] at sum
  have le := Nat.add_le_add (Nat.and_le_right (n := x >>> n) (m := m))
    (Nat.mul_le_mul_right (2 ^ n) (Nat.and_le_right (n := x) (m := m)))
  omega

/-- Index in the previous word from which this bit came. -/
def origin (n m i : Nat) : Nat := if m.testBit i then n + i else i - n

theorem Mask.bit (mask : Mask n m) (x : Nat) {i : Nat} (hi : i < 128) :
    (swap n m x).testBit i = x.testBit (origin n m i) := by
  have cover := congrArg (fun a : Nat => a.testBit i) mask.full
  have disjoint := congrArg (fun a : Nat => a.testBit i) mask.separate
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_and, Nat.zero_testBit, hi, decide_true] at cover disjoint
  simp only [swap, origin, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  cases b : m.testBit i <;> simp [b] at cover disjoint ⊢
  · simp [cover.1, cover.2]
  · by_cases ge : i ≥ n
    · simp [ge] at disjoint
      simp [disjoint]
    · simp [ge]

/-- Evaluate only the 128 source indices. Each index proof is independent
of the data word. Building the entire arithmetic module, including the
closed proof of these 128 index calculations by decide, took 0.39 s. -/
theorem index_table : ∀ i : Fin 128,
    let a := origin 64 m64 i.val
    let b := origin 32 m32 a
    let c := origin 16 m16 b
    a < 128 ∧ b < 128 ∧ c < 128 ∧ origin 8 m8 c = (15 - i.val / 8) * 8 + i.val % 8 := by
  decide

/-- Byte j is moved to byte 15 - j, retaining its internal bit order. -/
theorem bit (x i : Nat) (h : i < 128) :
    (rev x).testBit i = x.testBit ((15 - i / 8) * 8 + i % 8) := by
  obtain ⟨ha, hb, hc, index⟩ := index_table ⟨i, h⟩
  unfold rev
  rw [mask64.bit _ h, mask32.bit _ ha, mask16.bit _ hb, mask8.bit _ hc, index]

theorem bounded (x : Nat) : rev x < 2 ^ 128 := mask64.bound _

/-- The multiplication by 2^(2*n) - 1 moves low blocks left while
removing them from their old positions. -/
theorem Mask.scale (mask : Mask n m) (h : x < 2 ^ 128) (b : Nat) :
    x * 2 ^ b + (x &&& m) * 2 ^ b * (2 ^ (n+n) - 1) = swap n m x * 2 ^ (b+n) := by
  let lo := x &&& m
  let hi := (x >>> n) &&& m
  have split : x = lo + hi * 2 ^ n := mask.split h
  have moved : x + lo * (2 ^ (n+n) - 1) = swap n m x * 2 ^ n := by
    calc
      _ = lo + hi * 2 ^ n + lo * (2 ^ (n+n) - 1) := congrArg (· + lo * (2 ^ (n+n) - 1)) split
      _ = hi * 2 ^ n + lo * (1 + (2 ^ (n+n) - 1)) := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
      _ = (hi + lo * 2 ^ n) * 2 ^ n := by
        rw [Nat.add_comm 1, Nat.sub_add_cancel (Nat.two_pow_pos _),
          Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
      _ = _ := by rw [mask.swapped]
  have both := congrArg (· * 2 ^ b) moved
  rw [Nat.add_mul] at both
  rw [Nat.pow_add 2 b n]
  calc
    _ = x * 2 ^ b + lo * (2 ^ (n+n) - 1) * 2 ^ b := by unfold lo; ac_rfl
    _ = _ := by rw [both]; ac_rfl

/-- Intermediate values are below 2^248. -/
theorem scale_bound {b : Nat} (h : x < 2 ^ 128) (small : b ≤ 120) :
    x * 2 ^ b < PRIME := by
  have le : x * 2 ^ b ≤ 2 ^ 128 * 2 ^ 120 :=
    Nat.mul_le_mul (Nat.le_of_lt h) (Nat.pow_le_pow_right (by decide) small)
  exact Nat.lt_of_le_of_lt le (by decide)

theorem Mask.small (mask : Mask n m) : m < 2 ^ 128 := by
  have sum := disjoint_sum mask.separate
  rw [mask.full] at sum
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (by rw [← sum]; decide)

theorem cast_add (x y : Nat) :
    Felt.ofNat' x + Felt.ofNat' y = Felt.ofNat' (x + y) := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]

theorem cast_mul (x y : Nat) :
    Felt.ofNat' x * Felt.ofNat' y = Felt.ofNat' (x * y) := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.mul_mod]

/-- Offset for the AND input, aligned with the current word. -/
def immediate (m b : Nat) : Felt := Felt.ofNat' (m <<< b)

/-- One round with the actual AND lane of the Bitwise record. -/
def round (H : Heap) (p x y : Felt) (n m b : Nat) : Prop :=
  ∃ a xor or : Felt, Builtin.bitwise.Record H p [x, immediate m b] [a,xor,or] ∧
    y = x + a * Felt.ofNat' (2 ^ (n+n) - 1)

theorem Mask.round_result {b : Nat} {H : Heap} {p y : Felt}
    (mask : Mask n m) (h : x < 2 ^ 128) (small : b ≤ 120)
    (contract : Builtin.bitwise.Contract H p bitwiseOutputs)
    (r : round H p (Felt.ofNat' (x * 2 ^ b)) y n m b) :
    y = Felt.ofNat' (swap n m x * 2 ^ (b+n)) := by
  obtain ⟨a, _, _, record, rfl⟩ := r
  have lanes := contract _ _ record
  simp only [bitwiseOutputs, List.cons.injEq, and_true] at lanes
  rw [lanes.1, immediate, Nat.shiftLeft_eq, Felt.val_ofNat', Felt.val_ofNat',
    Nat.mod_eq_of_lt (scale_bound h small), Nat.mod_eq_of_lt (scale_bound mask.small small),
    ← Nat.shiftLeft_eq x, ← Nat.shiftLeft_eq m, ← Nat.shiftLeft_and_distrib,
    Nat.shiftLeft_eq x, Nat.shiftLeft_eq (x &&& m), cast_mul, cast_add, mask.scale h]

/-- The last multiplication removes exactly the 120 accumulated shifts. -/
def inverse : Int := -0x800000000000011000000000000000000

theorem unshift (x : Nat) :
    Felt.ofNat' (x * 2 ^ 120) * Felt.ofInt inverse = Felt.ofNat' x := by
  have inv : (2 ^ 120 * (Felt.ofInt inverse).val) % PRIME = 1 := by decide
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_mul_mod, Nat.mul_assoc,
    ← Nat.mul_mod_mod, inv, Nat.mul_one]

end HairyCairoSpec.Sierra.Reverse

namespace HairyCairoSpec.Sierra

open Reverse

/-- Four consecutive Bitwise AIR records are used at the supplied pointer. -/
def ByteReverseContract (H : Heap) (p : Felt) : Prop :=
  ∀ i : Nat, i < 4 → Builtin.bitwise.Contract H (p + Felt.ofNat' (5*i)) bitwiseOutputs

/-- The observable record-level behavior. The intermediate words retain
their shifts until the final deferred multiplication. -/
def byteReverse : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ p x : Felt, vs = [[p],[x]] ∧ x.val < 2 ^ 128
    rel := fun b vs ws => b = 0 ∧ ∃ p x y z w u : Felt, vs = [[p],[x]] ∧
      ws = [[p + Felt.ofNat' 20], [u * Felt.ofInt inverse]] ∧
      round H (p + Felt.ofNat' 0) x y 8 m8 0 ∧
      round H (p + Felt.ofNat' 5) y z 16 m16 8 ∧
      round H (p + Felt.ofNat' 10) z w 32 m32 24 ∧
      round H (p + Felt.ofNat' 15) w u 64 m64 56 }

/-- Under the explicit AIR contract, every bit has precisely its
byte-reversed position, and no additional bits can be set. -/
theorem byteReverse_result {H : Heap} {p x : Felt} {b : Nat} {ws : List Value}
    (h : x.val < 2 ^ 128) (contract : ByteReverseContract H p)
    (r : (byteReverse H).rel b [[p],[x]] ws) :
    b = 0 ∧ ∃ v : Felt, ws = [[p + Felt.ofNat' 20],[v]] ∧ v.val < 2 ^ 128 ∧
      ∀ i, i < 128 → v.val.testBit i = x.val.testBit ((15 - i / 8) * 8 + i % 8) := by
  obtain ⟨rfl, _, _, y, z, w, u, eq, rfl, r₀, r₁, r₂, r₃⟩ := r
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have cast : Felt.ofNat' (x.val * 2 ^ 0) = x := by
    apply Fin.ext
    simp [Felt.val_ofNat', Nat.mod_eq_of_lt x.isLt]
  rw [← cast] at r₀
  have yv := mask8.round_result (b := 0) h (by decide) (contract 0 (by decide)) r₀
  rw [yv] at r₁
  have zv := mask16.round_result (b := 8) (mask8.bound _) (by decide) (contract 1 (by decide)) r₁
  rw [zv] at r₂
  have wv := mask32.round_result (b := 24) (mask16.bound _) (by decide) (contract 2 (by decide)) r₂
  rw [wv] at r₃
  have uv := mask64.round_result (b := 56) (mask32.bound _) (by decide) (contract 3 (by decide)) r₃
  rw [uv, unshift]
  refine ⟨rfl, Felt.ofNat' (rev x.val), rfl, ?_⟩
  have lt : rev x.val < PRIME := Nat.lt_trans (bounded _) (by decide)
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt lt]
  exact ⟨bounded _, bit _⟩

end HairyCairoSpec.Sierra
