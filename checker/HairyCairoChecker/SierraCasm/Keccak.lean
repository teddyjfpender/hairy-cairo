/-! # Starknet Keccak for nominal Sierra type identifiers

Sierra derives each `UserType` identifier from its debug name: the low 250
bits of Keccak-256 of the UTF-8 name, as eight little-endian 32-bit limbs.
The contract reader uses the same calculation for selectors and keys.
Its reduction must work in both the native and VM Lean kernels.
-/

namespace HairyCairoChecker.Keccak

-- Theta computes column parities. Rho and Pi place each rotated word
-- at (y, (2*x + 3*y) % 5). Chi works along each row. Iota changes l00.
private def roundConstants : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private def mask := 2^64 - 1
private def rol (v n : Nat) : Nat := ((v <<< n) &&& mask) ||| (v >>> (64 - n))

-- lXY denotes lane x + 5*y. Fixed fields avoid building a chain of partial
-- Array updates in the kernel. All lanes start at 64 bits. Rotation masks
-- its left shift and the remaining operations preserve the width.
private structure Lanes where
  l00 : Nat
  l10 : Nat
  l20 : Nat
  l30 : Nat
  l40 : Nat
  l01 : Nat
  l11 : Nat
  l21 : Nat
  l31 : Nat
  l41 : Nat
  l02 : Nat
  l12 : Nat
  l22 : Nat
  l32 : Nat
  l42 : Nat
  l03 : Nat
  l13 : Nat
  l23 : Nat
  l33 : Nat
  l43 : Nat
  l04 : Nat
  l14 : Nat
  l24 : Nat
  l34 : Nat
  l44 : Nat

-- Theta computes column parities. Rho and Pi place each rotated word
-- at (y, (2*x + 3*y) % 5). Chi works along each row. Iota changes l00.
private def round (a : Lanes) (rc : Nat) : Lanes :=
  let c0 := a.l00 ^^^ a.l01 ^^^ a.l02 ^^^ a.l03 ^^^ a.l04
  let c1 := a.l10 ^^^ a.l11 ^^^ a.l12 ^^^ a.l13 ^^^ a.l14
  let c2 := a.l20 ^^^ a.l21 ^^^ a.l22 ^^^ a.l23 ^^^ a.l24
  let c3 := a.l30 ^^^ a.l31 ^^^ a.l32 ^^^ a.l33 ^^^ a.l34
  let c4 := a.l40 ^^^ a.l41 ^^^ a.l42 ^^^ a.l43 ^^^ a.l44
  let d0 := c4 ^^^ rol c1 1
  let d1 := c0 ^^^ rol c2 1
  let d2 := c1 ^^^ rol c3 1
  let d3 := c2 ^^^ rol c4 1
  let d4 := c3 ^^^ rol c0 1
  let b00 := rol (a.l00 ^^^ d0) 0
  let b02 := rol (a.l10 ^^^ d1) 1
  let b04 := rol (a.l20 ^^^ d2) 62
  let b01 := rol (a.l30 ^^^ d3) 28
  let b03 := rol (a.l40 ^^^ d4) 27
  let b13 := rol (a.l01 ^^^ d0) 36
  let b10 := rol (a.l11 ^^^ d1) 44
  let b12 := rol (a.l21 ^^^ d2) 6
  let b14 := rol (a.l31 ^^^ d3) 55
  let b11 := rol (a.l41 ^^^ d4) 20
  let b21 := rol (a.l02 ^^^ d0) 3
  let b23 := rol (a.l12 ^^^ d1) 10
  let b20 := rol (a.l22 ^^^ d2) 43
  let b22 := rol (a.l32 ^^^ d3) 25
  let b24 := rol (a.l42 ^^^ d4) 39
  let b34 := rol (a.l03 ^^^ d0) 41
  let b31 := rol (a.l13 ^^^ d1) 45
  let b33 := rol (a.l23 ^^^ d2) 15
  let b30 := rol (a.l33 ^^^ d3) 21
  let b32 := rol (a.l43 ^^^ d4) 8
  let b42 := rol (a.l04 ^^^ d0) 18
  let b44 := rol (a.l14 ^^^ d1) 2
  let b41 := rol (a.l24 ^^^ d2) 61
  let b43 := rol (a.l34 ^^^ d3) 56
  let b40 := rol (a.l44 ^^^ d4) 14
  ⟨b00 ^^^ ((mask ^^^ b10) &&& b20) ^^^ rc,
   b10 ^^^ ((mask ^^^ b20) &&& b30),
   b20 ^^^ ((mask ^^^ b30) &&& b40),
   b30 ^^^ ((mask ^^^ b40) &&& b00),
   b40 ^^^ ((mask ^^^ b00) &&& b10),
   b01 ^^^ ((mask ^^^ b11) &&& b21),
   b11 ^^^ ((mask ^^^ b21) &&& b31),
   b21 ^^^ ((mask ^^^ b31) &&& b41),
   b31 ^^^ ((mask ^^^ b41) &&& b01),
   b41 ^^^ ((mask ^^^ b01) &&& b11),
   b02 ^^^ ((mask ^^^ b12) &&& b22),
   b12 ^^^ ((mask ^^^ b22) &&& b32),
   b22 ^^^ ((mask ^^^ b32) &&& b42),
   b32 ^^^ ((mask ^^^ b42) &&& b02),
   b42 ^^^ ((mask ^^^ b02) &&& b12),
   b03 ^^^ ((mask ^^^ b13) &&& b23),
   b13 ^^^ ((mask ^^^ b23) &&& b33),
   b23 ^^^ ((mask ^^^ b33) &&& b43),
   b33 ^^^ ((mask ^^^ b43) &&& b03),
   b43 ^^^ ((mask ^^^ b03) &&& b13),
   b04 ^^^ ((mask ^^^ b14) &&& b24),
   b14 ^^^ ((mask ^^^ b24) &&& b34),
   b24 ^^^ ((mask ^^^ b34) &&& b44),
   b34 ^^^ ((mask ^^^ b44) &&& b04),
   b44 ^^^ ((mask ^^^ b04) &&& b14)⟩

private def fromWords (w : Nat → Nat) : Lanes :=
  ⟨w 0, w 1, w 2, w 3, w 4,
   w 5, w 6, w 7, w 8, w 9,
   w 10, w 11, w 12, w 13, w 14,
   w 15, w 16, w 17, w 18, w 19,
   w 20, w 21, w 22, w 23, w 24⟩

/-- Keccak-f[1600] on a 25-lane array. -/
def permute (start : Array UInt64) : Array UInt64 :=
  let a := roundConstants.foldl round (fromWords fun i => (start.getD i 0).toNat)
  #[a.l00, a.l10, a.l20, a.l30, a.l40,
   a.l01, a.l11, a.l21, a.l31, a.l41,
   a.l02, a.l12, a.l22, a.l32, a.l42,
   a.l03, a.l13, a.l23, a.l33, a.l43,
   a.l04, a.l14, a.l24, a.l34, a.l44].map UInt64.ofNat

private def rate := 136

-- Append 0x01, zero fill, then set bit 7 on the last byte. With 135
-- bytes in the final block both markers belong to the same byte.
private def byte (input : ByteArray) (last i : Nat) : Nat :=
  if i < input.size then (input.data.getD i 0).toNat
  else (if i == input.size then 1 else 0) + (if i == last then 128 else 0)

private def word (input : ByteArray) (last offset : Nat) : Nat :=
  (List.range 8).foldr (fun j acc => (acc <<< 8) ||| byte input last (offset+j)) 0

private def absorb (a : Lanes) (w : Nat → Nat) : Lanes :=
  ⟨a.l00 ^^^ w 0, a.l10 ^^^ w 1, a.l20 ^^^ w 2, a.l30 ^^^ w 3,
   a.l40 ^^^ w 4, a.l01 ^^^ w 5, a.l11 ^^^ w 6, a.l21 ^^^ w 7,
   a.l31 ^^^ w 8, a.l41 ^^^ w 9, a.l02 ^^^ w 10, a.l12 ^^^ w 11,
   a.l22 ^^^ w 12, a.l32 ^^^ w 13, a.l42 ^^^ w 14, a.l03 ^^^ w 15,
   a.l13 ^^^ w 16, a.l23, a.l33, a.l43,
   a.l04, a.l14, a.l24, a.l34,
   a.l44⟩

private def reverseBytes (x : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => (acc <<< 8) ||| ((x >>> (8*i)) &&& 255)) 0

/-- Keccak-256 with the original 0x01 padding, as a big-endian number. -/
def keccak256 (input : ByteArray) : Nat :=
  let blocks := input.size / rate + 1
  let last := blocks * rate - 1
  let a := (List.range blocks).foldl (fun state block =>
    let start := absorb state (fun i => word input last (block * rate + 8*i))
    roundConstants.foldl round start) (fromWords fun _ => 0)
  (reverseBytes a.l00 <<< 192) ||| (reverseBytes a.l10 <<< 128) |||
    (reverseBytes a.l20 <<< 64) ||| reverseBytes a.l30

/-- Starknet Keccak: the low 250 bits of Keccak-256. -/
def starknet (name : String) : Nat :=
  keccak256 name.toUTF8 % 2 ^ 250

/-- The eight little-endian limbs of a Sierra `UserType` identifier. -/
def limbs (v : Nat) : List Nat :=
  (List.range 8).map fun i => v / 2 ^ (32 * i) % 2 ^ 32

/-- The identifier Sierra derives from a debug name. -/
def userId (name : String) : List Nat := limbs (starknet name)

end HairyCairoChecker.Keccak
