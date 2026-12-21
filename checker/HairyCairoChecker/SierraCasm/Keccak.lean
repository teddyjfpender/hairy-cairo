/-! # Starknet Keccak for nominal Sierra type identifiers

Sierra derives each `UserType` identifier from its debug name: the low 250
bits of Keccak-256 of the UTF-8 name, as eight little-endian 32-bit limbs.
The checker uses this only to confirm that a declared name and identifier
agree. No semantic proof depends on it: the Sierra value relations never
inspect a nominal identifier.
-/

namespace HairyCairoChecker.Keccak

private def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

-- Rotation offsets indexed by lane x + 5y.
private def offsets : Array UInt64 := #[
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

private def rol (x n : UInt64) : UInt64 :=
  if n == 0 then x else (x <<< n) ||| (x >>> (64 - n))

private def lane (a : Array UInt64) (i : Nat) : UInt64 := a.getD i 0

/-- The Keccak-f[1600] permutation on 25 lanes, lane x + 5y at index x + 5y. -/
def permute (start : Array UInt64) : Array UInt64 := Id.run do
  let mut a := start
  for rc in roundConstants do
    let c := (List.range 5).toArray.map fun x =>
      lane a x ^^^ lane a (x+5) ^^^ lane a (x+10) ^^^ lane a (x+15) ^^^ lane a (x+20)
    let d := (List.range 5).toArray.map fun x => lane c ((x+4) % 5) ^^^ rol (lane c ((x+1) % 5)) 1
    a := (List.range 25).toArray.map fun i => lane a i ^^^ lane d (i % 5)
    let mut b : Array UInt64 := Array.replicate 25 0
    for x in [0:5] do
      for y in [0:5] do
        b := b.set! (y + 5 * ((2*x + 3*y) % 5)) (rol (lane a (x + 5*y)) (lane offsets (x + 5*y)))
    a := (List.range 25).toArray.map fun i =>
      let x := i % 5
      let y := i / 5
      lane b i ^^^ ((~~~ lane b ((x+1) % 5 + 5*y)) &&& lane b ((x+2) % 5 + 5*y))
    a := a.set! 0 (lane a 0 ^^^ rc)
  return a

private def word (bytes : Array UInt8) (k : Nat) : UInt64 :=
  (List.range 8).foldr (fun j acc => (acc <<< 8) ||| (bytes.getD (k+j) 0).toUInt64) 0

/-- Keccak-256 with the original 0x01 padding, as a big-endian number. -/
def keccak256 (input : ByteArray) : Nat := Id.run do
  let rate := 136
  let mut data := input.data.push 1
  while data.size % rate != 0 do
    data := data.push 0
  data := data.set! (data.size - 1) (data.getD (data.size - 1) 0 ||| 0x80)
  let mut a : Array UInt64 := Array.replicate 25 0
  for block in [0:data.size / rate] do
    for i in [0:rate / 8] do
      a := a.set! i (lane a i ^^^ word data (block * rate + 8 * i))
    a := permute a
  let bytes := (List.range 32).map fun k => ((lane a (k / 8)) >>> (8 * (k % 8)).toUInt64).toUInt8
  return bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Starknet Keccak: the low 250 bits of Keccak-256. -/
def starknet (name : String) : Nat :=
  keccak256 name.toUTF8 % 2 ^ 250

/-- The eight little-endian limbs of a Sierra `UserType` identifier. -/
def limbs (v : Nat) : List Nat :=
  (List.range 8).map fun i => v / 2 ^ (32 * i) % 2 ^ 32

/-- The identifier Sierra derives from a debug name. -/
def userId (name : String) : List Nat := limbs (starknet name)

end HairyCairoChecker.Keccak
