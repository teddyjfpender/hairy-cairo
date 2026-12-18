import HairyCairoSpec.Casm.Memory

/-! # BLAKE2s VM operation

One compression of sixteen little-endian words with a 32-bit byte
counter and an optional final-block mask. The state has eight words.
-/

namespace HairyCairoSpec.Casm.Blake

/-- A word wraps modulo 2^32. -/
abbrev Word := BitVec 32

/-- A chaining value. -/
abbrev State := Vector Word 8

/-- A message block, or the sixteen-word working vector. -/
abbrev Block := Vector Word 16

/-- Each permutation selects the message words in one round. -/
def permutations : List (Vector (Fin 16) 16) := [
  #v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  #v[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],
  #v[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],
  #v[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],
  #v[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13],
  #v[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
  #v[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11],
  #v[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],
  #v[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],
  #v[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]]

/-- One G function on a column or diagonal. -/
def mix (s : Block) (i j k l : Fin 16) (x y : Word) : Block :=
  let a := s.get i + s.get j + x
  let d := ((s.get l) ^^^ a).rotateRight 16
  let c := s.get k + d
  let b := ((s.get j) ^^^ c).rotateRight 12
  let a := a + b + y
  let d := (d ^^^ a).rotateRight 8
  let c := c + d
  let b := (b ^^^ c).rotateRight 7
  (((s.set i a).set j b).set k c).set l d

/-- Four columns followed by four diagonals. -/
def round (msg s : Block) (perm : Vector (Fin 16) 16) : Block :=
  let m := fun i => msg.get (perm.get i)
  let s := mix s 0 4 8 12 (m 0) (m 1)
  let s := mix s 1 5 9 13 (m 2) (m 3)
  let s := mix s 2 6 10 14 (m 4) (m 5)
  let s := mix s 3 7 11 15 (m 6) (m 7)
  let s := mix s 0 5 10 15 (m 8) (m 9)
  let s := mix s 1 6 11 12 (m 10) (m 11)
  let s := mix s 2 7 8 13 (m 12) (m 13)
  mix s 3 4 9 14 (m 14) (m 15)

/-- Ten rounds and feed-forward. The high counter and second mask are zero. -/
def compress (h : State) (msg : Block) (count : Word) (last : Bool) : State :=
  let f : Word := if last then 0xffffffff else 0
  let init : Block := #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f ^^^ count, 0x9b05688c, 0x1f83d9ab ^^^ f, 0x5be0cd19]
  let s := permutations.foldl (round msg) init
  Vector.ofFn fun i => h.get i ^^^ s[i.val] ^^^ s[8 + i.val]

/-- Every word must be a canonical u32 in the relocated memory. -/
def Words (mem : Memory) (p : Felt) {n : Nat} (ws : Vector Word n) : Prop :=
  ∀ i : Fin n, ∃ v, mem (p.val + i.val) = some v ∧ v.val = (ws.get i).toNat

/-- The three operands determine the contents of the output segment.
The pointer value itself is supplied by the allocation hint. -/
def Holds (mem : Memory) (last : Bool) (state message count output : Felt) : Prop :=
  ∃ (h : State) (m : Block) (t : Word), Words mem state h ∧ Words mem message m ∧
    count.val = t.toNat ∧ Words mem output (compress h m t last)

end HairyCairoSpec.Casm.Blake
