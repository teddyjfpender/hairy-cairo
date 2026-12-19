import HairyCairoSpec.Felt
import HairyCairoSpec.Math.Unsigned
import HairyCairoSpec.Source.Contract

/-! # An open, unmetered Cairo source family

The consumer fixes an exact file and operand width. The observed ABI
includes the advance of the range-check pointer from 128 to 129.
-/

namespace HairyCairoSpec.Source.Addition

open HairyCairoSpec.Math.Unsigned

/-- The whole admitted source text, including the final newline. -/
def text (bits : Nat) : ByteArray :=
  ("use core::num::traits::OverflowingAdd;\n" ++
    s!"fn main(x: u{bits}, y: u{bits}) -> (u{bits}, bool) \{ x.overflowing_add(y) }\n").toUTF8

/-- Every ordered pair of unsigned operands. -/
abbrev Input (bits : Nat) := Fin (2 ^ bits) × Fin (2 ^ bits)

/-- Observable pointer and tuple. -/
def encode (r : Result) : List (List Felt) :=
  [[129], [Felt.ofNat' r.value, if r.overflow then 1 else 0]]

/-- The allowed answer must reconstruct the ordinary sum. The executable
interpretation computes the remainder and tests the overflow threshold. -/
def model (bits : Nat) : Semantics ByteArray (Input bits) (List (List Felt)) where
  admissible bytes := bits ∈ [8,16,32,64,128] ∧ bytes = text bits
  possible _ i o := ∃ r, Sum (2 ^ bits) i.1.val i.2.val r ∧ o = encode r
  honest _ i o := o = some (encode (unsignedAdd bits i.1.val i.2.val))
  honest_possible := by
    intro _ i _ h
    exact ⟨_, add_spec i.1.isLt i.2.isLt, Option.some.inj h⟩

theorem possible_iff {bits : Nat} {bytes : ByteArray} {i : Input bits} {o : List (List Felt)} :
    (model bits).possible bytes i o ↔ o = encode (unsignedAdd bits i.1.val i.2.val) := by
  have law := add_spec i.1.isLt i.2.isLt
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact congrArg encode (hr.unique law)
  · exact fun h => ⟨_, law, h⟩

theorem defined {bits : Nat} {bytes : ByteArray} (h : (model bits).admissible bytes) :
    Defined (model bits) bytes :=
  ⟨⟨(0,0)⟩, h, fun _ => ⟨_, rfl⟩, fun _ => nofun⟩

end HairyCairoSpec.Source.Addition
