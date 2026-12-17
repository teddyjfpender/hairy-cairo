/-! # The Cairo field

`felt252` values are residues modulo the STARK prime `P = 2^251 + 17 * 2^192 + 1`.
-/

namespace HairyCairoSpec

/-- The STARK prime. -/
def PRIME : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

/-- The prime is nonzero, so `Fin PRIME` has `0`, `1` and reduction. -/
instance : NeZero PRIME := ⟨by decide⟩

/-- A field element. `Fin` gives modular `+`, `*` and `-` for free. -/
abbrev Felt := Fin PRIME

namespace Felt

/-- Embeds a natural number by reduction. -/
def ofNat' (n : Nat) : Felt := Fin.ofNat PRIME n

/-- Embeds an integer by reduction (negative values wrap). -/
def ofInt (i : Int) : Felt := Fin.ofNat PRIME (i % (PRIME : Int)).toNat

end Felt

end HairyCairoSpec
