import HairyCairoSpec.Contract.ByteMetadata

/-!
# Calldata bounds for the metadata constructor

The public input cap of the replay alone is sufficient to discharge both
storage length checks. This file concerns the reference model.
-/

namespace HairyCairoSpec.Contract.Metadata

open HairyCairoSpec.Calls
open HairyCairoSpec.Calls.Behaviour (panic)

/-- Exactly two count words, two pending pairs and four scalar cells
in addition to the full words of the two fields. -/
theorem encoded_length (p : Args) :
    p.encode.length = p.name.full.length + p.symbol.full.length + 10 := by
  simp [Args.encode, Bytes.Words.encode]
  omega

/-- A sufficiently small span cannot contain a canonical array too large for
Cairo's storage length. The inequality uses the ten fixed cells of the ABI
and the thirty-byte limit on each pending word. -/
theorem lengths_fit {input : List Felt} {p : Args} (ok : parse input = .accepted p)
    (cap : 31 * (input.length - 10) + 30 < 2 ^ 32) :
    p.name.size < 2 ^ 32 ∧ p.symbol.size < 2 ^ 32 := by
  obtain ⟨valid, rfl⟩ := parse_sound ok
  rw [encoded_length] at cap
  have x := valid.1.2.2.1
  have y := valid.2.1.2.2.1
  unfold Bytes.Words.size
  omega

/-- The partial constructor model is total on all calldata at the replay
limit, whether the calldata parses or produces an ABI panic. -/
theorem constructor_at_cap (f : Layout) (input : List Felt) (len : input.length ≤ 65536) :
    constructor f input = some (match parse input with
      | .accepted p => initialise f p
      | .rejected why => panic why) := by
  unfold constructor
  cases parsed : parse input with
  | accepted p => simp only [ite_eq_left (lengths_fit parsed (by omega))]
  | rejected _ => rfl

end HairyCairoSpec.Contract.Metadata
