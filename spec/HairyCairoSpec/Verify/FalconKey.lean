import HairyCairoSpec.Verify.FalconPairs

/-! # The two SHAKE accounts' public key guards

Both is_valid_public_key functions scan for a nonzero felt and then try
the corresponding full decoder. The check is used during initialization
and key replacement. It is separate from verify, which accepts any
canonically decoded key for purposes of the signature calculation.

The theorems below also characterize the conjunction of the registration
guard and signature verification. They make no assumption about when
state was initialized and do not model storage, caller authorization or
execution of the surrounding account.
-/

namespace HairyCairoSpec.Verify.Falcon.Key

open Packing

/-- The zero vector of 512 coefficients. -/
def zero : Poly := fun _ => reduce 0

/-- There is a nonzero coefficient in the decoded key. -/
def Nonzero (a : Poly) : Prop := ∃ i, (a i).val ≠ 0

/-- Membership in the set of canonical, nonzero key encodings. -/
def Allowed (words : List Felt) : Prop := ∃ a, words = encode a ∧ Nonzero a

private theorem zero_val (i : Fin 512) : (zero i).val = 0 := rfl

private theorem half_zero (n start : Nat) : packHalf zero n start = 0 := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [packHalf, zero_val, ih, Nat.mul_zero, Nat.add_zero]

/-- The zero polynomial has the all-zero public representation. -/
theorem encode_zero : encode zero = List.replicate 29 0 := by
  have slots : encodeSlot zero = fun _ => (0 : Felt) := by
    funext i
    simp only [encodeSlot, half_zero, Nat.mul_zero, Nat.add_zero, ite_self]
    decide
  rw [encode, slots, List.map_const', List.length_range]

private theorem encoding_injective {a b : Poly} (h : encode a = encode b) : a = b := by
  have eq := congrArg unpackHint h
  rw [unpack_encode, unpack_encode] at eq
  exact Option.some.inj eq

/-- The scan for a nonzero felt is exactly a nonzero-coefficient test
on the canonical input domain. -/
theorem nonzero_iff (a : Poly) :
    Nonzero a ↔ encode a ≠ List.replicate 29 0 := by
  constructor
  · rintro ⟨i, nz⟩ same
    have eq := encoding_injective (same.trans encode_zero.symm)
    exact nz (by rw [eq, zero_val])
  · intro nz
    by_cases h : ∃ i, (a i).val ≠ 0
    · exact h
    exfalso
    apply nz
    have eq : a = zero := by
      funext i
      apply Fin.ext
      rw [zero_val]
      by_cases hit : (a i).val = 0
      · exact hit
      · exact (h ⟨i,hit⟩).elim
    rw [eq, encode_zero]

/-- Return the full decoder's decision as soon as a nonzero word is
seen. Exhausting the list without such a word always returns false. -/
def scan (decoded : Bool) : List Felt → Bool
  | [] => false
  | x :: xs => if x = 0 then scan decoded xs else decoded

private theorem scan_iff (decoded : Bool) (words : List Felt) :
    scan decoded words = true ↔
      words ≠ List.replicate words.length 0 ∧ decoded = true := by
  induction words with
  | nil => simp [scan]
  | cons x xs ih =>
    by_cases h : x = 0
    · subst x
      simp [scan, ih, List.replicate_succ]
    · simp [scan, h, List.replicate_succ]

/-- The common outer length guard. -/
def guardKey (words : List Felt) (decoded : Bool) : Bool :=
  if words.length = 29 then scan decoded words else false

/-- Acceptance requires the exact length, at least one nonzero felt,
and successful decoding of the entire input, including the final slot. -/
theorem guard_iff (words : List Felt) (decoded : Bool) :
    guardKey words decoded = true ↔
      words.length = 29 ∧ words ≠ List.replicate 29 0 ∧ decoded = true := by
  by_cases h : words.length = 29
  · simp only [guardKey, h, ite_true, scan_iff, true_and]
  · simp [guardKey, h]

/-- The direct account uses unpack_512_u16. -/
def direct (words : List Felt) : Bool :=
  guardKey words (unpackAs widen words).isSome

/-- The hint account uses unpack_512_zq. -/
def hinted (words : List Felt) : Bool :=
  guardKey words (unpackHint words).isSome

/-- Widening the canonical digits to u16 never changes this decision,
including on inputs that fail to decode. -/
theorem agreement (words : List Felt) : direct words = hinted words := by
  rw [direct, hinted, decoder_agreement, unpackDirect, Option.isSome_map]

/-- The hint guard accepts exactly the unique encodings of nonzero keys. -/
theorem hinted_iff (words : List Felt) : hinted words = true ↔ Allowed words := by
  rw [hinted, guard_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, nz, a, decoded⟩
    have h := (unpack_iff words a).mp decoded
    exact ⟨a, h, (nonzero_iff a).mpr (by rw [← h]; exact nz)⟩
  · rintro ⟨a, rfl, nz⟩
    exact ⟨encode_length a, (nonzero_iff a).mp nz, a, unpack_encode a⟩

/-- The direct guard has precisely the same acceptance set. -/
theorem direct_iff (words : List Felt) : direct words = true ↔ Allowed words := by
  rw [agreement, hinted_iff]

/-- Both guards reject an all-zero 29-felt input even though the
polynomial codec accepts its representation. -/
theorem zero_rejected :
    direct (List.replicate 29 0) = false ∧ hinted (List.replicate 29 0) = false := by
  rw [agreement]
  have bad : hinted (List.replicate 29 0) ≠ true := by
    rw [hinted, Ne, guard_iff]
    exact fun h => h.2.1 rfl
  exact ⟨Bool.eq_false_iff.mpr bad, Bool.eq_false_iff.mpr bad⟩

/-- An invalid digit bound or shape remains a rejection even if the
first scanned word was nonzero. -/
theorem malformed {words : List Felt} (bad : ¬ Canonical words) :
    direct words = false ∧ hinted words = false := by
  rw [agreement]
  have rejected : hinted words = false := by
    apply Bool.eq_false_iff.mpr
    rw [hinted, Ne, guard_iff, (reject_noncanonical bad).1]
    exact fun h => Bool.false_ne_true h.2.2
  exact ⟨rejected, rejected⟩

private theorem allowed_key {hash : Felt} {key body : List Felt} {d : Input}
    (parsed : Public.Body hash key body d) : Allowed key ↔ Nonzero d.key := by
  constructor
  · rintro ⟨p, stored, nz⟩
    have h := encoding_injective (stored.symm.trans parsed.1)
    exact h ▸ nz
  · intro nz
    exact ⟨d.key, parsed.1, nz⟩

/-- Conjoining registration with the direct predicate precisely adds
nonzeroness of the decoded transformed public key. -/
theorem direct_with_guard (hash : Felt) (key body : List Felt) :
    direct key = true ∧ Public.DirectSHAKE Pairs.implementation hash key body ↔
      ∃ d, Public.Body hash key body d ∧ Nonzero d.key ∧ Public.Short d := by
  rw [direct_iff, Public.direct_iff Pairs.stream_eq]
  constructor
  · rintro ⟨ok, d, parsed, short⟩
    exact ⟨d, parsed, (allowed_key parsed).mp ok, short⟩
  · rintro ⟨d, parsed, ok, short⟩
    exact ⟨(allowed_key parsed).mpr ok, d, parsed, short⟩

/-- For the other account the same extra condition applies while the
canonical suffix and inclusive norm remain mandatory. -/
theorem hinted_with_guard (hash : Felt) (key sig : List Felt) :
    hinted key = true ∧ Public.HintedSHAKE Pairs.implementation hash key sig ↔
      sig.length = 60 ∧ ∃ d, Public.Body hash key (sig.take 31) d ∧ Nonzero d.key ∧
        sig.drop 31 = Public.productWords d ∧ Public.Short d := by
  rw [hinted_iff, Public.hinted_iff Pairs.stream_eq]
  constructor
  · rintro ⟨ok, len, d, parsed, suffix, short⟩
    exact ⟨len, d, parsed, (allowed_key parsed).mp ok, suffix, short⟩
  · rintro ⟨len, d, parsed, ok, suffix, short⟩
    exact ⟨(allowed_key parsed).mpr ok, len, d, parsed, suffix, short⟩

/-- The unique-extension comparison is preserved by the two guards. -/
theorem unique_extension (hash : Felt) (key body : List Felt) :
    direct key = true ∧ Public.DirectSHAKE Pairs.implementation hash key body ↔
      hinted key = true ∧ Public.UniqueExtension Pairs.implementation hash key body := by
  rw [agreement, Public.unique_extension_iff Pairs.stream_eq]

end HairyCairoSpec.Verify.Falcon.Key
