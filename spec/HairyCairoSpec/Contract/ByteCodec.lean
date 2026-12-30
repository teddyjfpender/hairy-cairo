import HairyCairoSpec.Felt

/-!
# The ByteArray wire format

This is the calldata and return-data part of corelib 2.22.0's `ByteArraySerde` in
`byte_array.cairo` and `ArraySerde` in `array.cairo`. The first cell counts full words.
A storage header instead counts **bytes**. A wire value always has a final pair, even
for an empty string. The last word may have leading zero bytes.

The loop consumes a felt count, decreasing it only when nonzero. It must fail on
truncated input even if the count is large. The invariant covers every accumulator,
and `decode_iff` fixes both the value and all remaining calldata.
-/

namespace HairyCairoSpec.Contract.Bytes

/-- The three fields of a Cairo byte array. Width counts the bytes of the pending word. -/
structure Words where
  /-- Full big-endian words of 31 bytes each. -/
  full : List Felt
  /-- The final word, zero if width is zero. -/
  pending : Felt
  /-- The number of bytes in the final word. -/
  width : Nat
  deriving Repr, DecidableEq

/-- Precisely the canonical values on the wire. The full-word count is one felt.
Fitting the byte length into a Cairo `usize` is a separate check for storage. -/
def Words.Valid (v : Words) : Prop :=
  v.full.length < PRIME ∧ (∀ x ∈ v.full, x.val < 2 ^ 248) ∧
  v.width < 31 ∧ v.pending.val < 256 ^ v.width

/-- The length calculated by corelib before its checked conversion to `usize`. -/
def Words.size (v : Words) : Nat := 31 * v.full.length + v.width

/-- The encoded length, all the full words and the pending pair. -/
def Words.encode (v : Words) : List Felt :=
  Felt.ofNat' v.full.length :: (v.full ++ [v.pending, Felt.ofNat' v.width])

/-- `deserialize_array_helper` for full words. The accumulator is in reverse order.
Each nonempty step consumes exactly one word. -/
def consume : Nat → List Felt → List Felt → Option (List Felt × List Felt)
  | 0, input, acc => some (acc.reverse, input)
  | _ + 1, [], _ => none
  | n + 1, x :: xs, acc =>
      if x.val < 2 ^ 248 then consume n xs (x :: acc) else none

/-- The loop stops with exactly the requested prefix in order and without touching its suffix.
This holds also when the caller has already consumed some words into `acc`. -/
theorem consume_iff (n : Nat) (input acc out rest : List Felt) :
    consume n input acc = some (out, rest) ↔
    ∃ xs : List Felt, xs.length = n ∧ (∀ x ∈ xs, x.val < 2 ^ 248) ∧
      input = xs ++ rest ∧ out = acc.reverse ++ xs := by
  induction n generalizing input acc with
  | zero => simp [consume, eq_comm, and_comm]
  | succ n ih =>
    constructor
    · intro h
      cases input with
      | nil => cases h
      | cons x input =>
        rw [consume] at h
        split at h
        · next ok =>
          obtain ⟨xs, size, good, before, after⟩ := (ih _ _).mp h
          exact ⟨x :: xs, by simp [size], by simpa using And.intro ok good,
            by simp [before], by simpa using after⟩
        · cases h
    · rintro ⟨_ | ⟨x, xs⟩, size, good, rfl, rfl⟩
      · cases size
      · simp only [List.length_cons, Nat.succ.injEq] at size
        simp only [List.mem_cons, forall_eq_or_imp] at good
        rw [List.cons_append, consume, ite_eq_left good.1]
        exact (ih _ _).mpr ⟨xs, size, good.2, rfl, by simp⟩

/-- Read exactly one wire value. Test the width before computing the pending-word bound. -/
def decode : List Felt → Option (Words × List Felt)
  | [] => none
  | n :: input => do
      let (full, pending :: width :: rest) ← consume n.val input [] | none
      if width.val < 31 then
        if pending.val < 256 ^ width.val then some (⟨full, pending, width.val⟩, rest) else none
      else none

private theorem back (x : Felt) : Felt.ofNat' x.val = x := by
  apply Fin.ext
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt x.isLt]

/-- Every successful decoding consumes exactly the encoding of a valid value. -/
theorem decode_sound {input rest : List Felt} {v : Words} (h : decode input = some (v, rest)) :
    v.Valid ∧ input = v.encode ++ rest := by
  cases input with
  | nil => cases h
  | cons n input =>
    unfold decode at h
    obtain ⟨⟨full, tail⟩, result, next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, size, good, rfl, rfl⟩ := (consume_iff _ _ _ _ _).mp result
    match tail with
    | [] | [_] => cases next
    | pending :: width :: tail =>
      change (if width.val < 31 then
        if pending.val < 256 ^ width.val then some (⟨_, pending, width.val⟩, tail) else none
        else none) = some (v, rest) at next
      split at next
      · next lt =>
        split at next
        · next small =>
          cases next
          exact ⟨⟨by simpa only [size] using n.isLt, good, lt, small⟩, by simp [Words.encode, size, back]⟩
        · cases next
      · cases next

/-- Every valid value is decoded and leaves the following arguments intact. -/
theorem decode_encode {v : Words} (h : v.Valid) (rest : List Felt) :
    decode (v.encode ++ rest) = some (v, rest) := by
  obtain ⟨size, good, lt, small⟩ := h
  have bound : v.width < PRIME := Nat.lt_trans lt (by decide)
  have loop := (consume_iff v.full.length (v.full ++ v.pending :: Felt.ofNat' v.width :: rest)
    [] v.full (v.pending :: Felt.ofNat' v.width :: rest)).mpr ⟨v.full, rfl, good, rfl, by simp⟩
  simp [Words.encode, decode, Felt.val_ofNat', Nat.mod_eq_of_lt size, loop, Nat.mod_eq_of_lt bound,
    lt, small]

/-- Exact, two-sided contract for the parser. -/
theorem decode_iff {input rest : List Felt} {v : Words} :
    decode input = some (v, rest) ↔ v.Valid ∧ input = v.encode ++ rest :=
  ⟨decode_sound, fun ⟨h, e⟩ => e.symm ▸ decode_encode h rest⟩

/-- A valid prefix cannot steal cells from the next argument. -/
theorem unique {v w : Words} {s t : List Felt} (hv : v.Valid) (hw : w.Valid)
    (same : v.encode ++ s = w.encode ++ t) : v = w ∧ s = t := by
  have h := decode_encode hv s
  rw [same, decode_encode hw] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- The storage length splits back into the full-word count and pending width. -/
theorem size_parts {v : Words} (h : v.Valid) :
    v.size / 31 = v.full.length ∧ v.size % 31 = v.width := by
  have := h.2.2.1
  unfold Words.size
  omega

/-- An omitted pending storage cell has a uniquely determined wire value. -/
theorem no_pending {v : Words} (h : v.Valid) (empty : v.width = 0) : v.pending = 0 := by
  have bound := h.2.2.2
  rw [empty, Nat.pow_zero] at bound
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)

/-! ## Controls -/

/-- The same zero pending word can mean zero bytes or thirty bytes. -/
example : decode [0, 0, 0, 5] = some (⟨[], 0, 0⟩, [5]) ∧
    decode [0, 0, 30] = some (⟨[], 0, 30⟩, []) ∧
    decode [1, Felt.ofNat' (2 ^ 248 - 1), 255, 1, 7] =
      some (⟨[Felt.ofNat' (2 ^ 248 - 1)], 255, 1⟩, [7]) := by decide +kernel

/-- A short prefix, a missing width and oversized cells are each refused. -/
example : decode [2, 99] = none ∧ decode [1, 6, 7] = none ∧
    decode [1, Felt.ofNat' (2 ^ 248), 0, 0] = none ∧
    decode [0, 1, 0] = none ∧ decode [0, 256, 1] = none ∧ decode [0, 0, 31] = none := by
  decide +kernel

end HairyCairoSpec.Contract.Bytes
