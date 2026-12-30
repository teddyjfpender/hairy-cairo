import HairyCairoSpec.Contract.ByteLayout

/-!
# What a successful ByteArray read establishes

The reader follows `inner_read_byte_array` of corelib 2.22.0's
`starknet/storage_access.cairo`. Storage here is a function on one domain. The
journal records every requested cell, including the first malformed value.
This model concerns successful storage syscalls. It does not assume the words
returned by those calls are valid, or require different slots to be distinct.
-/

namespace HairyCairoSpec.Contract.Bytes

/-- The three errors raised by the decoder itself. -/
inductive Fault where
  /-- A length larger than a Cairo `usize`. -/
  | length
  /-- A full word outside `bytes31`. -/
  | full
  /-- A pending word that cannot be represented at the given width. -/
  | pending
  deriving Repr, DecidableEq

/-- The error data returned by `Store`. -/
def Fault.word : Fault → Felt
  | .length => Starknet.text "Invalid ByteArray length"
  | .full => Starknet.text "Invalid value"
  | .pending => Starknet.text "Invalid pending word"

/-- Outcome of the storage decoder, separate from syscall failure. -/
inductive Result where
  /-- All words were valid. -/
  | ok (value : Words)
  /-- The first invalid word. -/
  | error (why : Fault)
  deriving Repr, DecidableEq

/-- A view of one domain of one contract. -/
abbrev Memory := Felt → Felt

/-- Every cell in a journal agrees with the given memory. -/
def Holds (m : Memory) (t : List Cell) : Prop := ∀ x ∈ t, m x.1 = x.2

/-- Splitting off the first observation preserves exactly the rest of the obligations. -/
theorem holds_cons {m : Memory} {a x : Felt} {t : List Cell} :
    Holds m ((a, x) :: t) ↔ m a = x ∧ Holds m t := by
  simp [Holds]

/-- The read loop. Its final case omits an empty pending word entirely. A prior
error prevents every later read. The trace and the data are both in program order. -/
def pull (key : Cursor → Felt) (m : Memory) (width : Nat) : Nat → Cursor → List Cell × Result
  | 0, c =>
      if width = 0 then ([], .ok ⟨[], 0, 0⟩)
      else
        let x := m (key c)
        ([(key c, x)], if x.val < 256 ^ width then .ok ⟨[], x, width⟩ else .error .pending)
  | n + 1, c =>
      let x := m (key c)
      if x.val < 2 ^ 248 then
        match pull key m width n c.step with
        | (t, .ok v) => ((key c, x) :: t, .ok { v with full := x :: v.full })
        | (t, .error why) => ((key c, x) :: t, .error why)
      else ([(key c, x)], .error .full)

/-- Invariant at every read cut. The remaining count and cursor determine the entire
suffix, every decoded word is valid at its own width, and the journal matches storage. -/
theorem pull_sound {key : Cursor → Felt} {m : Memory} {width n : Nat} {c : Cursor}
    {t : List Cell} {v : Words} (h : pull key m width n c = (t, .ok v)) :
    v.full.length = n ∧ v.width = width ∧ (∀ x ∈ v.full, x.val < 2 ^ 248) ∧
    v.pending.val < 256 ^ width ∧ t = place key c v.payload ∧ Holds m t := by
  induction n generalizing c t v with
  | zero =>
    rw [pull] at h
    split at h
    · next empty =>
      cases h
      subst width
      simp [Words.payload, place, Holds]
    · next nonzero =>
      dsimp only at h
      split at h
      · next small =>
        cases h
        simp [Words.payload, nonzero, place, Holds, small]
      · cases h
  | succ n ih =>
    rw [pull] at h
    dsimp only at h
    split at h
    · next small =>
      split at h
      · next rest value result =>
        cases h
        obtain ⟨size, tail, good, valid, layout, stored⟩ := ih result
        exact ⟨by simp [size], tail, by simpa using And.intro small good, valid,
          by rw [layout]; rfl, holds_cons.mpr ⟨rfl, stored⟩⟩
      · cases h
    · cases h

private theorem pull_complete (key : Cursor → Felt) (m : Memory) (c : Cursor) (xs : List Felt)
    (p : Felt) (width : Nat) (good : ∀ x ∈ xs, x.val < 2 ^ 248) (valid : p.val < 256 ^ width)
    (stored : Holds m (place key c (Words.mk xs p width).payload)) :
    pull key m width xs.length c =
      (place key c (Words.mk xs p width).payload, .ok ⟨xs, p, width⟩) := by
  induction xs generalizing c with
  | nil =>
    by_cases empty : width = 0
    · subst width
      have hz : p = 0 := by
        apply Fin.ext
        rw [Nat.pow_zero] at valid
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ valid)
      simp [pull, Words.payload, place, hz]
    · simp only [Words.payload, List.nil_append, empty, ↓reduceIte, place, holds_cons] at stored
      simp [pull, Words.payload, place, empty, stored.1, valid]
  | cons x xs ih =>
    have head := good x (by simp)
    have rest : ∀ y ∈ xs, y.val < 2 ^ 248 := fun y hy => good y (by simp [hy])
    change Holds m ((key c, x) :: place key c.step (Words.mk xs p width).payload) at stored
    obtain ⟨here, more⟩ := holds_cons.mp stored
    rw [List.length_cons, pull]
    simp only [here, head, ↓reduceIte, ih c.step rest more]
    rfl

/-- Decoding starts with the length cell, then uses quotient and remainder by 31.
An invalid length rejects immediately. -/
def read (key : Cursor → Felt) (base : Felt) (m : Memory) : List Cell × Result :=
  let size := m base
  if size.val < 2 ^ 32 then
    let (t, result) := pull key m (size.val % 31) (size.val / 31) (cursor 0)
    ((base, size) :: t, result)
  else ([(base, size)], .error .length)

/-- Every successful read reconstructs a canonical value. The journal is exactly
the one its writer would emit, including the header. -/
theorem read_sound {key : Cursor → Felt} {base : Felt} {m : Memory} {t : List Cell} {v : Words}
    (h : read key base m = (t, .ok v)) :
    v.Valid ∧ v.size < 2 ^ 32 ∧ t = writes key base v ∧ Holds m t := by
  unfold read at h
  dsimp only at h
  split at h
  · next small =>
    cases loop : pull key m ((m base).val % 31) ((m base).val / 31) (cursor 0) with
    | mk rest result =>
      rw [loop] at h
      cases h
      obtain ⟨count, width, good, valid, layout, stored⟩ := pull_sound loop
      have size : v.size = (m base).val := by
        rw [Words.size, count, width, Nat.div_add_mod]
      have header : Felt.ofNat' v.size = m base := by
        apply Fin.ext
        rw [size, Felt.val_ofNat', Nat.mod_eq_of_lt (m base).isLt]
      have bound : v.full.length < PRIME := by rw [PRIME_eq]; omega
      exact ⟨⟨bound, good, by omega, by rw [width]; exact valid⟩, by omega,
        by rw [writes, header, layout], holds_cons.mpr ⟨rfl, stored⟩⟩
  · cases h

/-- If every expected word is present, the reader is guaranteed to succeed. -/
theorem read_complete {key : Cursor → Felt} {base : Felt} {m : Memory} {v : Words}
    (ok : v.Valid) (small : v.size < 2 ^ 32) (stored : Holds m (writes key base v)) :
    read key base m = (writes key base v, .ok v) := by
  obtain ⟨header, data⟩ := holds_cons.mp stored
  obtain ⟨count, width⟩ := size_parts ok
  have exactSize : (m base).val = v.size := by
    rw [header, Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
  have reads := pull_complete key m (cursor 0) v.full v.pending v.width ok.2.1 ok.2.2.2 data
  unfold read
  dsimp only
  rw [exactSize, ite_eq_left small, count, width, reads, header]
  rfl

/-- Exact characterization for arbitrary storage and arbitrary page functions. -/
theorem read_iff {key : Cursor → Felt} {base : Felt} {m : Memory} {t : List Cell} {v : Words} :
    read key base m = (t, .ok v) ↔
      v.Valid ∧ v.size < 2 ^ 32 ∧ t = writes key base v ∧ Holds m t := by
  refine ⟨read_sound, ?_⟩
  rintro ⟨ok, small, rfl, stored⟩
  exact read_complete ok small stored

/-! ## Controls -/

private def positions (c : Cursor) : Felt := Felt.ofNat' (c.linear + 1)

private def exampleStore (a b c : Felt) : Memory := fun i =>
  if i = 0 then a else if i = 1 then b else c

/-- Corruption is reported at the first invalid cell. The length, full-word and
pending-word failures have different journals. -/
example : read positions 0 (exampleStore (Felt.ofNat' (2 ^ 32)) 0 0) =
      ([(0, Felt.ofNat' (2 ^ 32))], .error .length) ∧
    read positions 0 (exampleStore 32 (Felt.ofNat' (2 ^ 248)) 0) =
      ([(0, 32), (1, Felt.ofNat' (2 ^ 248))], .error .full) ∧
    read positions 0 (exampleStore 32 65 256) =
      ([(0, 32), (1, 65), (2, 256)], .error .pending) := by decide +kernel

/-- Old cells after a shorter value are never consulted, including a stale pending word. -/
example : read positions 0 (exampleStore 0 99 98) = ([(0, 0)], .ok ⟨[], 0, 0⟩) ∧
    read positions 0 (exampleStore 31 65 98) = ([(0, 31), (1, 65)], .ok ⟨[65], 0, 0⟩) ∧
    read positions 0 (exampleStore 32 65 0) =
      ([(0, 32), (1, 65), (2, 0)], .ok ⟨[65], 0, 1⟩) := by decide +kernel

end HairyCairoSpec.Contract.Bytes
