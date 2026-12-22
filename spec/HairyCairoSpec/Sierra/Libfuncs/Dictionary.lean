import HairyCairoSpec.Sierra.Libfunc

/-! # Dictionary records and the external consistency conditions

The machine code constrains individual three-cell records. A lookup
returns the actual second cell. To identify that cell with the preceding
value at this key requires a consistent access history. A separate
condition about the segment arena gives distinct allocation starts.
Neither condition follows from a dictionary hint or from total memory.
-/

namespace HairyCairoSpec.Sierra

namespace Dictionary

/-- The field pointer and the effective natural address used by the
instruction. Only the latter indexes the heap. -/
def Address (p : Felt) (a : Nat) : Prop := p.val = a % PRIME ∧ a < PRIME + 2 ^ 15

theorem Address.canonical {p : Felt} {a : Nat} (h : Address p a) (ha : a < PRIME) :
    p.val = a := h.1.trans (Nat.mod_eq_of_lt ha)

/-- Canonical addresses imply that advancing the pointer links the
entry to its finalization at exactly the third cell. -/
theorem aligned {p : Felt} {a b : Nat} (hp : Address p a)
    (hq : Address (p + Felt.ofNat' 3) b) (ha : a + 3 < PRIME) (hb : b < PRIME) :
    b = a + 3 := by
  rw [← hq.canonical hb, Felt.val_add, hp.canonical (by omega),
    show (Felt.ofNat' 3).val = 3 by decide, Nat.mod_eq_of_lt ha]

/-- The VM sees the key and reads the previous value at the next cell. -/
def Open (H : Heap) (a : Nat) (key previous : Felt) : Prop :=
  H a = some key ∧ H (a+1) = some previous

/-- The entry pointer points one cell past the new value. -/
def Close (H : Heap) (b : Nat) (newValue : Felt) : Prop :=
  0 < b ∧ H (b-1) = some newValue

/-- The abstract single-cell dictionary, indexed by keys. -/
abbrev State := Felt → Felt

/-- Functional update at one key. -/
def update (state : State) (key value : Felt) : State :=
  fun k => if k = key then value else state k

/-- A consistency condition on the actual heap. Entries are contiguous,
start from zero and must carry the most recent value of their own key.
This is a premise until the squash protocol is verified. -/
inductive History (H : Heap) (start : Nat) : Nat → State → Prop
  /-- No access has occurred. -/
  | empty : History H start 0 (fun _ => 0)
  /-- Exactly one three-cell access whose previous value matches the prefix. -/
  | next {i : Nat} {before : State} {key newValue : Felt} :
    History H start i before →
    Open H (start + i * 3) key (before key) →
    Close H (start + i * 3 + 3) newValue →
    History H start (i+1) (update before key newValue)

variable {H : Heap} {start i a b : Nat} {before after : State} {key previous newValue : Felt}

theorem History.unique (h : History H start i before) (g : History H start i after) :
    before = after := by
  induction h generalizing after with
  | empty => cases g; rfl
  | next _ opened closed ih =>
    cases g with
    | next prior opened' closed' =>
      have k := Option.some.inj (opened.1.symm.trans opened'.1)
      have v := Option.some.inj (closed.2.symm.trans closed'.2)
      rw [k, v, ih prior]

/-- Alignment and consistency at the actual read and write positions. -/
def Contract (H : Heap) (a b : Nat) (before after : State) : Prop :=
  ∃ start i, a = start + i * 3 ∧ b = a + 3 ∧
    History H start i before ∧ History H start (i+1) after

theorem Contract.lookup (h : Contract H a b before after)
    (opened : Open H a key previous) (closed : Close H b newValue) :
    previous = before key ∧ after = update before key newValue := by
  obtain ⟨start, i, rfl, rfl, prior, next⟩ := h
  cases next with
  | next prior' opened' closed' =>
    have k := Option.some.inj (opened.1.symm.trans opened'.1)
    have v := Option.some.inj (closed.2.symm.trans closed'.2)
    have x := Option.some.inj (opened.2.symm.trans opened'.2)
    rw [k, v, x, prior.unique prior']
    exact ⟨rfl, rfl⟩

/-- Reusing a record or skipping one breaks the address continuity premise. -/
theorem no_skip (bad : b ≠ a + 3) : ¬ Contract H a b before after := by
  rintro ⟨_, _, _, eq, _⟩
  exact bad eq

/-- An inconsistent previous value cannot be part of a valid history. -/
theorem no_stale (opened : Open H a key previous) (closed : Close H b newValue)
    (bad : previous ≠ before key) : ¬ Contract H a b before after :=
  fun h => bad (h.lookup opened closed).1

/-- Two successive accesses to the same key return the just-written
value on the second access, independent of the earlier value. -/
theorem consecutive {c : Nat} {state : State} {old value : Felt}
    (h : Contract H a b before state) (g : Contract H b c state after)
    (opened : Open H a key old) (closed : Close H b value)
    (opened' : Open H b key previous) (closed' : Close H c newValue) : previous = value := by
  rw [(g.lookup opened' closed').1, (h.lookup opened closed).2]
  simp [update]

/-- Allocation reads the old arena triple, copies the info pointer and
finalization count, increments the allocation count, and returns the
first cell of the indexed info record. -/
def Allocation (H : Heap) (a : Nat) (info count finalized start : Felt) : Prop :=
  3 ≤ a ∧ H (a-3) = some info ∧ H (a-2) = some count ∧ H (a-1) = some finalized ∧
  H a = some info ∧ H (a+1) = some (count + Felt.ofInt 1) ∧ H (a+2) = some finalized ∧
  H (info + count * Felt.ofInt 3).val = some start

/-- External segment-arena conditions. Counts and the info address fit
without wrapping. An info slot is `(start, end, closing ordinal)`.

Starts are not simply distinct. The heap is flat, and an empty dictionary
segment has the base of the segment after it, so slots `(758, 758)` and
`(758, 764)` occur together in ordinary runs. The condition is that a slot
whose start is used again by a later slot is empty. -/
structure ArenaContract (H : Heap) (info count finalized : Felt) : Prop where
  /-- The next count is representable. -/
  countBound : count.val + 1 < PRIME
  /-- Finalization cannot precede allocation. -/
  ordered : finalized.val ≤ count.val
  /-- The address of the next info slot is representable. -/
  indexBound : info.val + count.val * 3 < PRIME
  /-- An allocated segment whose start a later slot shares, the new slot
  included, is empty: it also ends there. -/
  distinct : ∀ i j x, i < j → j ≤ count.val →
    H (info.val + i * 3) = some x → H (info.val + j * 3) = some x →
      H (info.val + i * 3 + 1) = some x

/-- With the arena conditions the field operations become exact natural
address and count computations. An earlier info slot with this start is an
empty segment, so no nonempty dictionary starts here. -/
theorem Allocation.fresh {info count finalized ptr : Felt}
    (h : Allocation H a info count finalized ptr) (ok : ArenaContract H info count finalized) :
    H (info.val + count.val * 3) = some ptr ∧
    (count + Felt.ofInt 1).val = count.val + 1 ∧ finalized.val ≤ count.val ∧
    ∀ i, i < count.val → H (info.val + i * 3) = some ptr →
      H (info.val + i * 3 + 1) = some ptr := by
  obtain ⟨_, _, _, _, _, _, _, slot⟩ := h
  have hb := ok.indexBound
  rw [Felt.val_add, Felt.val_mul, show (Felt.ofInt 3).val = 3 by decide,
    Nat.mod_eq_of_lt (show count.val * 3 < PRIME by omega), Nat.mod_eq_of_lt hb] at slot
  refine ⟨slot, ?_, ok.ordered, ?_⟩
  · rw [Felt.val_add, show (Felt.ofInt 1).val = 1 by decide, Nat.mod_eq_of_lt ok.countBound]
  · intro j lt found
    exact ok.distinct _ _ _ lt (Nat.le_refl _) found slot

end Dictionary

/-- The unconditional allocation record. -/
def dictNew : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ p, vs = [[p]]
    rel := fun b vs ws => b = 0 ∧ ∃ p a info count finalized start,
      vs = [[p]] ∧ Dictionary.Address p a ∧ Dictionary.Allocation H a info count finalized start ∧
      ws = [[p + Felt.ofNat' 3], [start]] }

/-- The unconditional access record. -/
def dictGet : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ p key, vs = [[p], [key]]
    rel := fun b vs ws => b = 0 ∧ ∃ p key a previous,
      vs = [[p], [key]] ∧ Dictionary.Address p a ∧ Dictionary.Open H a key previous ∧
      ws = [[p + Felt.ofNat' 3], [previous]] }

/-- The unconditional entry finalization record. -/
def dictFinalize : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ p value, vs = [[p], [value]]
    rel := fun b vs ws => b = 0 ∧ ∃ p value a,
      vs = [[p], [value]] ∧ Dictionary.Address p a ∧ Dictionary.Close H a value ∧ ws = [[p]] }

/-- Relate the CASM evidence to a map update under the explicit
history condition on the two effective addresses. -/
theorem dict_result {H : Heap} {p key entry previous value : Felt} {ws : List Value}
    (get : (dictGet H).rel 0 [[p], [key]] [[entry], [previous]])
    (finish : (dictFinalize H).rel 0 [[entry], [value]] ws) :
    entry = p + Felt.ofNat' 3 ∧ ws = [[entry]] ∧ ∃ a b,
    Dictionary.Address p a ∧ Dictionary.Address entry b ∧
    Dictionary.Open H a key previous ∧ Dictionary.Close H b value ∧
    ∀ before after, Dictionary.Contract H a b before after →
      previous = before key ∧ after = Dictionary.update before key value := by
  obtain ⟨_, _, _, a, _, eq, hp, open', eq'⟩ := get
  cases eq
  cases eq'
  obtain ⟨_, _, _, b, same, hq, closed, rfl⟩ := finish
  cases same
  exact ⟨rfl, rfl, a, b, hp, hq, open', closed, fun _ _ h => h.lookup open' closed⟩

end HairyCairoSpec.Sierra
