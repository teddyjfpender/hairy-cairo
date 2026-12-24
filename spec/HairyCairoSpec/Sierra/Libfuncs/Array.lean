import HairyCairoSpec.Sierra.Libfunc

/-! # Array libfuncs

Upstream: `cairo-lang-sierra-2.22.0/src/extensions/modules/array.rs`. An `Array<T>` value is two
cells, the start and the end pointer of its segment. `array_new` returns an empty array: start and
end are the same pointer, a fresh segment the runner allocates (`AllocSegment`). Which address
the segment gets is the runner's choice, so the relation allows any pointer: the semantics is
nondeterministic in the address only, like `alloc_local`.
-/

namespace HairyCairoSpec.Sierra

/-- `array_new<T>`: `() -> (Array<T>)`, an empty array `[p, p]` at some pointer `p`. -/
def arrayNew : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ ∃ p, outs = [[p, p]]

end HairyCairoSpec.Sierra

namespace HairyCairoSpec.Sierra

/-- `array_append<T>`: `(Array<T>, T) -> (Array<T>)`. The array `[start, end]` becomes
`[start, end + n]` for an element of `n` cells.

What this relation does **not** say: that the element's cells are now at `end .. end + n - 1`.
Array contents are memory, and a `LibfuncSem` relates values only (as for `array_new`, whose
pointer is unconstrained). The code does assert them (`[e_i] = [[end] + i]`), and a run through it
establishes those assertions. `Refine.WriteOnce.append_stores` exports them for one statement.
`Refine/Recorded.lean` adds them to every append of a program, and `Refine/ArrayFlow.lean` follows
the lists. `check_sound` itself keeps this relation and says nothing about what an array holds. -/
def arrayAppend : LibfuncSem where
  branches := 1
  pre ins := ∃ a b v, ins = [[a, b], v]
  rel br ins outs := br = 0 ∧ ∃ a b v, ins = [[a, b], v] ∧ outs = [[a, b + Felt.ofNat' v.length]]

theorem arrayAppend_det : arrayAppend.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, a, e, v, rfl, rfl⟩ ⟨rfl, a', e', v', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra

/-! ## Reading arrays

An array is read through boxes: `array_pop_front` and `array_get` return a `Box<T>`, a pointer
into the array's segment, and `unbox` reads the element from the heap (`Sierra/Libfuncs/Box.lean`).
The relations below are pointer arithmetic only. They are stated on the field elements the
pointers are, with no well-formedness assumption on the array (`start ≤ end`, `end - start` a
multiple of the element size): a relation states what the libfunc does with any two pointers.
-/

namespace HairyCairoSpec.Sierra

/-- `array_pop_front<T>`, `array_snapshot_pop_front<T>` and `array_pop_front_consume<T>`
(`consume`), for `T` of `n` cells: branch 0 when the array `[a, b]` is not empty (`a ≠ b`), with
the rest `[a + n, b]` and a box of the first element (`a`); branch 1 when it is empty, with the
array itself, or nothing for `array_pop_front_consume`. -/
def arrayPopFront (n : Nat) (consume : Bool) : LibfuncSem where
  branches := 2
  pre ins := ∃ a b, ins = [[a, b]]
  rel br ins outs := ∃ a b, ins = [[a, b]] ∧
    ((br = 0 ∧ a ≠ b ∧ outs = [[a + Felt.ofNat' n, b], [a]]) ∨
     (br = 1 ∧ a = b ∧ outs = if consume then [] else [[a, b]]))

theorem arrayPopFront_det (n : Nat) (consume : Bool) : (arrayPopFront n consume).Deterministic := by
  rintro ins b b' outs outs' - ⟨a, e, rfl, h⟩ ⟨a', e', h', h''⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rcases h with ⟨rfl, hne, rfl⟩ | ⟨rfl, heq, rfl⟩ <;>
    rcases h'' with ⟨rfl, hne', rfl⟩ | ⟨rfl, heq', rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd heq' hne
  · exact absurd heq hne'
  · exact ⟨rfl, rfl⟩

/-- `array_len<T>` for `T` of one cell: the length `b - a` of `[a, b]`. -/
def arrayLen : LibfuncSem where
  branches := 1
  pre ins := ∃ a b, ins = [[a, b]]
  rel br ins outs := br = 0 ∧ ∃ a b, ins = [[a, b]] ∧ outs = [[b - a]]

theorem arrayLen_det : arrayLen.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, a, e, rfl, rfl⟩ ⟨rfl, a', e', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- `array_get<T>` for `T` of `n` cells: `(RangeCheck, Snapshot<Array<T>>, u32) -> ...`. With the
array `[a, b]` and the index `i`, the element's offset is `o = i * n` and the length in cells is
`l = b - a`. Branch 0 (in range) when `l - (o + 1)` is below `2^128`, with the range-check pointer
advanced by one and a box at `a + o`; branch 1 (out of range) when `o - l` is below `2^128`, with
the pointer advanced by one. The two conditions exclude each other (`arrayGet_det`); for an array
whose length and offset are below `2^128`, branch 0 is exactly `o < l` (`arrayGet_inRange_iff`). -/
def arrayGet (n : Nat) : LibfuncSem where
  branches := 2
  pre ins := ∃ rc a b i, ins = [[rc], [a, b], [i]] ∧ i.val < 2 ^ 32
  rel br ins outs := ∃ rc a b i, ins = [[rc], [a, b], [i]] ∧
    ((br = 0 ∧ (b - a - (i * Felt.ofNat' n + 1)).val < 2 ^ 128 ∧
        outs = [[rc + 1], [a + i * Felt.ofNat' n]]) ∨
     (br = 1 ∧ (i * Felt.ofNat' n - (b - a)).val < 2 ^ 128 ∧ outs = [[rc + 1]]))

/-- `x` and `-1 - x` are not both below `2^128`. -/
theorem not_both_small (x y : Felt) (hxy : x + y + 1 = 0) (hx : x.val < 2 ^ 128)
    (hy : y.val < 2 ^ 128) : False := by
  have h := congrArg Fin.val hxy
  rw [Felt.val_add, Felt.val_add] at h
  have h1 : (1 : Felt).val = 1 := by decide
  have h0 : (0 : Felt).val = 0 := rfl
  rw [h1, h0] at h
  have hP := two_pow_251_lt_PRIME
  have hs : (x.val + y.val) % PRIME = x.val + y.val := Nat.mod_eq_of_lt (by omega)
  rw [hs] at h
  have : (x.val + y.val + 1) % PRIME = x.val + y.val + 1 := Nat.mod_eq_of_lt (by omega)
  omega

/-- `(l - (o + 1)) + (o - l) + 1 = 0`. -/
theorem sub_add_sub_add_one (l o : Felt) : (l - (o + 1)) + (o - l) + 1 = 0 := by
  apply Fin.ext
  have h1 : (1 : Felt).val = 1 := by decide
  have h0 : (0 : Felt).val = 0 := rfl
  rw [Felt.val_add, Felt.val_add, Felt.val_sub, Felt.val_sub, Felt.val_add, h1, h0]
  have := l.isLt; have := o.isLt
  generalize l.val = L at *
  generalize o.val = O at *
  simp only [PRIME_eq] at *
  omega

/-- For a length and an offset below `2^128`, `array_get`'s in-range condition is `o < l`. -/
theorem arrayGet_inRange_iff (l o : Felt) (hl : l.val < 2 ^ 128) (ho : o.val < 2 ^ 128) :
    (l - (o + 1)).val < 2 ^ 128 ↔ o.val < l.val := by
  have h1 : (1 : Felt).val = 1 := by decide
  rw [Felt.val_sub, Felt.val_add, h1]
  generalize l.val = L at *
  generalize o.val = O at *
  simp only [PRIME_eq] at *
  omega

theorem arrayGet_det (n : Nat) : (arrayGet n).Deterministic := by
  rintro ins b b' outs outs' - ⟨rc, a, e, i, rfl, h⟩ ⟨rc', a', e', i', h', h''⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h'
  have hsum : (e - a - (i * Felt.ofNat' n + 1)) + (i * Felt.ofNat' n - (e - a)) + 1 = 0 :=
    sub_add_sub_add_one _ _
  rcases h with ⟨rfl, h₀, rfl⟩ | ⟨rfl, h₁, rfl⟩ <;>
    rcases h'' with ⟨rfl, h₀', rfl⟩ | ⟨rfl, h₁', rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (not_both_small _ _ hsum h₀ h₁').elim
  · exact (not_both_small _ _ hsum h₀' h₁).elim
  · exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
