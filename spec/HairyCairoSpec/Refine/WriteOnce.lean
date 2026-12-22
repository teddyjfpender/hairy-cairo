import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.Stride
import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Refine.Squash.Arena

/-! # What write-once memory guarantees without an allocator

A prover commits to one memory for the whole run and chooses every value an
allocation hint returns. Nothing in `Casm.Step` says that two such values
differ, or that a segment is unused. This file proves which array, box and
dictionary facts hold anyway. No theorem here mentions
`HairyCairoSpec.Trust.AllocatorContract`, `HairyCairoSpec.Trust.SegmentProvenance`,
freshness or disjointness.

**Arrays and boxes.** `Holds H n a b xs` reads the pointers `[a, b]` as the
list `xs` in the heap `H`. The heap is a fixed function, so whatever an array
held it holds for ever, whichever other pointers reach its cells.

* `Holds.new`: `array_new` returns the empty list at any pointer.
* `append_stores`: a run of the code of `array_append` found the element's
  value at the end pointer. `Holds.append`: the result is the old list and the
  element.
* `Holds.pop`, `Holds.popBack`, `Holds.get`, `Holds.slice`, `Holds.length`:
  reading returns the elements of that list, and the length, bounds and
  emptiness tests are right. `Holds.len` is the case of one-cell elements.
  `Refine/Recorded.lean` and `Refine/ArrayFlow.lean` lift this to whole runs.
* `Holds.unique`: two pointers denote one list.
* `Holds.aliased`: two arrays that start at the same address are prefixes of
  one another. Overlap never changes a value. It only forces values to agree.
* `append_stuck`: if the end cell holds something else, the code has no run.
  This is what freshness prevents. It is a matter of progress, not of the
  values returned.

For boxes the same is `Sierra.intoBox_unbox`.

**Dictionaries.** A dictionary value is only an end pointer. Its start is
looked up in the segment arena at an index the prover supplies, so write-once
memory does not tie a dictionary to its own start. `HairyCairoChecker.V1.Adversary.dict_read`
is a run in which a new dictionary reads another one's value. `Arena.Chained.registered` proves that the
check the upstream executable wrapper makes after `main` (each start is one
past the previous end) restores the link, for every choice of the indices.
`Refine/ArenaCheck.lean` and `Refine/ArenaLog.lean` derive its premises from the
check's code and the arena's records.
The two memory contracts do not (`Adversary.dict_contracts`).
-/

namespace HairyCairoSpec.Refine.WriteOnce

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-! ## Field arithmetic of element offsets -/

theorem ofNat'_add (j k : Nat) : Felt.ofNat' (j + k) = Felt.ofNat' j + Felt.ofNat' k := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.add_mod]

theorem add_zero' (a : Felt) : a + Felt.ofNat' 0 = a := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

theorem add_sub_self (a d : Felt) : a + d - a = d := by
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_add]
  have := a.isLt; have := d.isLt
  generalize a.val = x at *
  generalize d.val = y at *
  simp only [PRIME_eq] at *
  omega

theorem val_small {k : Nat} (h : k < PRIME) : (Felt.ofNat' k).val = k := by
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt h]

theorem add_left_cancel' {a d e : Felt} (h : a + d = a + e) : d = e := by
  rw [← add_sub_self a d, h, add_sub_self]

/-- An index times the element size. -/
theorem mul_offset (i : Felt) (n : Nat) :
    i * Felt.ofNat' n = Felt.ofNat' (i.val * n) := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Nat.mul_mod_mod]

/-! ## The list an array denotes -/

variable {H : Heap} {n : Nat} {a b : Felt} {xs ys : List Value} {v : Value}

theorem mapM_length {α : Type} {f : α → Option Felt} : ∀ {js : List α} {v : Value},
    js.mapM f = some v → v.length = js.length
  | [], _, h => by cases h; rfl
  | j :: js, v, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, w, hw, rfl⟩ := h
    simp [mapM_length hw]

theorem read_length {p : Felt} (h : H.read p n = some v) : v.length = n :=
  (mapM_length h).trans List.length_range

/-- Consecutive elements of `n` cells from `a` on. -/
def Elems (H : Heap) (n : Nat) : Felt → List Value → Prop
  | _, [] => True
  | a, x :: xs => H.read a n = some x ∧ Elems H n (a + Felt.ofNat' n) xs

/-- The pointers `[a, b]` denote the list `xs` of elements of `n` cells. -/
def Holds (H : Heap) (n : Nat) (a b : Felt) (xs : List Value) : Prop :=
  Elems H n a xs ∧ b = a + Felt.ofNat' (xs.length * n)

theorem Elems.append_iff : ∀ {xs : List Value} {a : Felt}, Elems H n a (xs ++ ys) ↔
    Elems H n a xs ∧ Elems H n (a + Felt.ofNat' (xs.length * n)) ys
  | [], a => by simp [Elems, add_zero']
  | x :: xs, a => by
    simp only [List.cons_append, Elems, Elems.append_iff (xs := xs), List.length_cons, and_assoc]
    rw [Felt.add_assoc', ← ofNat'_add, Nat.succ_mul, Nat.add_comm n]

theorem Elems.get : ∀ {xs : List Value} {a : Felt}, Elems H n a xs → ∀ {i : Nat} (hi : i < xs.length),
    H.read (a + Felt.ofNat' (i * n)) n = some xs[i]
  | x :: xs, a, h, 0, _ => by simpa [add_zero'] using h.1
  | x :: xs, a, h, i + 1, hi => by
    have := Elems.get h.2 (Nat.lt_of_succ_lt_succ hi)
    rwa [Felt.add_assoc', ← ofNat'_add, Nat.add_comm n, ← Nat.succ_mul] at this

/-- At one address the shorter list is a prefix of the longer. -/
theorem Elems.prefix : ∀ {xs ys : List Value} {a : Felt}, Elems H n a xs → Elems H n a ys →
    xs.length ≤ ys.length → xs <+: ys
  | [], _, _, _, _, _ => List.nil_prefix
  | x :: xs, y :: ys, a, hx, hy, le => by
    obtain rfl : x = y := Option.some.inj (hx.1.symm.trans hy.1)
    exact List.cons_prefix_cons.mpr ⟨rfl, Elems.prefix hx.2 hy.2 (Nat.le_of_succ_le_succ le)⟩

/-- **`array_new` returns the empty list**, at every pointer the prover picks. -/
theorem Holds.new (h : arrayNew.rel 0 [] [[a, b]]) : Holds H n a b [] := by
  obtain ⟨_, _, p, e⟩ := h
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨trivial, by simp [add_zero']⟩

/-- **`array_append` adds its element at the end.** `stored` is what
`append_stores` proves of the code. The premise is about this array only: no
other pointer is mentioned. -/
theorem Holds.append {a' b' : Felt} (h : Holds H n a b xs) (stored : H.read b n = some v)
    (rel : arrayAppend.rel 0 [[a, b], v] [[a', b']]) : Holds H n a' b' (xs ++ [v]) := by
  obtain ⟨_, _, _, _, e, e'⟩ := rel
  simp only [List.cons.injEq, and_true] at e e'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨cells, rfl⟩ := h
  refine ⟨Elems.append_iff.mpr ⟨cells, stored, trivial⟩, ?_⟩
  rw [read_length stored, Felt.add_assoc', ← ofNat'_add, List.length_append, Nat.add_mul]
  simp

/-- **Two pointers denote one list**, up to lengths the field can represent. -/
theorem Holds.unique (pos : 0 < n) (hx : Holds H n a b xs) (hy : Holds H n a b ys)
    (sx : xs.length * n < PRIME) (sy : ys.length * n < PRIME) : xs = ys := by
  have e := add_left_cancel' (hx.2.symm.trans hy.2)
  have e := congrArg Fin.val e
  rw [val_small sx, val_small sy] at e
  have len : xs.length = ys.length := Nat.eq_of_mul_eq_mul_right pos e
  exact (Elems.prefix hx.1 hy.1 (Nat.le_of_eq len)).eq_of_length len

/-- **Overlap cannot change a value.** Two arrays that start at one address
agree on every element they both have. -/
theorem Holds.aliased {b' : Felt} (hx : Holds H n a b xs) (hy : Holds H n a b' ys) :
    xs <+: ys ∨ ys <+: xs := by
  rcases Nat.le_total xs.length ys.length with le | le
  · exact .inl (Elems.prefix hx.1 hy.1 le)
  · exact .inr (Elems.prefix hy.1 hx.1 le)

/-- **`array_pop_front` returns the first element and the rest**, and takes
the empty branch only on the empty list. -/
theorem Holds.pop {consume : Bool} {br : Nat} {outs : List Value} (pos : 0 < n)
    (h : Holds H n a b xs) (small : xs.length * n < PRIME)
    (rel : (arrayPopFront n consume).rel br [[a, b]] outs) :
    (br = 0 ∧ ∃ x rest a' p, xs = x :: rest ∧ outs = [[a', b], [p]] ∧ Holds H n a' b rest ∧
      ∀ br' ws, (unbox n H).rel br' [[p]] ws → ws = [x]) ∨ (br = 1 ∧ xs = []) := by
  obtain ⟨_, _, e, rel⟩ := rel
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨cells, stop⟩ := h
  rcases rel with ⟨rfl, ne, rfl⟩ | ⟨rfl, eq, _⟩
  · cases xs with
    | nil => exact absurd (by simpa [add_zero'] using stop.symm) ne
    | cons x rest =>
      refine .inl ⟨rfl, x, rest, _, _, rfl, rfl, ⟨cells.2, ?_⟩, ?_⟩
      · rw [stop, Felt.add_assoc', ← ofNat'_add, List.length_cons, Nat.succ_mul, Nat.add_comm n]
      · rintro _ _ ⟨_, q, w, e, hw, rfl⟩
        simp only [List.cons.injEq, and_true] at e
        subst e
        rw [cells.1] at hw
        cases hw
        rfl
  · refine .inr ⟨rfl, ?_⟩
    have e := add_left_cancel' ((add_zero' a).trans (eq.trans stop))
    have e := congrArg Fin.val e
    rw [val_small small, val_small (by rw [PRIME_eq]; decide)] at e
    cases xs with
    | nil => rfl
    | cons x rest =>
      have : 0 < (x :: rest).length * n := Nat.mul_pos (by simp) pos
      omega

/-- **`array_get` returns the element at its index**, and takes the other
branch only past the end. -/
theorem Holds.get {rc i : Felt} {br : Nat} {outs : List Value} (h : Holds H n a b xs)
    (small : xs.length * n < 2 ^ 128) (index : i.val * n < 2 ^ 128) (pos : 0 < n)
    (rel : (arrayGet n).rel br [[rc], [a, b], [i]] outs) :
    (br = 0 ∧ ∃ hi : i.val < xs.length, ∃ rc' p, outs = [[rc'], [p]] ∧
      ∀ br' ws, (unbox n H).rel br' [[p]] ws → ws = [xs[i.val]]) ∨ (br = 1 ∧ xs.length ≤ i.val) := by
  have big : 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
  obtain ⟨_, _, _, _, e, rel⟩ := rel
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := e
  obtain ⟨cells, rfl⟩ := h
  rw [mul_offset, add_sub_self] at rel
  have vl := val_small (Nat.lt_trans small big)
  have vo := val_small (Nat.lt_trans index big)
  have iff := arrayGet_inRange_iff (Felt.ofNat' (xs.length * n)) (Felt.ofNat' (i.val * n))
    (by rw [vl]; exact small) (by rw [vo]; exact index)
  rw [vl, vo] at iff
  rcases rel with ⟨rfl, inside, rfl⟩ | ⟨rfl, outside, _⟩
  · have hi : i.val < xs.length := Nat.lt_of_mul_lt_mul_right (iff.mp inside)
    refine .inl ⟨rfl, hi, _, _, rfl, ?_⟩
    rintro _ _ ⟨_, q, w, e, hw, rfl⟩
    simp only [List.cons.injEq, and_true] at e
    subst e
    rw [cells.get hi] at hw
    cases hw
    rfl
  · refine .inr ⟨rfl, Nat.le_of_not_lt fun lt => ?_⟩
    exact not_both_small _ _ (sub_add_sub_add_one _ _)
      (iff.mpr (Nat.mul_lt_mul_of_pos_right lt pos)) outside

/-- **`array_pop_back` returns the last element and the rest**, and takes the
empty branch only on the empty list. -/
theorem Holds.popBack {br : Nat} {outs : List Value} (pos : 0 < n)
    (h : Holds H n a b xs) (small : xs.length * n < PRIME)
    (rel : (arrayPopBack n).rel br [[a, b]] outs) :
    (br = 0 ∧ ∃ x rest b' p, xs = rest ++ [x] ∧ outs = [[a, b'], [p]] ∧ Holds H n a b' rest ∧
      H.read p n = some x) ∨ (br = 1 ∧ xs = [] ∧ outs = [[a, b]]) := by
  obtain ⟨_, _, e, rel⟩ := rel
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨cells, stop⟩ := h
  rcases rel with ⟨rfl, ne, rfl⟩ | ⟨rfl, eq, rfl⟩
  · rcases List.eq_nil_or_concat xs with rfl | ⟨rest, x, rfl⟩
    · exact absurd (by simpa [add_zero'] using stop.symm) ne
    · rw [List.concat_eq_append] at *
      obtain ⟨front, last, -⟩ := Elems.append_iff.mp cells
      have back : b - Felt.ofNat' n = a + Felt.ofNat' (rest.length * n) := by
        rw [stop, List.length_append, Nat.add_mul, ofNat'_add]
        simp only [List.length_singleton, Nat.one_mul]
        grind
      exact .inl ⟨rfl, x, rest, _, _, rfl, rfl, ⟨front, back⟩, by rw [back]; exact last⟩
  · refine .inr ⟨rfl, ?_, rfl⟩
    have e := congrArg Fin.val (add_left_cancel' ((add_zero' a).trans (eq.trans stop)))
    rw [val_small small, val_small (by rw [PRIME_eq]; decide)] at e
    cases xs with
    | nil => rfl
    | cons x rest =>
      have : 0 < (x :: rest).length * n := Nat.mul_pos (by simp) pos
      omega

/-- The elements from `i` on, `k` of them. -/
theorem Elems.slice {i k : Nat} (h : Elems H n a xs) (fits : i + k ≤ xs.length) :
    Elems H n (a + Felt.ofNat' (i * n)) ((xs.drop i).take k) := by
  have cut : xs = xs.take i ++ ((xs.drop i).take k ++ (xs.drop i).drop k) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [cut] at h
  have mid := (Elems.append_iff.mp (Elems.append_iff.mp h).2).1
  rwa [List.length_take, Nat.min_eq_left (by omega)] at mid

/-- **`array_slice` returns the elements it names**, and takes the other branch
only if they are not all in the array. -/
theorem Holds.slice {rc i k : Felt} {br : Nat} {outs : List Value} (h : Holds H n a b xs)
    (small : xs.length * n < 2 ^ 128) (index : (i.val + k.val) * n < 2 ^ 128) (pos : 0 < n)
    (rel : (arraySlice n).rel br [[rc], [a, b], [i], [k]] outs) :
    (br = 0 ∧ i.val + k.val ≤ xs.length ∧ ∃ rc' a' b', outs = [[rc'], [a', b']] ∧
      Holds H n a' b' ((xs.drop i.val).take k.val)) ∨
    (br = 1 ∧ xs.length < i.val + k.val ∧ ∃ rc', outs = [[rc']]) := by
  have big : 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
  obtain ⟨_, _, _, _, _, e, rel⟩ := rel
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := e
  obtain ⟨cells, rfl⟩ := h
  have sum : (i + k).val = i.val + k.val := by
    rw [Felt.val_add]
    have := Nat.le_mul_of_pos_right (i.val + k.val) pos
    exact Nat.mod_eq_of_lt (by omega)
  simp only [mul_offset, add_sub_self, sum] at rel
  have vl := val_small (Nat.lt_trans small big)
  have vs := val_small (Nat.lt_trans index big)
  have iff := arraySlice_inRange_iff (Felt.ofNat' (xs.length * n)) (Felt.ofNat' ((i.val + k.val) * n))
    (by rw [vl]; exact small) (by rw [vs]; exact index)
  rw [vl, vs] at iff
  rcases rel with ⟨rfl, inside, rfl⟩ | ⟨rfl, outside, rfl⟩
  · have fits : i.val + k.val ≤ xs.length := Nat.le_of_mul_le_mul_right (iff.mp inside) pos
    refine .inl ⟨rfl, fits, _, _, _, rfl, cells.slice fits, ?_⟩
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega), Felt.add_assoc', ← ofNat'_add,
      Nat.add_mul]
  · refine .inr ⟨rfl, Nat.lt_of_not_le fun le => ?_, _, rfl⟩
    refine not_both_small _ _ ?_ outside (iff.mpr (Nat.mul_le_mul_right n le))
    have := sub_add_sub_add_one (Felt.ofNat' ((i.val + k.val) * n)) (Felt.ofNat' (xs.length * n))
    exact this

/-- **`array_len` returns the length** for elements of any positive width. -/
theorem Holds.length {br : Nat} {outs : List Value} (pos : 0 < n) (h : Holds H n a b xs)
    (small : xs.length * n < PRIME) (width : n < PRIME) (rel : (arrayLength n).rel br [[a, b]] outs) :
    br = 0 ∧ outs = [[Felt.ofNat' xs.length]] := by
  have want : (arrayLength n).rel 0 [[a, b]] [[Felt.ofNat' xs.length]] := by
    have e : b - a = Felt.ofNat' xs.length * Felt.ofNat' n := by
      rw [h.2, add_sub_self, mul_offset,
        val_small (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ pos) small)]
    unfold arrayLength
    split
    · next one => subst one; exact ⟨rfl, a, b, rfl, by rw [e, show Felt.ofNat' 1 = 1 by decide, Fin.mul_one]⟩
    · exact ⟨rfl, a, b, _, rfl, rfl, e.symm⟩
  have pre : (arrayLength n).pre [[a, b]] := by unfold arrayLength; split <;> exact ⟨a, b, rfl⟩
  exact arrayLength_det pos width _ _ _ _ _ pre rel want

/-- **`array_len` returns the length** of an array of one-cell elements. -/
theorem Holds.len {br : Nat} {outs : List Value} (h : Holds H 1 a b xs)
    (rel : arrayLen.rel br [[a, b]] outs) : outs = [[Felt.ofNat' xs.length]] := by
  obtain ⟨_, _, _, e, rfl⟩ := rel
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [h.2, add_sub_self, Nat.mul_one]

/-! ## The stores of `array_append` -/

/-- What the assertions of `array_append` say: each value is already in the
cell it is appended to. -/
theorem append_cells {mem : Memory} {ce : CellRef} {p : Felt} :
    ∀ {cells : List CellRef} {xs : Value} {ke : Nat} {s : Registers},
      ce.read mem s = some p → cells.mapM (CellRef.read mem s) = some xs →
      AssertsHold mem (arrayAppendCode ce ke cells) s → Heap.Cells mem (p.val + ke) xs
  | [], xs, _, _, _, hv, _ => by cases hv; exact trivial
  | c :: cs, xs, ke, s, hp, hv, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv
    obtain ⟨x, hx, xs, hxs, rfl⟩ := hv
    have shift : arrayAppendCode ce ke (c :: cs) =
        ⟨.assertEq c (.doubleDeref ce ke), false⟩ :: arrayAppendCode ce (ke + 1) cs := by
      simp only [arrayAppendCode, List.mapIdx_cons, Int.natCast_add, List.cons.injEq]
      refine ⟨by simp, ?_⟩
      congr 1
      funext i c
      simp only [Instr.mk.injEq, Body.assertEq.injEq, ResOperand.doubleDeref.injEq, true_and,
        and_true]
      omega
    rw [shift] at h
    obtain ⟨⟨y, hy, hr⟩, rest⟩ := h
    simp only [hx, Option.some.injEq] at hy
    subst hy
    simp only [ResOperand.eval, hp, Option.bind_some,
      addr_eq (show 0 ≤ (p.val : Int) + ke by omega)] at hr
    refine ⟨by simpa [show ((p.val : Int) + ke).toNat = p.val + ke by omega] using hr, ?_⟩
    have same : CellRef.read mem (s.afterAssert ⟨.assertEq c (.doubleDeref ce ke), false⟩) =
        CellRef.read mem s := funext fun d => CellRef.read_congr rfl rfl d
    rw [Nat.add_assoc]
    exact append_cells (by rw [same]; exact hp) (by rw [same]; exact hxs) rest

/-- The cells an `array_append` wrote, at the machine address of its store: the
code reads the end pointer `b` as the cell `ce` plus the static offset `k`. -/
theorem append_found {ins : List RefExpr} {c : Compiled} {mem : Memory} {s u : Registers} {steps : Nat}
    {v : Value} (built : arrayAppendImpl ins = some c)
    (set : c.Setting arrayAppend ins mem s [[a, b], v])
    (run : RunIn mem (InRange s.pc c.size) steps s u) (out : ¬InRange s.pc c.size u.pc) :
    ∃ es ee elem ce k p, ins = [[es, ee], elem] ∧ RefExpr.asBuffer [ee] = some (ce, k) ∧
      ce.read mem s = some p ∧ b.val = (p.val + k) % PRIME ∧ Heap.Cells mem (p.val + k) v ∧
      (v = [] ∨ k < 2 ^ 15) := by
  unfold arrayAppendImpl at built
  split at built
  case h_2 => cases built
  rename_i es ee elem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨⟨cs, ks⟩, -, ⟨ce, ke⟩, he, cells, hcells, built⟩ := built
  split at built
  case isFalse => cases built
  rename_i valid
  cases built
  obtain ⟨arr, rest, harr, hrest, e⟩ := evalRefs_cons.mp set.inputs
  simp only [List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨w, rest, hw, hrest, e⟩ := evalRefs_cons.mp hrest
  simp only [List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq] at harr
  obtain ⟨x, hx, _, ⟨y, hy, _, rfl, rfl⟩, rfl, rfl, _⟩ := harr
  have hb : RefExpr.eval mem s [ee] = some [b] := by simp [RefExpr.eval, hy]
  obtain ⟨p, hp, hv⟩ := RefExpr.eval_asBuffer he hb
  simp only [List.cons.injEq, and_true] at hv
  have size := arrayAppendCode_size ce ke cells
  obtain ⟨holds, -⟩ := run.asserts (arrayAppendCode_asserts ce ke cells) valid set.loaded
    (by intro j hj; simp only [Compiled.size, InRange]; omega) out
  have stored := append_cells hp (derefCells_read hcells hw) holds
  refine ⟨es, ee, elem, ce, ke, p, rfl, he, hp, ?_, stored, ?_⟩
  · rw [hv, Felt.val_add, Felt.ofInt_natCast, Felt.val_ofNat', Nat.add_mod_mod]
  · cases cells with
    | nil => exact .inl (List.length_eq_zero_iff.mp (derefCells_eval hcells hw))
    | cons d cells =>
      right
      simp only [arrayAppendCode, List.mapIdx_cons, List.all_cons, Bool.and_eq_true, Instr.valid,
        Instr.rawOffsets, ResOperand.desc, offsetOk, List.all_nil, decide_eq_true_eq] at valid
      omega

/-- **A run of `array_append` proves its element is stored**, at the end
pointer `b` of the array it was given. The memory is arbitrary. `room` says
that the machine address of the store does not wrap: `c` is the cell the code
reads the pointer from, and `k` its static offset. -/
theorem append_stores {ins : List RefExpr} {c : Compiled} {mem : Memory} {s u : Registers} {steps : Nat}
    {v : Value} (built : arrayAppendImpl ins = some c)
    (set : c.Setting arrayAppend ins mem s [[a, b], v])
    (run : RunIn mem (InRange s.pc c.size) steps s u) (out : ¬InRange s.pc c.size u.pc)
    (room : ∀ es ee elem ce k p, ins = [[es, ee], elem] → RefExpr.asBuffer [ee] = some (ce, k) →
      ce.read mem s = some p → p.val + k < PRIME) :
    Heap.read mem b v.length = some v := by
  obtain ⟨es, ee, elem, ce, k, p, shape, he, hp, value, stored, -⟩ := append_found built set run out
  unfold Heap.read
  rw [value, Nat.mod_eq_of_lt (room _ _ _ _ _ _ shape he hp)]
  exact stored.readFrom

/-- **Without freshness an append can only fail.** If the cells at the end
pointer hold another value, the code of `array_append` has no run through. -/
theorem append_stuck {ins : List RefExpr} {c : Compiled} {mem : Memory} {s u : Registers} {steps : Nat}
    {v w : Value} (built : arrayAppendImpl ins = some c)
    (set : c.Setting arrayAppend ins mem s [[a, b], v])
    (room : ∀ es ee elem ce k p, ins = [[es, ee], elem] → RefExpr.asBuffer [ee] = some (ce, k) →
      ce.read mem s = some p → p.val + k < PRIME)
    (held : Heap.read mem b v.length = some w) (ne : w ≠ v) :
    ¬(RunIn mem (InRange s.pc c.size) steps s u ∧ ¬InRange s.pc c.size u.pc) := by
  rintro ⟨run, out⟩
  have := append_stores built set run out room
  rw [held] at this
  exact ne (Option.some.inj this)

/-! ## Dictionaries and the segment arena -/

namespace Arena

/-- The check of the executable wrapper after `main`: consecutive arena
entries satisfy `start (i+1) = stop i + 1`
(`validate_segment_arena`, cairo-lang-runnable-utils 2.22.0). -/
def Chained (start stop : Nat → Nat) (count : Nat) : Prop :=
  ∀ i, i + 1 < count → start (i + 1) = stop i + 1

variable {start stop slot : Nat → Nat} {count : Nat}

theorem Chained.lt (h : Chained start stop count) (fwd : ∀ i, i < count → start i ≤ stop i) :
    ∀ {j i : Nat}, i < j → j < count → stop i < start j
  | j + 1, i, lt, hj => by
    have here := h j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | rfl
    · have := h.lt fwd less (Nat.lt_of_succ_lt hj)
      have := fwd j (Nat.lt_of_succ_lt hj)
      omega
    · omega

/-- **The wrapper's check ties each dictionary to its own start.** The prover
picks the arena slot in which dictionary `d` is finalized. Every slot is used
once (`once`), a squash reads forward from the slot's start (`fwd`), and a
dictionary's pointer only advances from its own start (`own`). If the arena
is chained, each dictionary was finalized in its own slot. -/
theorem Chained.own (h : Chained start stop count) (fwd : ∀ i, i < count → start i ≤ stop i)
    (range : ∀ d, d < count → slot d < count)
    (once : ∀ d e, d < count → e < count → slot d = slot e → d = e)
    (own : ∀ d, d < count → start d ≤ stop (slot d)) : ∀ d, d < count → slot d = d := by
  have up : ∀ d, d < count → d ≤ slot d := fun d hd => Nat.le_of_not_lt fun lt =>
    absurd (h.lt fwd lt hd) (Nat.not_lt.mpr (own d hd))
  have down : ∀ k d, d < count → count - d ≤ k → slot d = d := by
    intro k
    induction k with
    | zero => intro d hd le; omega
    | succ k ih =>
      intro d hd le
      rcases Nat.lt_or_eq_of_le (up d hd) with lt | eq
      · have same := ih (slot d) (range d hd) (by omega)
        have := once _ _ (range d hd) hd same
        omega
      · exact eq.symm
  exact fun d hd => down count d hd (Nat.sub_le _ _)

/-- In a chained arena an end pointer names one slot: whichever slot index the
squash stored at `rc`, if that slot ends at the pointer of dictionary `d`, it is
slot `d`. This is the link the squash theorem takes as a premise
(`Squash.Registered`), for the dictionary's own start. -/
theorem Chained.registered {H : Heap} {rc arena last first info count closed index : Felt}
    (hi : H (arena.val-3) = some info) (hn : H (arena.val-2) = some count)
    (hc : H (arena.val-1) = some closed) (bi : info.val < 2^64) (bn : count.val < 2^64)
    (lt : closed.val < count.val)
    (hx : H rc.val = some index) (bx : index.val < count.val)
    (ends : H (info.val + index.val*3 + 1) = some last)
    (slots : ∀ i, i < count.val → ∃ s e : Felt, H (info.val + i*3) = some s ∧
      H (info.val + i*3 + 1) = some e ∧ s.val = start i ∧ e.val = stop i)
    (h : Chained start stop count.val) (fwd : ∀ i, i < count.val → start i ≤ stop i)
    {d : Nat} (hd : d < count.val) (sd : first.val = start d) (ed : last.val = stop d) :
    Squash.Registered H rc arena last first := by
  have own : ∀ i, i < count.val → H (info.val + i*3 + 1) = some last → H (info.val + i*3) = some first := by
    intro i hi found
    obtain ⟨s, e, hs, he, vs, ve⟩ := slots i hi
    rw [found] at he
    cases he
    have : i = d := by
      rcases Nat.lt_trichotomy i d with l | e | g
      · have := h.lt fwd l hd; have := fwd d hd; omega
      · exact e
      · have := h.lt fwd g hi; have := fwd i hi; omega
    subst this
    rw [hs, show s = first from Fin.ext (vs.trans sd.symm)]
  refine ⟨info, count, closed, index, hi, hn, hc, bi, bn, lt, hx, own _ bx ends, fun i x hi found hs => ?_⟩
  rw [own i hi found] at hs
  exact .inl (Option.some.inj hs).symm

end Arena

end HairyCairoSpec.Refine.WriteOnce
