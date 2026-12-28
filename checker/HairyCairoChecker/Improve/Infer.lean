import HairyCairoChecker.Improve.JoinCases
import HairyCairoChecker.Improve.Typing

/-! # The types of the results of an operation

`infer` gives the types of the results of a raw operation from the types of its operands, and
`infer_sound` says that every step that raw Sierra allows has such results. The types speak of what
pointers lead to (`Ty.Good`), so an array still leads to values of its type after an append. `Ready` says
when the types of the operands imply the precondition of that step.

An operation without a rule has no answer. Then its results stay a premise of the claim that uses this file.
-/

namespace HairyCairoChecker.Improve

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (Heap RunContext ExecSem LibfuncSem SystemCall asInt)
open HairyCairoSpec.Trust (AirFns)

local notation "Value" => HairyCairoSpec.Sierra.Value

namespace Infer

/-- **The builtin for the curve gives points of the curve**, if it gets two of them. The builtin fails where
a sum has no such point, so a function that says what its records hold can have this property. -/
def Curved (F : AirFns) : Prop := ∀ u v x y k : Felt, Sierra.Curve.On u v → Sierra.Curve.On x y →
  ∃ a b, F.ecOp [u, v, x, y, k] = [a, b] ∧ Sierra.Curve.On a b

/-! ## Numbers -/

variable {R : RunContext}

/-- Memory has a cell at every address, and addresses are field elements. -/
structure Whole (R : RunContext) : Prop where
  /-- Every address has a cell. -/
  total : ∀ a, (R.heap a).isSome
  /-- Two addresses that agree in the field name one cell. -/
  field : FieldMemory R.heap

/-- A product lies between the products of the ends. -/
private theorem line {l h x : Int} (y : Int) (a : l ≤ x) (b : x ≤ h) :
    min (l * y) (h * y) ≤ x * y ∧ x * y ≤ max (l * y) (h * y) := by
  rcases Int.le_total 0 y with p | n
  · have := Int.mul_le_mul_of_nonneg_right a p
    have := Int.mul_le_mul_of_nonneg_right b p
    omega
  · have := Int.mul_le_mul_of_nonpos_right a n
    have := Int.mul_le_mul_of_nonpos_right b n
    omega

theorem times_sound {a b : Int × Int} {x y : Int} (l₁ : a.1 ≤ x) (h₁ : x ≤ a.2) (l₂ : b.1 ≤ y) (h₂ : y ≤ b.2) :
    (times a b).1 ≤ x * y ∧ x * y ≤ (times a b).2 := by
  have main := line y l₁ h₁
  have left := line a.1 l₂ h₂
  have right := line a.2 l₂ h₂
  simp only [Int.mul_comm b.1, Int.mul_comm b.2, Int.mul_comm y] at left right
  simp only [times]
  omega

theorem arith_sound {op : Refine.CellOp} {a b : Ty} {x y : Felt} (ga : a.Good R [x]) (gb : b.Good R [y]) :
    (arith op a b).Good R [op.fn x y] := by
  unfold arith
  split
  · rename_i r s er es
    obtain ⟨u, l₁, h₁, e₁⟩ := range_sound er ga
    obtain ⟨v, l₂, h₂, e₂⟩ := range_sound es gb
    cases e₁; cases e₂
    cases op
    · exact ⟨u + v, by omega, by omega, by rw [TypedFlow.ofInt_add]; rfl⟩
    · exact ⟨u - v, by omega, by omega, by rw [TypedFlow.ofInt_sub]; rfl⟩
    · have := times_sound l₁ h₁ l₂ h₂
      exact ⟨u * v, this.1, this.2, by rw [TypedFlow.ofInt_mul]; rfl⟩
    · exact rfl
  · exact rfl

theorem quotient_sound {a b : Ty} {N D : Nat} {x y q r : Felt} (ga : a.Good R [x]) (gb : b.Good R [y])
    (lx : x.val < N) (ly : y.val < D) (pos : 0 < y.val) (hq : q.val = x.val / y.val) (hr : r.val = x.val % y.val) :
    Ty.Goods R (quotient a b N D) [[q], [r]] := by
  have plain : Ty.Goods R [below N, below D] [[q], [r]] :=
    ⟨good_nat (by rw [hq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lx),
      good_nat (by rw [hr]; exact Nat.lt_trans (Nat.mod_lt _ pos) ly), trivial⟩
  unfold quotient
  split
  · rename_i s t es et
    split
    · rename_i lim
      obtain ⟨u, l₁, h₁, e₁⟩ := range_sound es ga
      obtain ⟨v, l₂, h₂, e₂⟩ := range_sound et gb
      cases e₁; cases e₂
      obtain ⟨s₁, s₂⟩ := s
      obtain ⟨t₁, t₂⟩ := t
      dsimp only at lim l₁ h₁ l₂ h₂ ⊢
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)] at hq hr
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)] at hq hr pos
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u by omega)
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v by omega)
      obtain ⟨m₁, rfl⟩ := Int.eq_ofNat_of_zero_le lim.1
      obtain ⟨m₂, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s₂ by omega)
      obtain ⟨n₁, rfl⟩ := Int.eq_ofNat_of_zero_le lim.2.2.1
      obtain ⟨n₂, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t₂ by omega)
      simp only [Int.toNat_natCast] at hq hr pos
      refine ⟨good_between ?_ ?_, good_between (by omega) ?_, trivial⟩
      · rw [hq, show max (n₂ : Int) 1 = ((max n₂ 1 : Nat) : Int) by omega, ← Int.natCast_ediv]
        exact Int.ofNat_le.mpr (Nat.div_le_div (by omega) (by omega) (by omega))
      · rw [hq, show max (n₁ : Int) 1 = ((max n₁ 1 : Nat) : Int) by omega, ← Int.natCast_ediv]
        exact Int.ofNat_le.mpr (Nat.div_le_div (by omega) (by omega) (by omega))
      · have := Nat.mod_lt m pos
        omega
    · exact plain
  · exact plain

theorem without_sound {t : Ty} {c : Int} {x : Felt} (good : t.Good R [x]) (ne : x ≠ Felt.ofInt c) :
    (without t c).Good R [x] := by
  unfold without
  split
  · rename_i lo hi eq
    obtain ⟨z, a, b, e⟩ := range_sound eq good
    cases e
    have : z ≠ c := fun h => ne (by rw [h])
    exact ⟨z, by split <;> omega, by split <;> omega, rfl⟩
  · exact good

theorem root_sound {t : Ty} {x r : Felt} (good : t.Good R [x]) (small : x.val < 2 ^ 128) (sq : r.val * r.val ≤ x.val) :
    (root t).Good R [r] := by
  refine good_nat ?_
  have key : ∀ m : Nat, x.val < 2 ^ (2 * m) → r.val < 2 ^ m := by
    intro m lt
    refine Nat.lt_of_not_le fun big => ?_
    have := Nat.mul_le_mul big big
    rw [← Nat.pow_add, ← Nat.two_mul] at this
    omega
  cases h : [4, 8, 16, 32].find? fun m => under t (2 ^ (2 * m)) with
  | none => exact key 64 small
  | some m =>
    have := List.find?_some h
    exact key m (under_sound (by simpa using this) good)

/-! ## Pointers -/

/-- Cells at a pointer are unique. -/
theorem at_unique {H : Heap} : ∀ {a : Felt} {v w : Value}, At H a v → At H a w → v.length = w.length → v = w
  | _, [], [], _, _, _ => rfl
  | _, x :: v, y :: w, h, k, len => by
    have := h.1.symm.trans k.1
    cases this
    rw [at_unique h.2 k.2 (by simpa using len)]

/-- What `unbox` reads is what the box leads to. -/
theorem unbox_sound (whole : Whole R) {t : Ty} {p : Felt} {v : Value} (good : (Ty.box t).Good R [p])
    (read : R.heap.read p t.size = some v) : t.Good R v := by
  obtain ⟨_, w, e, cells, good⟩ := good
  cases e
  obtain ⟨len, here⟩ := (read_iff whole.field).mp read
  rw [at_unique here cells (len.trans good.length.symm)]
  exact good

theorem box_sound (whole : Whole R) {t : Ty} {p : Felt} {v : Value} {n : Nat} (good : t.Good R v)
    (read : R.heap.read p n = some v) : (Ty.box t).Good R [p] :=
  ⟨p, v, rfl, ((read_iff whole.field).mp read).2, good⟩

/-- An array without its first element, and the box of that element. -/
theorem front_sound {t : Ty} {a b : Felt} (good : (Ty.array t).Good R [a, b]) (ne : a ≠ b) :
    (Ty.array t).Good R [a + Felt.ofNat' t.size, b] ∧ (Ty.box t).Good R [a] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  match k with
  | 0 => exact (ne (by rw [Nat.zero_mul, Felt.add_ofNat'_zero])).elim
  | k + 1 =>
    refine ⟨⟨_, k, by rw [Felt.add_offset, Nat.succ_mul, Nat.add_comm], fun j lt => ?_⟩, ?_⟩
    · obtain ⟨w, cells, good⟩ := items (j + 1) (by omega)
      exact ⟨w, by rw [Felt.add_offset]; rw [Nat.succ_mul, Nat.add_comm] at cells; exact cells, good⟩
    · obtain ⟨w, cells, good⟩ := items 0 (by omega)
      rw [Nat.zero_mul, Felt.add_ofNat'_zero] at cells
      exact ⟨a, w, rfl, cells, good⟩

/-- An array without its last element, and the box of that element. -/
theorem back_sound {t : Ty} {a b : Felt} (good : (Ty.array t).Good R [a, b]) (ne : a ≠ b) :
    (Ty.array t).Good R [a, b - Felt.ofNat' t.size] ∧ (Ty.box t).Good R [b - Felt.ofNat' t.size] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  match k with
  | 0 => exact (ne (by rw [Nat.zero_mul, Felt.add_ofNat'_zero])).elim
  | k + 1 =>
    have same : a + Felt.ofNat' ((k + 1) * t.size) - Felt.ofNat' t.size = a + Felt.ofNat' (k * t.size) := by
      rw [Nat.succ_mul, ← Felt.add_offset, Felt.add_sub_right]
    rw [same]
    refine ⟨⟨a, k, rfl, fun j lt => items j (by omega)⟩, ?_⟩
    obtain ⟨w, cells, good⟩ := items k (by omega)
    exact ⟨_, w, rfl, cells, good⟩

/-- An array with one more element. -/
theorem append_sound (whole : Whole R) {s t : Ty} {a b : Felt} {v : Value} (good : (Ty.array t).Good R [a, b])
    (item : s.Good R v) (size : s.size = t.size) (le : s.le t = true) (stored : Stored R.heap b v) :
    (Ty.array t).Good R [a, b + Felt.ofNat' v.length] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  refine ⟨a, k + 1, by rw [Felt.add_offset, item.length, size, Nat.succ_mul], fun j lt => ?_⟩
  by_cases old : j < k
  · exact items j old
  · cases (show j = k by omega)
    exact ⟨v, At.of_stored whole.field stored, Ty.le_sound whole.total le item⟩

/-- An index that passes the check of `array_get` is smaller than the number of elements. -/
private theorem index_lt {k i n : Nat} {a : Felt} (small : i * n < 2 ^ 127)
    (h : (a + Felt.ofNat' (k * n) - a - (Felt.ofNat' (i * n) + 1)).val < 2 ^ 128) : i < k := by
  refine Nat.lt_of_not_le fun le => ?_
  have := Nat.mul_le_mul_right n le
  rw [Felt.add_sub_left] at h
  have one : (1 : Felt).val = 1 := by decide
  simp only [Felt.val_sub, Felt.val_add, Felt.val_ofNat', one, PRIME_eq] at h
  omega

private theorem stop_le {k i n : Nat} {a : Felt} (small : i * n < 2 ^ 127)
    (h : (a + Felt.ofNat' (k * n) - a - Felt.ofNat' (i * n)).val < 2 ^ 128) : i * n ≤ k * n := by
  refine Nat.le_of_not_lt fun lt => ?_
  rw [Felt.add_sub_left] at h
  simp only [Felt.val_sub, Felt.val_ofNat', PRIME_eq] at h
  omega

private theorem narrow {i n : Nat} (li : i < 2 ^ 33) (ln : n < 2 ^ 64) : i * n < 2 ^ 127 := by
  have := Nat.mul_le_mul (Nat.le_of_lt li) (Nat.le_of_lt ln)
  omega

theorem get_sound {t : Ty} {a b i : Felt} (good : (Ty.array t).Good R [a, b]) (li : i.val < 2 ^ 32)
    (ln : t.size < 2 ^ 64) (h : (b - a - (i * Felt.ofNat' t.size + 1)).val < 2 ^ 128) :
    (Ty.box t).Good R [a + i * Felt.ofNat' t.size] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  rw [Felt.mul_ofNat'] at h ⊢
  obtain ⟨w, cells, good⟩ := items i.val (index_lt (narrow (by omega) ln) h)
  exact ⟨_, w, rfl, cells, good⟩

theorem slice_sound {t : Ty} {a b i l : Felt} (good : (Ty.array t).Good R [a, b]) (li : i.val < 2 ^ 32)
    (ll : l.val < 2 ^ 32) (ln : t.size < 2 ^ 64) (pos : 0 < t.size) (h : (b - a - (i + l) * Felt.ofNat' t.size).val < 2 ^ 128) :
    (Ty.array t).Good R [a + i * Felt.ofNat' t.size, a + (i + l) * Felt.ofNat' t.size] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  have sum : (i + l).val = i.val + l.val := by
    have big : 2 ^ 33 < PRIME := by rw [PRIME_eq]; decide
    rw [Felt.val_add, Nat.mod_eq_of_lt (by omega)]
  rw [Felt.mul_ofNat', sum] at h
  rw [Felt.mul_ofNat', Felt.mul_ofNat', sum]
  have le := Nat.le_of_mul_le_mul_right (stop_le (narrow (by omega) ln) h) pos
  refine ⟨_, l.val, by rw [Felt.add_offset, Nat.add_mul], fun j lt => ?_⟩
  obtain ⟨w, cells, good⟩ := items (i.val + j) (by omega)
  exact ⟨w, by rw [Felt.add_offset, ← Nat.add_mul]; exact cells, good⟩

/-! ## Enums and structs -/

private theorem selector_inj {n i j : Nat} (h : apart n = true) (li : i < n) (lj : j < n)
    (e : Shape.selector n i = Shape.selector n j) : i = j := by
  simp only [apart, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [← h i li, ← h j lj, e]

/-- A match gives the payload of its branch. -/
theorem variants_sound {t : Ty} {sizes : List Nat} {tss : List (List Ty)} {b : Nat} {inner : Value}
    (h : variants t sizes = some tss) (good : t.Good R (Shape.selector sizes.length b :: inner)) (lt : b < sizes.length) :
    ∃ s, tss[b]? = some [s] ∧ s.Good R (inner.drop (inner.length - sizes.getD b 0)) := by
  unfold variants at h
  split at h
  · rename_i ts
    split at h
    · rename_i ok
      obtain ⟨rfl, ap⟩ := ok
      cases h
      simp only [List.length_map] at good lt ⊢
      obtain ⟨k, pad, w, e, len, payload⟩ := good
      obtain ⟨sel, rfl⟩ := List.cons.inj e
      obtain ⟨s, look, fine⟩ := Ty.goodAt_iff.mp payload
      have lk := (List.getElem?_eq_some_iff.mp look).1
      cases selector_inj ap lt lk sel
      refine ⟨s, by simp [look], ?_⟩
      have : (ts.map Ty.size).getD b 0 = w.length := by
        rw [fine.length]; simp [List.getD, look]
      rw [this, List.length_append, Nat.add_sub_cancel, List.drop_left]
      exact fine
    · cases h
  · cases h

theorem flatten_sound : ∀ {ts : List Ty} {vs : List Value}, Ty.Goods R ts vs → Ty.GoodAll R ts vs.flatten
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => ⟨_, _, rfl, h.1, flatten_sound h.2⟩

theorem split_sound : ∀ {ts : List Ty} {v : Value}, Ty.GoodAll R ts v →
    Ty.Goods R ts (Sierra.splitBy (ts.map Ty.size) v)
  | [], _, _ => trivial
  | t :: ts, _, ⟨a, b, e, x, y⟩ => by
    subst e
    simp only [List.map_cons, Sierra.splitBy, ← x.length, List.take_left, List.drop_left]
    exact ⟨x, split_sound y⟩

theorem any_sound : ∀ {ns : List Nat} {vs : List Value}, vs.map List.length = ns → Ty.Goods R (ns.map .any) vs
  | [], [], _ => trivial
  | n :: ns, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, any_sound h.2⟩

private theorem split_sizes : ∀ {ns : List Nat} {v : Value}, v.length = ns.sum →
    (Sierra.splitBy ns v).map List.length = ns
  | [], _, _ => rfl
  | n :: ns, v, h => by
    simp only [List.sum_cons] at h
    simp only [Sierra.splitBy, List.map_cons, List.length_take, split_sizes (ns := ns) (v := v.drop n)
      (by rw [List.length_drop]; omega)]
    congr 1; omega

theorem truth_sound (x : Bool) : truth.Good R [Sierra.bit x] := by
  cases x <;> exact Ty.holds_sound (by decide)

theorem product_sound {a b hi lo : Felt} (la : a.val < 2 ^ 128) (lb : b.val < 2 ^ 128) :
    product.Good R [a, b, hi, lo] :=
  ⟨[a], _, rfl, good_nat la, [b], _, rfl, good_nat lb, [hi], _, rfl, rfl, [lo], _, rfl, rfl, rfl⟩

theorem pair_sound {a b : Felt} (la : a.val < 2 ^ 128) (lb : b.val < 2 ^ 128) :
    (Ty.struct [limb, limb]).Good R [a, b] :=
  ⟨[a], _, rfl, good_nat la, [b], _, rfl, good_nat lb, rfl⟩

theorem kept_sound {a t : Ty} {v : Value} (good : a.Good R v) (h : t.Good R v) : (kept a t).Good R v := by
  unfold kept
  split
  · exact ⟨h, good.2⟩
  · exact h

/-- The members of a tuple in memory are the elements of an array. -/
theorem members_sound (total : ∀ a, (R.heap a).isSome) {t : Ty} : ∀ {ts : List Ty} {a : Felt} {v : Value},
    uniform t ts = true → At R.heap a v → Ty.GoodAll R ts v →
    ∀ j < ts.length, ∃ w, At R.heap (a + Felt.ofNat' (j * t.size)) w ∧ t.Good R w
  | [], _, _, _, _, _ => fun j lt => (Nat.not_lt_zero j lt).elim
  | s :: ts, a, _, all, cells, good => by
    obtain ⟨v, w, rfl, g, gs⟩ := good
    simp only [uniform, List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
    obtain ⟨here, rest⟩ := At.append.mp cells
    rw [g.length, all.1.1] at rest
    intro j lt
    match j with
    | 0 => exact ⟨v, by rw [Nat.zero_mul, Felt.add_ofNat'_zero]; exact here, Ty.le_sound total all.1.2 g⟩
    | j + 1 =>
      obtain ⟨u, c, good⟩ := members_sound total all.2 rest gs j (Nat.lt_of_succ_lt_succ lt)
      exact ⟨u, by rw [Nat.succ_mul, Nat.add_comm, ← Felt.add_offset]; exact c, good⟩

/-- The first elements of an array are a tuple in memory. -/
theorem elements_sound {t : Ty} : ∀ (m : Nat) {a : Felt},
    (∀ j < m, ∃ w, At R.heap (a + Felt.ofNat' (j * t.size)) w ∧ t.Good R w) →
    ∃ w, At R.heap a w ∧ Ty.GoodAll R (.replicate m t) w
  | 0, _, _ => ⟨[], trivial, rfl⟩
  | m + 1, a, items => by
    obtain ⟨v, here, g⟩ := items 0 (by omega)
    rw [Nat.zero_mul, Felt.add_ofNat'_zero] at here
    obtain ⟨w, rest, gs⟩ := elements_sound m (a := a + Felt.ofNat' t.size) fun j lt => by
      obtain ⟨u, cells, good⟩ := items (j + 1) (by omega)
      exact ⟨u, by rw [Felt.add_offset]; rw [Nat.succ_mul, Nat.add_comm] at cells; exact cells, good⟩
    exact ⟨v ++ w, At.append.mpr ⟨here, by rw [g.length]; exact rest⟩, v, w, rfl, g, gs⟩

/-- An array with the length of the tuple has all members of the tuple. A longer array has them too. -/
theorem tuple_sound {t : Ty} {a b : Felt} {n : Nat} (good : (Ty.array t).Good R [a, b]) (whole : n = n / t.size * t.size)
    (small : n < 2 ^ 64) (len : b - a = Felt.ofNat' n) :
    (Ty.box (.struct (.replicate (n / t.size) t))).Good R [a] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  rw [Felt.add_sub_left] at len
  have enough : n / t.size ≤ k := by
    refine Nat.le_of_not_lt fun lt => ?_
    have less := Nat.mul_le_mul_right t.size (Nat.succ_le_of_lt lt)
    have pos : 0 < t.size := Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.div_zero] at lt; omega
    rw [Nat.succ_mul, ← whole] at less
    have same := congrArg Fin.val len
    have big : 2 ^ 64 < PRIME := by rw [PRIME_eq]; decide
    simp only [Felt.val_ofNat'] at same
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at same
    omega
  obtain ⟨w, cells, all⟩ := elements_sound (n / t.size) fun j lt => items j (by omega)
  exact ⟨a, w, rfl, cells, all⟩

/-! ## Soundness -/

private theorem at_zero {ts : List Ty} {tss : List (List Ty)} {outs : List Value} (h : Ty.Goods R ts outs) :
    ∃ us, (ts :: tss)[0]? = some us ∧ Ty.Goods R us outs := ⟨ts, rfl, h⟩

private theorem at_one {s ts : List Ty} {tss : List (List Ty)} {outs : List Value} (h : Ty.Goods R ts outs) :
    ∃ us, (s :: ts :: tss)[1]? = some us ∧ Ty.Goods R us outs := ⟨ts, rfl, h⟩

private theorem at_two {r s ts : List Ty} {tss : List (List Ty)} {outs : List Value} (h : Ty.Goods R ts outs) :
    ∃ us, (r :: s :: ts :: tss)[2]? = some us ∧ Ty.Goods R us outs := ⟨ts, rfl, h⟩

/-- A match of `variants` whose selector and payload are known. -/
private theorem matched {t : Ty} {sizes : List Nat} {tss : List (List Ty)} {b n : Nat} {inner : Value}
    {outs : List Value} (h : variants t sizes = some tss) (good : Ty.Goods R [t] [Shape.selector sizes.length b :: inner])
    (lt : b < sizes.length) (len : inner.length = n) (e : outs = [inner.drop (n - sizes.getD b 0)]) :
    ∃ ts, tss[b]? = some ts ∧ Ty.Goods R ts outs := by
  obtain ⟨s, look, fine⟩ := variants_sound h good.1 lt
  subst e len
  exact ⟨[s], look, fine, trivial⟩

private theorem withdraw_sound {k : Nat} {b : Nat} {ins outs : List Value} (pre : (Sierra.withdrawGas k).pre ins)
    (rel : (Sierra.withdrawGas k).rel b ins outs) :
    ∃ us, [[cell, limb], [cell, limb]][b]? = some us ∧ Ty.Goods R us outs := by
  obtain ⟨_, _, e, small⟩ := pre
  obtain ⟨_, g, r, rfl, rfl, ⟨rfl, le, eq⟩ | ⟨rfl, lt, rfl⟩⟩ := rel <;> cases e
  · exact at_zero ⟨rfl, good_nat (by omega), trivial⟩
  · exact at_one ⟨rfl, good_nat small, trivial⟩

private theorem nonzero_two {a : Ty} {b : Nat} {ins outs : List Value} (good : Ty.Goods R [a] ins)
    (two : ∃ x y, ins = [[x, y]])
    (rel : (b = 0 ∧ ins = [[0, 0]] ∧ outs = []) ∨ (b = 1 ∧ ins ≠ [[0, 0]] ∧ outs = ins)) :
    ∃ us, [[], [Ty.nonzero a]][b]? = some us ∧ Ty.Goods R us outs := by
  obtain ⟨x, y, rfl⟩ := two
  rcases rel with ⟨rfl, -, rfl⟩ | ⟨rfl, ne, rfl⟩
  · exact at_zero trivial
  · refine at_one ⟨⟨good.1, ?_⟩, trivial⟩
    by_cases zero : x = 0
    · subst zero
      exact ⟨y, by simp, fun h => ne (by rw [h])⟩
    · exact ⟨x, by simp, zero⟩

private theorem divided {a b c' : Ty} {N D : Nat} {p x y q r : Felt}
    (good : Ty.Goods R [c', a, b] [[p], [x], [y]]) (lx : x.val < N) (ly : y.val < D) (pos : 0 < y.val)
    (hq : q.val = x.val / y.val) (hr : r.val = x.val % y.val) (c : Felt) :
    ∃ us, [cell :: quotient a b N D][0]? = some us ∧ Ty.Goods R us [[c], [q], [r]] :=
  at_zero ⟨rfl, quotient_sound good.2.1 good.2.2.1 lx ly pos hq hr⟩

open HairyCairoChecker.Gas.Pointers in
/-- The results of an operation with a rule in `inferRare` have the types that it gives. -/
theorem inferRare_sound {i : Impl} {ss : List Ty} {tss : List (List Ty)} {F : AirFns} {b : Nat}
    {ins outs : List Value} (h : inferRare i ss = some tss) (good : Ty.Goods R ss ins)
    (pre : ((strictSem i) R).pre ins) (rel : ((strictSem i) R).rel b ins outs)
    (post : V1.Provenance.Post i F R.heap b ins outs) :
    ∃ ts, tss[b]? = some ts ∧ Ty.Goods R ts outs := by
  unfold inferRare at h
  split at h
  · cases h; obtain ⟨rfl, _, _, _, -, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, _, _, -, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, _, _, -, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, _, _, -, rfl⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h
    obtain ⟨xs, ys, _, _, -, lx, ly, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
    · exact at_zero ⟨(by rw [List.length_append]; omega : (xs ++ ys).length = _), trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h
    obtain ⟨p, x, rfl, small⟩ := pre
    have contract : Sierra.ByteReverseContract R.heap p := fun i lt => by
      have := post .bitwise 0 (by simp [V1.Provenance.needs]) p rfl i (by simpa [V1.Provenance.step] using lt)
      rw [Nat.mul_comm] at this
      exact this
    obtain ⟨rfl, v, rfl, lt, -⟩ := Sierra.byteReverse_result small contract rel
    exact at_zero ⟨rfl, good_nat lt, trivial⟩
  · split at h
    · rename_i c
      cases h
      obtain ⟨a, b, rfl, ⟨rfl, len, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
      · exact at_zero ⟨tuple_sound good.1 c.1 c.2 len, trivial⟩
      · exact at_one trivial
    · cases h
  · cases h
    obtain ⟨v, rfl, -, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
    · exact at_zero good
    · exact at_one trivial
  · cases h; obtain ⟨rfl, _, -, rfl⟩ := rel; exact at_zero ⟨rfl, rfl, trivial⟩
  · cases h
    obtain ⟨_, _, _, -, -, -, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
    · exact at_zero ⟨rfl, trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, -, _, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h

open HairyCairoChecker.Gas.Pointers in
set_option maxHeartbeats 1000000 in
/-- **The results of every step that raw Sierra allows have the types that `infer` gives.** -/
theorem infer_sound {stored : Bool} {i : Impl} {ss : List Ty} {tss : List (List Ty)} {F : AirFns} {b : Nat}
    {ins outs : List Value} (whole : Whole R) (h : infer stored i ss = some tss) (good : Ty.Goods R ss ins)
    (pre : ((strictSem i) R).pre ins) (rel : ((strictSem i) R).rel b ins outs)
    (append : stored = true → AppendStored R.heap ins) (post : V1.Provenance.Post i F R.heap b ins outs)
    (curved : Curved F) :
    ∃ ts, tss[b]? = some ts ∧ Ty.Goods R ts outs := by
  unfold infer at h
  split at h
  -- moves
  · cases h; obtain ⟨rfl, v, rfl, rfl⟩ := rel; exact at_zero good
  · cases h; obtain ⟨rfl, v, rfl, rfl⟩ := rel; exact at_zero good
  · cases h; obtain ⟨rfl, u, v, rfl, rfl⟩ := rel; exact at_zero good.2
  · cases h; obtain ⟨rfl, -, rfl⟩ := rel; exact at_zero trivial
  · cases h; obtain ⟨rfl, v, rfl, rfl⟩ := rel; exact at_zero ⟨good.1, good⟩
  iterate 3
    · cases h; obtain ⟨rfl, -, rfl⟩ := rel; exact at_zero trivial
  · cases h; obtain ⟨rfl, rfl⟩ := rel; exact at_zero good
  · cases h; obtain ⟨rfl, rfl⟩ := rel; exact at_zero good
  -- structs and constants
  · cases h; obtain ⟨rfl, rfl⟩ := rel; exact at_zero ⟨flatten_sound good, trivial⟩
  · cases h
    obtain ⟨_, e, len⟩ := pre
    obtain ⟨rfl, v, rfl, rfl⟩ := rel
    cases e
    have plain := any_sound (R := R) (split_sizes len)
    refine at_zero ?_
    split
    · split
      · rename_i eq; subst eq; exact split_sound good.1
      · exact plain
    · exact plain
  · cases h; obtain ⟨rfl, v, rfl, rfl⟩ := rel; exact at_zero ⟨⟨v, rfl, good.1⟩, trivial⟩
  · cases h; obtain ⟨rfl, -, rfl⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, -, rfl⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, -, v, rfl, len⟩ := rel; exact at_zero ⟨len, trivial⟩
  -- gas
  · cases h; obtain ⟨rfl, g, rfl, rfl⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, g, rfl, rfl⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, g, rfl, rfl⟩ := rel; exact at_zero ⟨good.1, rfl, trivial⟩
  · cases h; exact withdraw_sound pre rel
  · cases h; exact withdraw_sound pre.1 rel
  · cases h
    obtain ⟨_, _, _, e, small, -⟩ := pre
    obtain ⟨_, _, _, rfl, rel⟩ := rel
    cases e
    exact withdraw_sound ⟨_, _, rfl, small⟩ rel
  · cases h; obtain ⟨rfl, -, rfl⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  -- arrays and boxes
  · cases h; obtain ⟨rfl, -, p, rfl⟩ := rel; exact at_zero ⟨⟨p, rfl⟩, trivial⟩
  · split at h
    · rename_i c
      cases h
      obtain ⟨rfl, a, e, v, rfl, rfl⟩ := rel
      exact at_zero ⟨append_sound whole good.1 good.2.1 c.2.1 c.2.2 (append c.1 _ _ _ rfl), trivial⟩
    · cases h
  · split at h
    · rename_i c
      subst c
      cases h
      obtain ⟨a, e, rfl, ⟨rfl, ne, rfl⟩ | ⟨rfl, same, rfl⟩⟩ := rel
      · have := front_sound good.1 ne; exact at_zero ⟨this.1, this.2, trivial⟩
      · refine at_one ?_
        split <;> first | exact trivial | exact good
    · cases h
  · split at h
    · rename_i c
      subst c
      cases h
      obtain ⟨a, e, rfl, ⟨rfl, ne, rfl⟩ | ⟨rfl, same, rfl⟩⟩ := rel
      · have := back_sound good.1 ne; exact at_zero ⟨this.1, this.2, trivial⟩
      · exact at_one good
    · cases h
  · split at h
    · rename_i c
      obtain ⟨rfl, ln⟩ := c
      cases h
      obtain ⟨_, _, _, _, same, li⟩ := pre
      obtain ⟨_, a, e, i, rfl, ⟨rfl, lt, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel <;> cases same
      · exact at_zero ⟨rfl, get_sound good.2.1 li ln lt, trivial⟩
      · exact at_one ⟨rfl, trivial⟩
    · cases h
  · split at h
    · rename_i c
      obtain ⟨rfl, ln, pos⟩ := c
      cases h
      obtain ⟨_, _, _, _, _, same, li, ll⟩ := pre
      obtain ⟨_, a, e, i, l, rfl, ⟨rfl, lt, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel <;> cases same
      · exact at_zero ⟨rfl, slice_sound good.2.1 li ll ln pos lt, trivial⟩
      · exact at_one ⟨rfl, trivial⟩
    · cases h
  · cases h
    have rel : (Sierra.arrayLength _).rel _ _ _ := rel
    unfold Sierra.arrayLength at rel
    split at rel
    · obtain ⟨rfl, _, _, rfl, rfl⟩ := rel; exact at_zero ⟨rfl, trivial⟩
    · obtain ⟨rfl, _, _, _, rfl, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · split at h
    · rename_i c
      subst c
      cases h
      obtain ⟨rfl, p, v, rfl, read, rfl⟩ := rel
      exact at_zero ⟨unbox_sound whole good.1 read, trivial⟩
    · cases h
  · split at h
    · cases h
      obtain ⟨rfl, v, p, rfl, rfl, read, -⟩ := rel
      exact at_zero ⟨box_sound whole good.1 read, trivial⟩
    · cases h
  · split at h
    · cases h
      obtain ⟨rfl, v, p, rfl, rfl, read, -⟩ := rel
      exact at_zero ⟨box_sound whole good.1 read, trivial⟩
    · cases h
  · cases h
    obtain ⟨rfl, -, p, rfl, read⟩ := rel
    exact at_zero ⟨box_sound whole (t := .exact _) rfl read, trivial⟩
  -- tests
  · cases h
    obtain ⟨x, rfl, ⟨rfl, -, rfl⟩ | ⟨rfl, ne, rfl⟩⟩ := rel
    · exact at_zero trivial
    · exact at_one ⟨⟨good.1, x, by simp, ne⟩, trivial⟩
  · cases h; exact nonzero_two good pre rel
  · cases h
    obtain ⟨x, y, e, -⟩ := pre
    exact nonzero_two good ⟨x, y, e⟩ rel
  · cases h; obtain ⟨_, _, rfl, rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := rel <;> first | exact at_zero trivial | exact at_one trivial
  -- numbers
  · cases h; obtain ⟨rfl, x, y, rfl, rfl⟩ := rel; exact at_zero ⟨arith_sound good.1 good.2.1, trivial⟩
  · cases h
    have rel : ((if _ then _ else _ : LibfuncSem).atConst _).rel _ _ _ := rel
    obtain ⟨x, rfl⟩ : ∃ x, ins = [x] := by
      match ins, good with
      | [x], _ => exact ⟨x, rfl⟩
    simp only [Sierra.LibfuncSem.atConst] at rel
    split at rel
    · rename_i d
      subst d
      obtain ⟨rfl, _, _, _, e, rfl, -⟩ := rel
      cases e
      refine at_zero ⟨?_, trivial⟩
      unfold arith
      split <;> exact rfl
    · obtain ⟨rfl, _, _, e, rfl⟩ := rel
      cases e
      exact at_zero ⟨arith_sound good.1 ⟨_, Int.le_refl _, Int.le_refl _, rfl⟩, trivial⟩
  · cases h
    obtain ⟨x, rfl, ⟨rfl, -, rfl⟩ | ⟨rfl, ne, rfl⟩⟩ := rel
    · exact at_zero trivial
    · exact at_one ⟨without_sound good.1 ne, trivial⟩
  iterate 3
    · cases h
      obtain ⟨_, _, _, e, la, lb⟩ := pre
      obtain ⟨_, _, _, r, rfl, rfl, ⟨rfl, lt, eq⟩ | ⟨rfl, le, eq⟩⟩ := rel <;> cases e
      · exact at_zero ⟨rfl, good_nat (by omega), trivial⟩
      · exact at_one ⟨rfl, good_nat (by omega), trivial⟩
  · rename_i n _ _
    cases h
    obtain ⟨_, _, e, la, lb⟩ := pre
    obtain ⟨rfl, x, y, r, rfl, rfl, eq⟩ := rel
    cases e
    refine at_zero ⟨good_between (by omega) ?_, trivial⟩
    have := Nat.mul_le_mul (Nat.le_sub_one_of_lt la) (Nat.le_sub_one_of_lt lb)
    rw [← eq] at this
    have cast : (((n - 1) * (n - 1) : Nat) : Int) = ((n : Int) - 1) * ((n : Int) - 1) := by
      rw [Int.natCast_mul, Int.natCast_sub (by omega)]; rfl
    omega
  -- divisions
  iterate 5
    · cases h
      obtain ⟨_, _, _, e, la, lb, pos⟩ := pre
      obtain ⟨rfl, _, _, _, q, r, rfl, rfl, hq, hr⟩ := rel
      cases e
      exact divided good la (by omega) (by omega) hq hr _
  · cases h
    obtain ⟨_, _, e, small⟩ := pre
    obtain ⟨rfl, _, x, r, rfl, rfl, sq, -⟩ := rel
    cases e
    exact at_zero ⟨rfl, root_sound good.2.1 small sq, trivial⟩
  · cases h
    obtain ⟨rfl, _, _, _, r, rfl, rfl, small, -⟩ := rel
    exact at_zero ⟨rfl, good_nat small, trivial⟩
  -- casts
  · cases h
    obtain ⟨_, x, rfl, ⟨rfl, rfl, small⟩ | ⟨rfl, hi, lo, rfl, -, ll, eq⟩⟩ := rel
    · exact at_zero ⟨rfl, good_nat small, trivial⟩
    · refine at_one ⟨rfl, good_nat ?_, good_nat ll, trivial⟩
      have := x.isLt
      simp only [PRIME_eq] at this
      omega
  · cases h
    obtain ⟨_, x, rfl, ⟨rfl, rfl, small⟩ | ⟨rfl, rfl, -⟩⟩ := rel
    · refine at_zero ⟨rfl, good_nat ?_, trivial⟩
      rwa [show Felt.ofInt ((0 : Nat) : Int) = Felt.ofNat' 0 from Felt.ofInt_natCast 0, Felt.add_ofNat'_zero] at small
    · exact at_one ⟨rfl, trivial⟩
  · rename_i s n _ _
    cases h
    obtain ⟨_, x, rfl, ⟨rfl, rfl, small⟩ | ⟨rfl, rfl, -⟩⟩ := rel
    · have same : Felt.ofInt ((x + Felt.ofInt s).val - s) = x := by
        rw [TypedFlow.ofInt_sub, Felt.ofInt_natCast, Felt.ofNat'_val, Felt.add_sub_right]
      generalize (x + Felt.ofInt s).val = w at small same
      exact at_zero ⟨rfl, ⟨w - s, by omega, by omega, by rw [same]⟩, trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h
    obtain ⟨_, x, rfl, ⟨rfl, rfl, z, lo, hi, rfl⟩ | ⟨rfl, rfl, -⟩⟩ := rel
    · exact at_zero ⟨rfl, ⟨z, lo, by omega, rfl⟩, trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h
    obtain ⟨_, x, rfl, ⟨rfl, lo, hi, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
    · exact at_zero ⟨rfl, ⟨asInt x, lo, by omega, by rw [Sierra.ofInt_asInt]⟩, trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h
    obtain ⟨_, x, rfl, ⟨rfl, lt, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
    · exact at_zero ⟨rfl, good_nat lt, trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h
    obtain ⟨_, x, rfl, le, ⟨rfl, lt, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
    · exact at_zero ⟨rfl, good_between (by omega) (by omega), trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h
    obtain ⟨_, x, rfl, ⟨rfl, lo, hi, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := rel
    · exact at_zero ⟨rfl, ⟨asInt x, lo, by omega, by rw [Sierra.ofInt_asInt]⟩, trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · obtain ⟨⟨lo, hi⟩, sg, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, x, rfl, rfl, side⟩ := rel
    have := signed_sound sg good.2.1
    dsimp only at this ⊢
    rcases side with ⟨rfl, lt⟩ | ⟨rfl, le⟩
    · exact at_zero ⟨rfl, kept_sound good.2.1 ⟨asInt x, by omega, by omega, by rw [Sierra.ofInt_asInt]⟩, trivial⟩
    · exact at_one ⟨rfl, kept_sound good.2.1 ⟨asInt x, by omega, by omega, by rw [Sierra.ofInt_asInt]⟩, trivial⟩
  -- signed numbers
  · cases h
    obtain ⟨_, x, y, e, a₁, a₂, b₁, b₂⟩ := pre
    obtain ⟨_, _, _, rfl, side⟩ := rel
    cases e
    rcases side with ⟨rfl, lo, hi, rfl⟩ | ⟨rfl, lt, rfl⟩ | ⟨rfl, ge, rfl⟩
    · exact at_zero ⟨rfl, ⟨_, lo, by omega, rfl⟩, trivial⟩
    · refine at_one ⟨rfl, ⟨_, ?_, by omega, rfl⟩, trivial⟩
      unfold Sierra.signedOp at lt ⊢
      split <;> omega
    · refine at_two ⟨rfl, ⟨_, by omega, ?_, rfl⟩, trivial⟩
      unfold Sierra.signedOp at ge ⊢
      split <;> omega
  · cases h
    obtain ⟨_, _, _, e, near⟩ := pre
    obtain ⟨_, x, y, rfl, ⟨rfl, le, rfl⟩ | ⟨rfl, lt, rfl⟩⟩ := rel <;> cases e
    · exact at_zero ⟨rfl, ⟨_, by omega, by have := near.2; omega, rfl⟩, trivial⟩
    · exact at_one ⟨rfl, ⟨_, by have := near.1; omega, by omega, rfl⟩, trivial⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, sp, q, sq, rfl⟩ := h
    obtain ⟨rfl, x, y, rfl, rfl⟩ := rel
    have a := signed_sound sp good.1
    have b := signed_sound sq good.2.1
    have := times_sound a.1 a.2 b.1 b.2
    exact at_zero ⟨⟨_, this.1, this.2, rfl⟩, trivial⟩
  -- products
  · cases h; obtain ⟨rfl, _, _, rfl, rfl⟩ := rel; exact at_zero ⟨rfl, rfl, trivial⟩
  · cases h; obtain ⟨rfl, _, _, _, _, _, rfl, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, _, _, _, _, _, rfl, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h; obtain ⟨rfl, _, _, rfl, rfl, -⟩ := rel; exact at_zero ⟨rfl, trivial⟩
  · cases h
    obtain ⟨_, _, e, la, lb⟩ := pre
    obtain ⟨rfl, _, _, hi, lo, rfl, rfl, ok⟩ := rel
    cases e
    exact at_zero ⟨good_nat ok.1, good_nat ok.2.1, product_sound la lb, trivial⟩
  · cases h
    obtain ⟨_, _, _, _, _, e, -, -, ld, -⟩ := pre
    obtain ⟨rfl, _, _, _, d, _, q, t, r, s, hi, lo, rfl, rfl, -, lq, lt, lr, ls, -⟩ := rel
    cases e
    exact at_zero ⟨rfl, pair_sound lq lt, pair_sound lr ls, product_sound lq ld, trivial⟩
  · cases h
    obtain ⟨_, _, _, _, _, _, _, e, -, -, -, -, ld, le, -⟩ := pre
    obtain ⟨rfl, _, _, _, _, _, d, e', q, t, u, v, r, s, _, _, _, _, _, _, _, _, _, _, rfl, rfl, -,
      lq, lt, lu, lv, lr, ls, -⟩ := rel
    cases e
    exact at_zero ⟨rfl, ⟨[q], _, rfl, good_nat lq, [t], _, rfl, good_nat lt, pair_sound lu lv⟩, pair_sound lr ls,
      product_sound lq ld, product_sound lq le, product_sound lt ld, product_sound lt le, product_sound lu ld, trivial⟩
  -- points, ranges and tuples
  · cases h
    obtain ⟨_, _, rfl, ⟨rfl, _, rfl, on, -⟩ | ⟨rfl, rfl, -⟩⟩ := rel
    · exact at_zero ⟨rfl, finite_sound on, trivial⟩
    · exact at_one ⟨rfl, trivial⟩
  · cases h
    obtain ⟨_, _, _, _, _, rfl, -, ⟨rfl, _, _, rfl, -, -, on⟩ | ⟨rfl, rfl, -⟩⟩ := rel
    · exact at_zero ⟨finite_sound on, trivial⟩
    · exact at_one trivial
  · cases h
    obtain ⟨_, _, rfl, ⟨rfl, rfl, on⟩ | ⟨rfl, rfl, -⟩⟩ := rel
    · exact at_zero ⟨finite_sound on, trivial⟩
    · exact at_one trivial
  · cases h
    obtain ⟨rfl, x, y, rfl, rfl⟩ := rel
    obtain ⟨_, _, e, on⟩ := point_on good.1
    cases e
    exact at_zero ⟨finite_sound (CurveProof.neg_on on), trivial⟩
  · cases h
    obtain ⟨rfl, x, y, rfl, rfl⟩ := rel
    rcases good.1 with e | ⟨_, _, e, on⟩ <;> cases e
    · exact at_zero ⟨.inl (by decide), trivial⟩
    · exact at_zero ⟨.inr ⟨_, _, rfl, CurveProof.neg_on on⟩, trivial⟩
  · cases h
    obtain ⟨rfl, -, x, y, p, rfl, on, cells⟩ := rel
    exact at_zero ⟨⟨x, y, p, x, y, rfl, on, cells, on⟩, trivial⟩
  · cases h
    obtain ⟨rfl, _, _, _, _, _, _, _, rfl, rfl, -, -, on⟩ := rel
    obtain ⟨_, _, _, _, _, e, -, cells, start⟩ := good.1
    cases e
    exact at_zero ⟨⟨_, _, _, _, _, rfl, on, cells, start⟩, trivial⟩
  · cases h
    obtain ⟨rfl, r, u, v, p, k, x, y, a, b, rfl, rfl, record⟩ := rel
    obtain ⟨_, _, _, _, _, e, on, cells, start⟩ := good.2.1
    obtain ⟨_, _, e', on'⟩ := point_on good.2.2.2.1
    cases e; cases e'
    have contract := post .ecOp 0 (by simp [V1.Provenance.needs]) r rfl 0 (by simp [V1.Provenance.step])
    rw [V1.Provenance.add_zero_mul] at contract
    obtain ⟨_, _, same, fine⟩ := curved _ _ _ _ k on on'
    cases (contract _ _ record).trans same
    exact at_zero ⟨rfl, ⟨_, _, _, _, _, rfl, fine, cells, start⟩, trivial⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, sp, q, sq, rfl⟩ := h
    obtain ⟨_, x, y, rfl, side⟩ := rel
    have a := signed_sound sp good.2.1
    have b := signed_sound sq good.2.2.1
    rcases side with ⟨rfl, le, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact at_zero ⟨rfl, ⟨asInt x, asInt y, a.1, le, b.2, by simp only [Sierra.ofInt_asInt]⟩, trivial⟩
    · exact at_one ⟨rfl, ⟨asInt y, asInt y, b.1, Int.le_refl _, b.2, by simp only [Sierra.ofInt_asInt]⟩, trivial⟩
  · cases h
    obtain ⟨_, _, rfl, side⟩ := rel
    obtain ⟨a, b, la, le, lb, e⟩ := good.1
    rcases side with ⟨rfl, -, rfl⟩ | ⟨rfl, ne, rfl⟩
    · exact at_zero trivial
    · cases e
      have : a ≠ b := fun same => ne (by rw [same])
      refine at_one ⟨⟨a + 1, b, by omega, by omega, lb, ?_⟩, ⟨a, la, by omega, rfl⟩, trivial⟩
      rw [TypedFlow.ofInt_add]; rfl
  · split at h
    · rename_i c
      cases h
      obtain ⟨rfl, _, rfl, rfl⟩ := rel
      obtain ⟨_, _, e, cells, all⟩ := good.1
      cases e
      exact at_zero ⟨⟨_, _, by rw [c.1]; rfl, members_sound whole.total c.2 cells all⟩, trivial⟩
    · cases h
  -- enums
  · cases h; obtain ⟨rfl, x, rfl, rfl⟩ := rel; exact at_zero ⟨truth_sound _, trivial⟩
  · cases h; obtain ⟨rfl, x, y, rfl, rfl⟩ := rel; exact at_zero ⟨truth_sound _, trivial⟩
  · rename_i n _
    cases h
    obtain ⟨x, e, lt⟩ := pre
    obtain ⟨rfl, _, rfl, rfl⟩ := rel
    cases e
    have sel : (if n ≤ 2 then x else Felt.ofInt (Sierra.longSelector n x.val)) = Shape.selector n x.val := by
      unfold Shape.selector
      split
      · rw [Felt.ofInt_natCast, Felt.ofNat'_val]
      · rfl
    have wide : ∀ n, Ty.widest (.replicate n (.struct [])) = 0 := by
      intro n
      induction n with
      | zero => simp [Ty.widest]
      | succ n ih => simp [List.replicate_succ, Ty.widest, Ty.size, Ty.total, ih]
    rw [sel]
    exact at_zero ⟨⟨x.val, [], [], by rw [List.length_replicate]; rfl, by rw [wide]; rfl,
      Ty.goodAt_iff.mpr ⟨.struct [], by simp [lt], rfl⟩⟩, trivial⟩
  · obtain ⟨inner, rfl, lt, rfl⟩ := match_view pre rel
    exact matched h good lt rfl rfl
  · split at h
    · rename_i long
      obtain ⟨_, inner, e, len, -⟩ := pre
      obtain ⟨_, _, rfl, lt, rfl, rfl⟩ := rel
      cases e
      refine matched h ?_ lt len rfl
      rw [Shape.selector, ite_eq_right (by omega)]
      exact good
    · cases h
  · obtain ⟨_, inner, e, len, -⟩ := pre
    obtain ⟨_, _, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := rel <;> cases e
    · exact matched h good (by simp) len (by simp)
    · exact matched h good (by simp) len (by simp)
  · obtain ⟨rfl, xs, rfl, len, rfl⟩ := rel
    exact matched h good (by simp) len (by simp)
  · obtain ⟨_, _, _, lt, -⟩ := rel
    exact (Nat.not_lt_zero _ lt).elim
  -- builtins and the host
  · cases h
    obtain ⟨_, p, xs, ys, e, rfl, record⟩ := id rel
    obtain ⟨x, y, rfl⟩ : ∃ x y, xs = [x, y] := by
      match xs, record.1 with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    subst e
    have contract := post .bitwise 0 (by simp [V1.Provenance.needs, V1.Provenance.builtinKind]) p rfl 0
      (by simp [V1.Provenance.step])
    rw [V1.Provenance.add_zero_mul] at contract
    obtain ⟨rfl, same⟩ := Sierra.bitwise_result contract rel
    rw [same]
    refine at_zero ⟨rfl, ?_⟩
    split
    · rename_i n found
      have some_ := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      simp only [Bool.and_eq_true] at some_
      have lx := under_sound some_.1 good.2.1
      have ly := under_sound some_.2 good.2.2.1
      have big : 2 ^ n < PRIME := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl <;> rw [PRIME_eq] <;> decide
      have fits {m : Nat} (h : m < 2 ^ n) : (below (2 ^ n)).Good R [Felt.ofNat' m] :=
        good_nat (by rwa [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h big)])
      exact ⟨fits (Nat.and_lt_two_pow x.val ly), fits (Nat.xor_lt_two_pow lx ly), fits (Nat.or_lt_two_pow lx ly),
        trivial⟩
    · exact ⟨rfl, rfl, rfl, trivial⟩
  · cases h
    obtain ⟨rfl, p, xs, ys, -, rfl, -, len, -⟩ := rel
    match ys, len with
    | [_], _ => exact at_zero ⟨rfl, rfl, trivial⟩
  · cases h
    obtain ⟨rfl, p, xs, ys, -, rfl, -, len, -⟩ := rel
    match ys, len with
    | [_, _, _], _ => exact at_zero ⟨rfl, rfl, rfl, rfl, trivial⟩
  · cases h
    obtain ⟨_, _, _, _, r, rfl, -, -, ⟨-, -, len, -⟩, rfl, rfl⟩ := rel
    unfold Sierra.SystemCall.Reply.branch at len ⊢
    split
    · rename_i zero
      rw [ite_eq_left zero] at len
      exact at_zero ⟨rfl, rfl, any_sound len⟩
    · rename_i zero
      rw [ite_eq_right zero] at len
      exact at_one ⟨rfl, rfl, any_sound len⟩
  · exact inferRare_sound h good pre rel post

end Infer

end HairyCairoChecker.Improve
