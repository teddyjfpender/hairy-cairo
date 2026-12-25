import HairyCairoSpec.Improve.Cells
import HairyCairoSpec.Refine.Recorded
import HairyCairoSpec.Refine.AutomaticInterval
import HairyCairoSpec.Sierra.Libfuncs.Curve
import HairyCairoSpec.Sierra.Libfuncs.Runner

/-!
# Types of cells, with what a pointer leads to

`Shape.Fits` checks the cells of a value and stops at a pointer. That is not enough to say that a value
read from memory has its type. `Ty.Good` follows the pointers: every element of an array and the inside of
every box is of its type too. Memory never changes during a run, so a value that is good stays good, and
nothing has to be tracked.

`Ty.le` compares two types. It is a test, and `Ty.le_sound` says what a positive answer means.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.Sierra (Value Heap RunContext)
open HairyCairoSpec.Refine (FieldMemory Stored)

/-! ## Cells behind a pointer -/

/-- These cells are in memory from `a` on. Addresses are field elements. -/
def At (H : Heap) : Felt → Value → Prop
  | _, [] => True
  | a, x :: xs => H a.val = some x ∧ At H (a + 1) xs

theorem shift (a : Felt) (i j : Nat) : a + Felt.ofNat' i + Felt.ofNat' j = a + Felt.ofNat' (i + j) := by
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, Nat.mod_add_mod]
  rw [Nat.add_assoc]

theorem shift_zero (a : Felt) : a + Felt.ofNat' 0 = a := by
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofNat', Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt a.isLt

theorem shift_one (a : Felt) (n : Nat) : a + 1 + Felt.ofNat' n = a + Felt.ofNat' (n + 1) := by
  rw [show (1 : Felt) = Felt.ofNat' 1 by decide, shift, Nat.add_comm]

theorem At.append {H : Heap} : ∀ {a : Felt} {v w : Value},
    At H a (v ++ w) ↔ At H a v ∧ At H (a + Felt.ofNat' v.length) w
  | a, [], w => by simp [At, shift_zero]
  | a, x :: v, w => by
    simp only [List.cons_append, At, At.append (a := a + 1) (v := v), List.length_cons, shift_one, and_assoc]

private theorem read_at {H : Heap} (field : FieldMemory H) : ∀ {v : Value} {a : Felt} {n i : Nat},
    (List.range' i n).mapM (fun j => H (a.val + j)) = some v ↔ v.length = n ∧ At H (a + Felt.ofNat' i) v
  | v, a, 0, i => by
    cases v <;> simp [At]
  | v, a, n + 1, i => by
    have here : H (a.val + i) = H (a + Felt.ofNat' i).val := by
      rw [field (a.val + i), Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod]
    have next : a + Felt.ofNat' i + 1 = a + Felt.ofNat' (i + 1) := by
      rw [show (1 : Felt) = Felt.ofNat' 1 by decide, shift]
    simp only [List.range'_succ, List.mapM_cons, here, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, read_at field (n := n) (i := i + 1)]
    constructor
    · rintro ⟨x, look, w, ⟨len, rest⟩, rfl⟩
      exact ⟨by simp [len], look, by rw [next]; exact rest⟩
    · rintro ⟨len, cells⟩
      cases v with
      | nil => cases len
      | cons x w => exact ⟨x, cells.1, w, ⟨by simpa using len, by rw [← next]; exact cells.2⟩, rfl⟩

/-- What a libfunc reads at a pointer. -/
theorem read_iff {H : Heap} (field : FieldMemory H) {a : Felt} {n : Nat} {v : Value} :
    H.read a n = some v ↔ v.length = n ∧ At H a v := by
  have := read_at field (v := v) (a := a) (n := n) (i := 0)
  rw [shift_zero] at this
  rw [← this, List.range_eq_range'.symm]
  rfl

/-- In total memory every pointer has cells. -/
theorem At.total {H : Heap} (total : ∀ a, (H a).isSome) : ∀ (n : Nat) (a : Felt), ∃ v, v.length = n ∧ At H a v
  | 0, _ => ⟨[], rfl, trivial⟩
  | n + 1, a => by
    obtain ⟨x, here⟩ := Option.isSome_iff_exists.mp (total a.val)
    obtain ⟨v, len, rest⟩ := At.total total n (a + 1)
    exact ⟨x :: v, by simp [len], here, rest⟩

theorem At.of_stored {H : Heap} (field : FieldMemory H) {b : Felt} {v : Value} (h : Stored H b v) : At H b v :=
  ((read_iff field).mp (h.read field)).2

/-! ## Types -/

/-- A type of cells. The declared types of a program are built from `int`, `any`, `nonzero`, `prices`,
`nullable`, `array`, `box`, `struct`, `enum`, `point`, `curve` and `span`. The others are what a check knows about a single value. -/
inductive Ty where
  /-- One cell with a number from `lo` to `hi`. -/
  | int (lo hi : Int)
  /-- This many cells, whatever they are. -/
  | any (n : Nat)
  /-- A value with a cell that is not zero. -/
  | nonzero (t : Ty)
  /-- The pointer to the prices of the builtins that the runner gave. -/
  | prices
  /-- A box, or zero. -/
  | nullable (t : Ty)
  /-- Two pointers, with elements of this type between them. -/
  | array (t : Ty)
  /-- A pointer to a value of this type. -/
  | box (t : Ty)
  /-- Members in order. -/
  | struct (ts : List Ty)
  /-- A selector, padding, and the payload of one variant at the end. -/
  | enum (ts : List Ty)
  /-- These cells. -/
  | exact (v : Value)
  /-- An array without elements. -/
  | empty
  /-- A selector, padding of zeros and a payload. -/
  | variant (selector : Felt) (padding : Nat) (t : Ty)
  /-- A point of the curve, or two zeros. -/
  | point
  /-- A sum of points: a point of the curve and a pointer to another one. -/
  | curve
  /-- The two ends of a range, in order and from `lo` to `hi`. -/
  | span (lo hi : Int)
deriving Repr, Inhabited

namespace Ty

mutual
/-- Number of cells. -/
def size : Ty → Nat
  | .int _ _ | .prices | .nullable _ | .box _ => 1
  | .any n => n
  | .nonzero t => t.size
  | .array _ | .empty | .point | .span _ _ => 2
  | .curve => 3
  | .struct ts => total ts
  | .enum ts => 1 + widest ts
  | .exact v => v.length
  | .variant _ n t => 1 + (n + t.size)
/-- Cells of all members. -/
def total : List Ty → Nat
  | [] => 0
  | t :: ts => t.size + total ts
/-- Cells of the widest variant. -/
def widest : List Ty → Nat
  | [] => 0
  | t :: ts => max t.size (widest ts)
end

mutual
/-- The cells are a value of the type, and so is everything that its pointers lead to. -/
def Good (R : RunContext) : Ty → Value → Prop
  | .int lo hi, v => ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ v = [Felt.ofInt z]
  | .any n, v => v.length = n
  | .nonzero t, v => Good R t v ∧ ∃ c ∈ v, c ≠ 0
  | .prices, v => v = [R.priceTable]
  | .nullable t, v => v = [0] ∨ ∃ p w, v = [p] ∧ At R.heap p w ∧ Good R t w
  | .array t, v => ∃ a k, v = [a, a + Felt.ofNat' (k * t.size)] ∧
      ∀ j < k, ∃ w, At R.heap (a + Felt.ofNat' (j * t.size)) w ∧ Good R t w
  | .box t, v => ∃ p w, v = [p] ∧ At R.heap p w ∧ Good R t w
  | .struct ts, v => GoodAll R ts v
  | .enum ts, v => ∃ k pad w, v = Shape.selector ts.length k :: (pad ++ w) ∧ pad.length + w.length = widest ts ∧
      GoodAt R ts k w
  | .exact w, v => v = w
  | .empty, v => ∃ p, v = [p, p]
  | .variant s n t, v => ∃ w, v = s :: (List.replicate n 0 ++ w) ∧ Good R t w
  | .point, v => v = [0, 0] ∨ ∃ x y, v = [x, y] ∧ Sierra.Curve.On x y
  | .curve, v => ∃ x y p a b, v = [x, y, p] ∧ Sierra.Curve.On x y ∧ R.heap.Cells p.val [a, b] ∧ Sierra.Curve.On a b
  | .span lo hi, v => ∃ a b : Int, lo ≤ a ∧ a ≤ b ∧ b ≤ hi ∧ v = [Felt.ofInt a, Felt.ofInt b]
/-- Every member is good. -/
def GoodAll (R : RunContext) : List Ty → Value → Prop
  | [], v => v = []
  | t :: ts, v => ∃ a b, v = a ++ b ∧ Good R t a ∧ GoodAll R ts b
/-- Variant `k` exists, and the payload is good. -/
def GoodAt (R : RunContext) : List Ty → Nat → Value → Prop
  | [], _, _ => False
  | t :: _, 0, v => Good R t v
  | _ :: ts, k + 1, v => GoodAt R ts k v
end

/-- As many values as types, and each is good. -/
def Goods (R : RunContext) : List Ty → List Value → Prop
  | [], [] => True
  | t :: ts, v :: vs => t.Good R v ∧ Goods R ts vs
  | _, _ => False

variable {R : RunContext}

theorem goodAt_iff : ∀ {ts : List Ty} {k : Nat} {v : Value}, GoodAt R ts k v ↔ ∃ t, ts[k]? = some t ∧ t.Good R v
  | [], k, v => by simp [GoodAt]
  | t :: ts, 0, v => by simp [GoodAt]
  | t :: ts, k + 1, v => by simp [GoodAt, goodAt_iff (ts := ts)]

mutual
/-- A good value has the cells of its type. -/
theorem Good.length : ∀ {t : Ty} {v : Value}, t.Good R v → v.length = t.size
  | .int _ _, _, ⟨_, _, _, h⟩ => by simp [h, size]
  | .any _, _, h => h
  | .nonzero t, _, h => by rw [size]; exact Good.length h.1
  | .prices, _, h => by rw [show _ = _ from h]; simp [size]
  | .nullable _, _, h => by rcases h with rfl | ⟨_, _, rfl, _⟩ <;> simp [size]
  | .array _, _, ⟨_, _, h, _⟩ => by simp [h, size]
  | .box _, _, ⟨_, _, h, _⟩ => by simp [h, size]
  | .struct ts, _, h => by rw [size]; exact GoodAll.length h
  | .enum _, _, ⟨_, _, _, h, len, _⟩ => by simp [h, size, len]; omega
  | .exact _, _, h => by rw [show _ = _ from h, size]
  | .empty, _, ⟨_, h⟩ => by simp [h, size]
  | .variant _ _ t, _, ⟨w, h, good⟩ => by simp [h, size, Good.length good]; omega
  | .point, _, h => by rcases h with rfl | ⟨_, _, rfl, _⟩ <;> simp [size]
  | .curve, _, ⟨_, _, _, _, _, h, _⟩ => by simp [h, size]
  | .span _ _, _, ⟨_, _, _, _, _, h⟩ => by simp [h, size]
theorem GoodAll.length : ∀ {ts : List Ty} {v : Value}, GoodAll R ts v → v.length = total ts
  | [], _, h => by rw [show _ = _ from h]; simp [total]
  | t :: ts, _, ⟨a, b, h, x, y⟩ => by simp [h, total, Good.length x, GoodAll.length y]
end

/-! ## Values that need no check -/

mutual
/-- Any cells of the right number are a good value. -/
def free : Ty → Bool
  | .int lo hi => lo + PRIME ≤ hi + 1
  | .any _ => true
  | .array t => t.free && t.size == 1
  | .box t => t.free
  | .struct ts => frees ts
  | _ => false
/-- The same for several types. -/
def frees : List Ty → Bool
  | [] => true
  | t :: ts => t.free && frees ts
end

/-- A number in a wide interval, for each field element. -/
private theorem anyInt {lo hi : Int} (wide : lo + PRIME ≤ hi + 1) (c : Felt) :
    ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ c = Felt.ofInt z := by
  have pos : (0 : Int) < PRIME := by decide
  refine ⟨lo + (c.val - lo) % PRIME, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg ((c.val : Int) - lo) (Int.ne_of_gt pos); omega
  · have := Int.emod_lt_of_pos ((c.val : Int) - lo) pos; omega
  · apply Fin.ext
    rw [Felt.val_ofInt, Int.add_emod_emod, show lo + ((c.val : Int) - lo) = c.val by omega,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr c.isLt), Int.toNat_natCast]

mutual
theorem free_sound (total_ : ∀ a, (R.heap a).isSome) : ∀ {t : Ty} {v : Value}, t.free = true →
    v.length = t.size → t.Good R v
  | .int lo hi, v, h, len => by
    match v, len with
    | [c], _ =>
      obtain ⟨z, a, b, rfl⟩ := anyInt (by simpa [free] using h) c
      exact ⟨z, a, b, rfl⟩
  | .any _, _, _, len => len
  | .array t, v, h, len => by
    simp only [free, Bool.and_eq_true, beq_iff_eq] at h
    match v, len with
    | [a, b], _ =>
      refine ⟨a, (b - a).val, ?_, fun j _ => ?_⟩
      · rw [h.2, Nat.mul_one]
        congr 2
        apply Fin.ext
        have := a.isLt; have := b.isLt
        simp only [Felt.val_add, Felt.val_ofNat', Felt.val_sub, PRIME_eq] at *
        omega
      · obtain ⟨w, len, cells⟩ := At.total total_ t.size (a + Felt.ofNat' (j * t.size))
        exact ⟨w, cells, free_sound total_ h.1 len⟩
  | .box t, v, h, len => by
    match v, len with
    | [p], _ =>
      obtain ⟨w, len, cells⟩ := At.total total_ t.size p
      exact ⟨p, w, rfl, cells, free_sound total_ (by simpa [free] using h) len⟩
  | .struct ts, v, h, len => frees_sound total_ (by simpa [free] using h) len
  | .nonzero _, _, h, _ | .prices, _, h, _ | .nullable _, _, h, _ | .enum _, _, h, _ | .exact _, _, h, _
  | .empty, _, h, _ | .variant .., _, h, _ | .point, _, h, _ | .curve, _, h, _ | .span .., _, h, _ => by
    simp [free] at h
theorem frees_sound (total_ : ∀ a, (R.heap a).isSome) : ∀ {ts : List Ty} {v : Value}, frees ts = true →
    v.length = total ts → GoodAll R ts v
  | [], v, _, len => List.length_eq_zero_iff.mp (by simpa [total] using len)
  | t :: ts, v, h, len => by
    simp only [frees, Bool.and_eq_true] at h
    simp only [total] at len
    exact ⟨v.take t.size, v.drop t.size, (List.take_append_drop _ _).symm,
      free_sound total_ h.1 (by rw [List.length_take]; omega), frees_sound total_ h.2 (by rw [List.length_drop]; omega)⟩
end

/-! ## Known cells -/

/-- The variant whose selector this is. -/
def chosen (n : Nat) (c : Felt) : Option Nat := (List.range n).find? (Shape.selector n · == c)

theorem chosen_sound {n k : Nat} {c : Felt} (h : chosen n c = some k) : c = Shape.selector n k := by
  have := List.find?_some h
  exact (by simpa using this : Shape.selector n k = c).symm

mutual
/-- These cells are a good value, whatever is in memory. -/
def holds : Ty → Value → Bool
  | .int lo hi, v => match v with
    | [c] => (lo ≤ c.val && c.val ≤ hi) || (lo ≤ (c.val : Int) - PRIME && (c.val : Int) - PRIME ≤ hi)
    | _ => false
  | .any n, v => v.length == n
  | .nonzero t, v => holds t v && v.any (· != 0)
  | .nullable _, v => v == [0]
  | .struct ts, v => holdsAll ts v
  | .enum ts, v => match v with
    | [] => false
    | c :: inner => inner.length == widest ts && match chosen ts.length c with
      | some k => holdsAt ts k inner
      | none => false
  | .exact w, v => v == w
  | .point, v => match v with
    | [x, y] => (x == 0 && y == 0) || y * y == Sierra.Curve.rhs x
    | _ => false
  | _, _ => false
/-- The same for members in order. -/
def holdsAll : List Ty → Value → Bool
  | [], v => v.isEmpty
  | t :: ts, v => holds t (v.take t.size) && holdsAll ts (v.drop t.size)
/-- The same for the payload of variant `k`, which is at the end. -/
def holdsAt : List Ty → Nat → Value → Bool
  | [], _, _ => false
  | t :: _, 0, v => t.size ≤ v.length && holds t (v.drop (v.length - t.size))
  | _ :: ts, k + 1, v => holdsAt ts k v
end

mutual
theorem holds_sound : ∀ {t : Ty} {v : Value}, t.holds v = true → t.Good R v
  | .int lo hi, v, h => by
    unfold holds at h
    split at h
    · rename_i c
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have lt := c.isLt
      rcases h with h | h
      · refine ⟨c.val, h.1, h.2, ?_⟩
        rw [Felt.ofInt_natCast]; congr 1; exact Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt lt])
      · refine ⟨(c.val : Int) - PRIME, h.1, h.2, ?_⟩
        congr 1; apply Fin.ext
        rw [Felt.val_ofInt]
        simp only [PRIME_eq] at *
        omega
    · cases h
  | .any _, _, h => by simpa [holds, Good] using h
  | .nonzero t, v, h => by
    simp only [holds, Bool.and_eq_true, List.any_eq_true, bne_iff_ne] at h
    exact ⟨holds_sound h.1, h.2⟩
  | .nullable _, _, h => .inl (by simpa [holds] using h)
  | .struct ts, _, h => holdsAll_sound (ts := ts) (by simpa [holds] using h)
  | .enum ts, v, h => by
    unfold holds at h
    split at h
    · cases h
    · rename_i c inner
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      split at h
      · rename_i k eq
        obtain ⟨pad, w, rfl, good⟩ := holdsAt_sound h.2
        exact ⟨k, pad, w, by rw [← chosen_sound eq], by rw [← h.1, List.length_append], good⟩
      · cases h.2
  | .exact _, _, h => by simpa [holds, Good] using h
  | .point, v, h => by
    unfold holds at h
    split at h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩ | on
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl, on⟩
    · cases h
  | .prices, _, h | .array _, _, h | .box _, _, h | .empty, _, h | .variant .., _, h | .curve, _, h
  | .span .., _, h => by simp [holds] at h
theorem holdsAll_sound : ∀ {ts : List Ty} {v : Value}, holdsAll ts v = true → GoodAll R ts v
  | [], _, h => by simpa [holdsAll, GoodAll] using h
  | t :: ts, v, h => by
    simp only [holdsAll, Bool.and_eq_true] at h
    exact ⟨_, _, (List.take_append_drop _ _).symm, holds_sound h.1, holdsAll_sound h.2⟩
theorem holdsAt_sound : ∀ {ts : List Ty} {k : Nat} {v : Value}, holdsAt ts k v = true →
    ∃ pad w, v = pad ++ w ∧ GoodAt R ts k w
  | [], _, _, h => by simp [holdsAt] at h
  | t :: _, 0, v, h => by
    simp only [holdsAt, Bool.and_eq_true] at h
    exact ⟨_, _, (List.take_append_drop _ _).symm, holds_sound h.2⟩
  | _ :: ts, k + 1, _, h => holdsAt_sound (ts := ts) (k := k) (by simpa [holdsAt] using h)
end

/-! ## Comparison -/

mutual
/-- Every good value of the first type is one of the second. -/
def le : Ty → Ty → Bool
  | s, t => (t.free && s.size == t.size) || match s, t with
    | _, .any n => s.size == n
    | .int a b, .int c d => c ≤ a && b ≤ d
    | .int a b, .nonzero (.int c d) => (0 < a && b < PRIME || b < 0 && -PRIME < a) && c ≤ a && b ≤ d
    | .nonzero (.int a b), .int c d => (c ≤ a || a == 0 && c == 1) && b ≤ d
    | .nonzero (.nullable s), .box t => le s t
    | .nonzero s, .nonzero t => le s t
    | .nonzero s, t => le s t
    | .prices, .prices => true
    | .nullable s, .nullable t => le s t
    | .box s, .nullable t => le s t
    | .box s, .box t => le s t
    | .array s, .array t => s.size == t.size && le s t
    | .empty, .array _ => true
    | .struct ss, .struct ts => les ss ts
    | .enum ss, .enum ts => ss.length == ts.length && widest ss == widest ts && les ss ts
    | .variant c n s, .enum ts => n + s.size == widest ts && match chosen ts.length c with
      | some k => match ts[k]? with
        | some t => le s t
        | none => false
      | none => false
    | .exact v, t => t.holds v
    | .point, .point | .curve, .curve => true
    | .span a b, .span c d => c ≤ a && b ≤ d
    | _, _ => false
/-- The same for several types. -/
def les : List Ty → List Ty → Bool
  | [], [] => true
  | s :: ss, t :: ts => le s t && les ss ts
  | _, _ => false
end

private theorem ofInt_ne {z : Int} (h : Felt.ofInt z ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact h (by decide)

private theorem at_of {ts : List Ty} {k : Nat} {t : Ty} {v : Value} (look : ts[k]? = some t) (h : t.Good R v) :
    GoodAt R ts k v := goodAt_iff.mpr ⟨t, look, h⟩

mutual
theorem le_sound (total_ : ∀ a, (R.heap a).isSome) : ∀ {s t : Ty} {v : Value}, le s t = true → s.Good R v → t.Good R v
  | s, t, v, h, good => by
    unfold le at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact free_sound total_ h.1 (good.length.trans h.2)
    split at h
    · exact good.length.trans (by simpa using h)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨z, a, b, rfl⟩ := good
      exact ⟨z, by omega, by omega, rfl⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨z, a, b, rfl⟩ := good
      refine ⟨⟨z, by omega, by omega, rfl⟩, _, List.mem_singleton_self _, fun zero => ?_⟩
      have := congrArg Fin.val zero
      rw [Felt.val_ofInt] at this
      simp only [PRIME_eq] at h this
      have : ((0 : Felt).val : Nat) = 0 := rfl
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨z, a, b, rfl⟩, c, mem, ne⟩ := good
      cases List.mem_singleton.mp mem
      have := ofInt_ne ne
      exact ⟨z, by omega, by omega, rfl⟩
    · obtain ⟨rfl | ⟨p, w, rfl, cells, good⟩, c, mem, ne⟩ := good
      · exact (ne (List.mem_singleton.mp mem)).elim
      · exact ⟨p, w, rfl, cells, le_sound total_ h good⟩
    · exact ⟨le_sound total_ h good.1, good.2⟩
    · exact le_sound total_ h good.1
    · exact good
    · rcases good with rfl | ⟨p, w, rfl, cells, good⟩
      · exact .inl rfl
      · exact .inr ⟨p, w, rfl, cells, le_sound total_ h good⟩
    · obtain ⟨p, w, rfl, cells, good⟩ := good
      exact .inr ⟨p, w, rfl, cells, le_sound total_ h good⟩
    · obtain ⟨p, w, rfl, cells, good⟩ := good
      exact ⟨p, w, rfl, cells, le_sound total_ h good⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨a, k, rfl, items⟩ := good
      refine ⟨a, k, by rw [h.1], fun j lt => ?_⟩
      obtain ⟨w, cells, good⟩ := items j lt
      exact ⟨w, by rw [← h.1]; exact cells, le_sound total_ h.2 good⟩
    · obtain ⟨p, rfl⟩ := good
      exact ⟨p, 0, by rw [Nat.zero_mul, shift_zero], fun j lt => (Nat.not_lt_zero _ lt).elim⟩
    · exact les_sound total_ h good
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨k, pad, w, rfl, len, good⟩ := good
      exact ⟨k, pad, w, by rw [h.1.1], by rw [len, h.1.2], lesAt_sound total_ h.2 good⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨w, rfl, good⟩ := good
      split at h
      · rename_i k eq
        split at h
        · rename_i t look
          refine ⟨k, _, w, by rw [chosen_sound eq], ?_, at_of look (le_sound total_ h.2 good)⟩
          rw [List.length_replicate, good.length, h.1]
        · cases h.2
      · cases h.2
    · cases good; exact holds_sound h
    · exact good
    · exact good
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨x, y, a, b, c, rfl⟩ := good
      exact ⟨x, y, by omega, b, by omega, rfl⟩
    · cases h
theorem les_sound (total_ : ∀ a, (R.heap a).isSome) : ∀ {ss ts : List Ty} {v : Value}, les ss ts = true →
    GoodAll R ss v → GoodAll R ts v
  | [], [], _, _, good => good
  | s :: ss, t :: ts, v, h, ⟨a, b, eq, x, y⟩ => by
    simp only [les, Bool.and_eq_true] at h
    exact ⟨a, b, eq, le_sound total_ h.1 x, les_sound total_ h.2 y⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [les] at h
theorem lesAt_sound (total_ : ∀ a, (R.heap a).isSome) : ∀ {ss ts : List Ty} {k : Nat} {v : Value}, les ss ts = true →
    GoodAt R ss k v → GoodAt R ts k v
  | s :: ss, t :: ts, 0, v, h, good => by
    simp only [les, Bool.and_eq_true] at h
    exact le_sound total_ h.1 good
  | s :: ss, t :: ts, k + 1, v, h, good => by
    simp only [les, Bool.and_eq_true] at h
    exact lesAt_sound total_ (k := k) h.2 good
  | [], _, _, _, _, good => good.elim
  | _ :: _, [], _, _, h, _ => by simp [les] at h
end

/-! ## The reading of a value -/

mutual
/-- Every good value of the type fits this shape (`Shape.Fits`). -/
def fits : Ty → Shape → Bool
  | .int lo hi, .word (some n) => 0 ≤ lo && hi < n && hi < PRIME
  | .int lo hi, .gas => 0 ≤ lo && hi < 2 ^ 128
  | .nonzero t, s => fits t s
  | .struct ts, .struct ss => fitsAll ts ss
  | .enum ts, .enum ss => ts.length == ss.length && widest ts == Shape.widest ss &&
      ((List.range ss.length).all fun k => Shape.chosen ss.length (Shape.selector ss.length k) == k) && fitsAll ts ss
  | _, .word (some _) | _, .gas | _, .struct _ | _, .enum _ => false
  | t, s => t.size == s.size
/-- The same for several types, which also have the sizes of the shapes. -/
def fitsAll : List Ty → List Shape → Bool
  | [], [] => true
  | t :: ts, s :: ss => t.size == s.size && fits t s && fitsAll ts ss
  | _, _ => false
end

mutual
theorem fits_sound : ∀ {t : Ty} {s : Shape} {v : Value}, t.fits s = true → t.Good R v → s.Fits v
  | t, s, v, h, good => by
    have len := good.length
    unfold fits at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨z, a, b, rfl⟩ := good
      refine ⟨_, rfl, ?_⟩
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨z, a, b, rfl⟩ := good
      refine ⟨_, rfl, ?_⟩
      rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)]
      omega
    · exact fits_sound h good.1
    · exact fitsAll_sound h good
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
      obtain ⟨⟨⟨size, wide⟩, selects⟩, all⟩ := h
      obtain ⟨k, pad, w, rfl, len, good⟩ := good
      have lt : k < _ := (List.getElem?_eq_some_iff.mp (goodAt_iff.mp good).choose_spec.1).1
      refine ⟨_, _, rfl, by rw [List.length_append, len, wide], ?_⟩
      rw [size, selects k (size ▸ lt)]
      exact fitsAt_sound all good
    · cases h
    · cases h
    · cases h
    · cases h
    · rename_i noWord noGas noStruct noEnum _ _ _ _
      rw [show t.size = s.size by simpa using h] at len
      cases s with
      | word l => cases l with
        | none => simpa [Shape.Fits, Shape.size] using len
        | some n => exact (noWord n rfl).elim
      | gas => exact (noGas rfl).elim
      | struct ss => exact (noStruct ss rfl).elim
      | enum ss => exact (noEnum ss rfl).elim
      | _ => simpa [Shape.Fits, Shape.size] using len
theorem fitsAll_sound : ∀ {ts : List Ty} {ss : List Shape} {v : Value}, fitsAll ts ss = true →
    GoodAll R ts v → Shape.FitsAll ss v
  | [], [], _, _, good => good
  | t :: ts, s :: ss, _, h, ⟨a, b, rfl, x, y⟩ => by
    simp only [fitsAll, Bool.and_eq_true, beq_iff_eq] at h
    have len : a.length = s.size := x.length.trans h.1.1
    refine ⟨?_, ?_⟩
    · rw [← len, List.take_left]; exact fits_sound h.1.2 x
    · rw [← len, List.drop_left]; exact fitsAll_sound h.2 y
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [fitsAll] at h
theorem fitsAt_sound : ∀ {ts : List Ty} {ss : List Shape} {k : Nat} {pad w : Value}, fitsAll ts ss = true →
    GoodAt R ts k w → Shape.FitsVariant ss k (pad ++ w)
  | t :: ts, s :: ss, 0, pad, w, h, good => by
    simp only [fitsAll, Bool.and_eq_true, beq_iff_eq] at h
    have good : t.Good R w := good
    have len : w.length = s.size := good.length.trans h.1.1
    show s.Fits _
    rw [List.length_append, len, Nat.add_sub_cancel, List.drop_left]
    exact fits_sound h.1.2 good
  | t :: ts, s :: ss, k + 1, _, _, h, good => by
    simp only [fitsAll, Bool.and_eq_true] at h
    exact fitsAt_sound (k := k) h.2 good
  | [], _, _, _, _, _, good => good.elim
  | _ :: _, [], _, _, _, h, _ => by simp [fitsAll] at h
end

end Ty

end HairyCairoSpec.Improve
