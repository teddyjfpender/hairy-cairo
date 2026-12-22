import HairyCairoSpec.Refine.WriteOnce
import HairyCairoSpec.Sierra.Libfuncs.Enum
import HairyCairoSpec.Sierra.Libfuncs.Locals

/-! # What cells mean at a declared type

`AVal` is a value without addresses. `Reads W v t c` says that the cells `c`,
read at the declared type `t` through the memory of the view `W`, are the value
`v`. Pointers are followed. An address is never part of a value, and no
constructor can hold one.

* The declarations are a table (`Decls`), so a type may refer to itself.
* Reading is a relation, defined by recursion on the value. A value is a finite
  tree, so a cyclic structure in memory reads as nothing.
* `Reads.unique`: cells have at most one value.
* `Reads.overlap`, `Reads.append`: arrays may share cells with anything. No
  premise about allocation occurs in this file.
* `Reads.numeric`: only a type declared as a number reads as a number, so an
  address cannot pass for one.
* `read` is the executable version. `read_sound` and `read_complete` tie it to
  the relation.

This is the definition a contract about contents speaks of. Nothing here is a
contract, and no receipt or gate uses it.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra HairyCairoSpec.Refine.WriteOnce

/-! ## Values and declarations -/

/-- A value of a Sierra program, without addresses. -/
inductive AVal where
  /-- A number, in the range of its declared type. -/
  | num (x : Int)
  /-- A builtin pointer: how many cells it is past the one the call started with. -/
  | used (k : Nat)
  /-- A struct or tuple. Unit is the empty one. -/
  | struct (fields : List AVal)
  /-- Variant `k` of an enum and its payload. `false` is variant 0, `true` is variant 1. -/
  | variant (k : Nat) (payload : AVal)
  /-- A box is its contents. -/
  | box (contents : AVal)
  /-- An array is its elements. -/
  | arr (elements : List AVal)
  /-- Some numbers that belong together, such as an integer range or a product with its factors. -/
  | words (xs : List Int)
  /-- The null of a nullable pointer. -/
  | null
  /-- A nullable pointer that is not null. It is its contents. -/
  | full (contents : AVal)
  /-- Cells that hold no value yet. Nothing is said about them. -/
  | junk
  deriving Repr, Inhabited

/-- One declaration, with its members named by type id. -/
inductive Shape where
  /-- Integers `lo ≤ x < hi`, one cell. The field tells them apart. -/
  | num (lo hi : Int) (fits : hi - lo ≤ PRIME)
  /-- A pointer into a builtin or system segment, one cell. -/
  | cursor
  /-- The members in order. -/
  | struct (members : List Nat)
  /-- A selector, zero padding, then the payload. -/
  | enum (variants : List Nat) (few : variants.length ≤ 2 ^ 30)
  /-- A pointer to the contents. -/
  | box (contents : Nat)
  /-- A pointer to the first element and one past the last. -/
  | arr (element : Nat)
  /-- Integers of the ranges `lo ≤ x < hi`, one cell each, in ascending order if `sorted`. -/
  | words (ranges : List (Int × Int)) (sorted : Bool) (fits : ∀ r ∈ ranges, r.2 - r.1 ≤ PRIME)
  /-- Zero, or a pointer to the contents. -/
  | nullable (contents : Nat)
  /-- Cells without a value: a local before its first store. No signature may contain it. -/
  | junk

/-- A shape, with the promise of `NonZero` if the declaration makes it. -/
structure Node where
  /-- `NonZero`: some cell is not zero. -/
  nonzero : Bool
  /-- The type below the wrappers. -/
  shape : Shape

/-- The declared types of a program. -/
structure Decls where
  /-- The declaration of a type, or `none` if its contents cannot be stated. -/
  node : Nat → Option Node
  /-- The cells a value of the type occupies. -/
  size : Nat → Nat

/-- All that reading depends on besides the cells. -/
structure View where
  /-- The declared types. -/
  decls : Decls
  /-- The most cells an array or a builtin segment may have. -/
  cap : Nat
  /-- Where each builtin pointer of the call started, by type id. -/
  start : Nat → Option Felt
  /-- The memory. -/
  heap : Heap

/-- The selector cell of variant `k` of `n`. -/
def selector (n k : Nat) : Int := if n ≤ 2 then k else longSelector n k

/-- Each integer is in its range. -/
def InRanges : List (Int × Int) → List Int → Prop
  | [], [] => True
  | r :: rs, x :: xs => (r.1 ≤ x ∧ x < r.2) ∧ InRanges rs xs
  | _, _ => False

/-- No integer is above the next one. -/
def Ascending : List Int → Prop
  | x :: y :: xs => x ≤ y ∧ Ascending (y :: xs)
  | _ => True

instance : ∀ xs, Decidable (Ascending xs)
  | [] | [_] => .isTrue trivial
  | x :: y :: xs => @instDecidableAnd (x ≤ y) (Ascending (y :: xs)) _ (instDecidableAscending (y :: xs))

/-! ## Reading back -/

mutual
/-- **The cells `c` are the value `v` of the declared type `t`.** -/
def Reads (W : View) : AVal → Nat → Value → Prop
  | .num x, t, c => ∃ nz lo hi fits, W.decls.node t = some ⟨nz, .num lo hi fits⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = [Felt.ofInt x] ∧ lo ≤ x ∧ x < hi
  | .used k, t, c => ∃ nz p, W.decls.node t = some ⟨nz, .cursor⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ W.start t = some p ∧ c = [p + Felt.ofNat' k] ∧ k ≤ W.cap
  | .struct vs, t, c => ∃ nz ts gs, W.decls.node t = some ⟨nz, .struct ts⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = gs.flatten ∧ Shown W vs ts gs
  | .variant k v, t, c => ∃ nz ts few u g, W.decls.node t = some ⟨nz, .enum ts few⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ ts[k]? = some u ∧
      c = Felt.ofInt (selector ts.length k) :: (List.replicate (W.decls.size t - 1 - W.decls.size u) 0 ++ g) ∧
      Reads W v u g
  | .box v, t, c => ∃ nz u a g, W.decls.node t = some ⟨nz, .box u⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = [a] ∧ W.heap.read a (W.decls.size u) = some g ∧ Reads W v u g
  | .arr vs, t, c => ∃ nz u a b gs, W.decls.node t = some ⟨nz, .arr u⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = [a, b] ∧ 0 < W.decls.size u ∧ Holds W.heap (W.decls.size u) a b gs ∧
      gs.length * W.decls.size u ≤ W.cap ∧ Shown W vs (List.replicate gs.length u) gs
  | .words xs, t, c => ∃ nz rs sorted fits, W.decls.node t = some ⟨nz, .words rs sorted fits⟩ ∧
      c.length = W.decls.size t ∧ (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = xs.map Felt.ofInt ∧ InRanges rs xs ∧
      (sorted = true → Ascending xs)
  | .null, t, c => ∃ nz u, W.decls.node t = some ⟨nz, .nullable u⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = [0]
  | .full v, t, c => ∃ nz u a g, W.decls.node t = some ⟨nz, .nullable u⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = [a] ∧ a ≠ 0 ∧ W.heap.read a (W.decls.size u) = some g ∧ Reads W v u g
  | .junk, t, c => ∃ nz, W.decls.node t = some ⟨nz, .junk⟩ ∧ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0)
/-- Several values, their types and their groups of cells. -/
def Shown (W : View) : List AVal → List Nat → List Value → Prop
  | [], ts, gs => ts = [] ∧ gs = []
  | v :: vs, ts, gs => ∃ t ts' g gs', ts = t :: ts' ∧ gs = g :: gs' ∧ Reads W v t g ∧ Shown W vs ts' gs'
end

variable {W : View} {v w : AVal} {t u : Nat} {c g : Value} {vs ws : List AVal} {ts : List Nat} {gs hs : List Value}

@[simp] theorem Shown.nil : Shown W [] [] [] := by simp [Shown]

@[simp] theorem Shown.cons_iff : Shown W (v :: vs) (t :: ts) (g :: gs) ↔ Reads W v t g ∧ Shown W vs ts gs := by
  simp only [Shown, List.cons.injEq]
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩
    exact h
  · exact fun h => ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩

/-- A value has the cells of its type. -/
theorem Reads.length (h : Reads W v t c) : c.length = W.decls.size t := by
  cases v <;> simp only [Reads] at h
  · obtain ⟨_, _, _, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, _, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, _, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, _, _, _, h, _⟩ := h; exact h
  · obtain ⟨_, _, h, _⟩ := h; exact h

theorem Shown.lengths : ∀ {vs : List AVal} {ts : List Nat} {gs : List Value}, Shown W vs ts gs →
    vs.length = ts.length ∧ gs.map List.length = ts.map W.decls.size
  | [], _, _, h => by simp only [Shown] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | v :: vs, _, _, h => by
    simp only [Shown] at h
    obtain ⟨t, ts, g, gs, rfl, rfl, r, rest⟩ := h
    simp [r.length, rest.lengths.1, rest.lengths.2]

theorem Shown.append {ts' : List Nat} : ∀ {vs : List AVal} {ts : List Nat} {gs : List Value}, Shown W vs ts gs →
    Shown W ws ts' hs → Shown W (vs ++ ws) (ts ++ ts') (gs ++ hs)
  | [], _, _, h, h' => by simp only [Shown] at h; obtain ⟨rfl, rfl⟩ := h; exact h'
  | v :: vs, _, _, h, h' => by
    simp only [Shown] at h
    obtain ⟨t, ts, g, gs, rfl, rfl, r, rest⟩ := h
    exact Shown.cons_iff.mpr ⟨r, rest.append h'⟩

/-- The element, its type and its cells at one position. -/
theorem Shown.get : ∀ {vs : List AVal} {ts : List Nat} {gs : List Value}, Shown W vs ts gs →
    ∀ {i : Nat} {v : AVal}, vs[i]? = some v → ∃ t g, ts[i]? = some t ∧ gs[i]? = some g ∧ Reads W v t g
  | [], _, _, _, _, _, e => by simp at e
  | v :: vs, _, _, h, i, x, e => by
    simp only [Shown] at h
    obtain ⟨t, ts, g, gs, rfl, rfl, r, rest⟩ := h
    cases i with
    | zero => cases e; exact ⟨t, g, rfl, rfl, r⟩
    | succ i => simpa using rest.get (by simpa using e)

/-! ## One value -/

/-- Numbers of one declared range are told apart by their cell. -/
theorem ofInt_inj {lo hi x y : Int} (fits : hi - lo ≤ PRIME) (hx : lo ≤ x ∧ x < hi) (hy : lo ≤ y ∧ y < hi)
    (e : Felt.ofInt x = Felt.ofInt y) : x = y := by
  have e := congrArg Fin.val e
  rw [Felt.val_ofInt, Felt.val_ofInt] at e
  simp only [PRIME_eq] at *
  omega

theorem words_inj : ∀ {rs : List (Int × Int)} {xs ys : List Int}, (∀ r ∈ rs, r.2 - r.1 ≤ PRIME) → InRanges rs xs →
    InRanges rs ys → xs.map Felt.ofInt = ys.map Felt.ofInt → xs = ys
  | [], [], [], _, _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, fits, h, h', e => by
    simp only [List.map_cons, List.cons.injEq] at e
    rw [ofInt_inj (fits _ (List.mem_cons_self)) h.1 h'.1 e.1,
      words_inj (fun r m => fits r (List.mem_cons_of_mem _ m)) h.2 h'.2 e.2]
  | [], _ :: _, _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h, _ => h.elim

theorem selector_inj {n i j : Nat} (few : n ≤ 2 ^ 30) (hi : i < n) (hj : j < n)
    (e : Felt.ofInt (selector n i) = Felt.ofInt (selector n j)) : i = j := by
  have e := ofInt_inj (lo := 0) (hi := 2 ^ 32) (by rw [PRIME_eq]; decide)
    (by unfold selector longSelector; split <;> omega) (by unfold selector longSelector; split <;> omega) e
  unfold selector longSelector at e
  split at e <;> omega

private theorem flatten_inj : ∀ {gs hs : List Value}, gs.map List.length = hs.map List.length →
    gs.flatten = hs.flatten → gs = hs
  | [], [], _, _ => rfl
  | [], _ :: _, l, _ => by simp at l
  | _ :: _, [], l, _ => by simp at l
  | g :: gs, h :: hs, l, e => by
    simp only [List.map_cons, List.cons.injEq] at l
    simp only [List.flatten_cons] at e
    obtain ⟨same, rest⟩ := List.append_inj e l.1
    rw [same, flatten_inj l.2 rest]

mutual
/-- **Cells have at most one value at a type.** Nothing is assumed about where
memory was allocated. The bound keeps an array's length readable from its two
pointers. -/
theorem Reads.unique (field : W.cap < PRIME) : ∀ {v w : AVal} {t : Nat} {c : Value},
    Reads W v t c → Reads W w t c → v = w
  | .num x, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, lo, hi, fits, n, _, _, rfl, l, r⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false, Shape.num.injEq] at h'
    obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _, _, e, l', r'⟩ := h'
    rw [ofInt_inj fits ⟨l, r⟩ ⟨l', r'⟩ (List.cons.inj e).1]
  | .used k, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, p, n, _, _, s, rfl, le⟩ := h
    cases w <;> simp only [Reads, n, s, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false] at h'
    obtain ⟨_, _, _, _, _, rfl, e, le'⟩ := h'
    have e := congrArg Fin.val (add_left_cancel' (List.cons.inj e).1)
    rw [val_small (Nat.lt_of_le_of_lt le field), val_small (Nat.lt_of_le_of_lt le' field)] at e
    rw [e]
  | .struct vs, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, ts, gs, n, _, _, rfl, r⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false, Shape.struct.injEq] at h'
    obtain ⟨_, _, hs, ⟨_, rfl⟩, _, _, e, r'⟩ := h'
    obtain rfl := flatten_inj (r.lengths.2.trans r'.lengths.2.symm) e
    rw [Shown.unique field r r']
  | .variant k v, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, ts, few, u, g, n, _, _, at_, rfl, r⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false, Shape.enum.injEq] at h'
    obtain ⟨_, _, _, u', g', ⟨_, rfl⟩, _, _, at', e, r'⟩ := h'
    obtain ⟨s, tail⟩ := List.cons.inj e
    obtain rfl := selector_inj few (List.getElem?_eq_some_iff.mp at_).1 (List.getElem?_eq_some_iff.mp at').1 s
    cases at_.symm.trans at'
    obtain rfl := List.append_cancel_left tail
    rw [Reads.unique field r r']
  | .box v, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, u, a, g, n, _, _, rfl, m, r⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false, Shape.box.injEq] at h'
    obtain ⟨_, _, _, g', ⟨_, rfl⟩, _, _, e, m', r'⟩ := h'
    cases e
    cases m.symm.trans m'
    rw [Reads.unique field r r']
  | .arr vs, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, u, a, b, gs, n, _, _, rfl, pos, cells, le, r⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false, Shape.arr.injEq] at h'
    obtain ⟨_, _, _, _, hs, ⟨_, rfl⟩, _, _, e, _, cells', le', r'⟩ := h'
    cases e
    obtain rfl := cells.unique pos cells' (Nat.lt_of_le_of_lt le field) (Nat.lt_of_le_of_lt le' field)
    rw [Shown.unique field r r']
  | .words xs, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, rs, _, fits, n, _, _, rfl, r, _⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false, Shape.words.injEq] at h'
    obtain ⟨_, _, _, _, ⟨_, rfl, _⟩, _, _, e, r', _⟩ := h'
    rw [words_inj fits r r' e]
  | .null, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, u, n, _, _, rfl⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false] at h'
    · rfl
    · obtain ⟨_, _, _, _, _, _, _, e, ne, _⟩ := h'
      exact absurd (List.cons.inj e).1.symm ne
  | .full v, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, u, a, g, n, _, _, rfl, ne, m, r⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false, Shape.nullable.injEq] at h'
    · obtain ⟨_, _, _, _, _, e⟩ := h'
      exact absurd (List.cons.inj e).1 ne
    · obtain ⟨_, _, _, g', ⟨_, rfl⟩, _, _, e, _, m', r'⟩ := h'
      cases e
      cases m.symm.trans m'
      rw [Reads.unique field r r']
  | .junk, w, t, c, h, h' => by
    simp only [Reads] at h
    obtain ⟨_, n, _⟩ := h
    cases w <;> simp only [Reads, n, Option.some.injEq, Node.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false] at h'
    rfl
/-- The same for several values. -/
theorem Shown.unique (field : W.cap < PRIME) : ∀ {vs ws : List AVal} {ts : List Nat} {gs : List Value},
    Shown W vs ts gs → Shown W ws ts gs → vs = ws
  | [], ws, _, _, h, h' => by
    simp only [Shown] at h
    obtain ⟨rfl, rfl⟩ := h
    cases ws with
    | nil => rfl
    | cons => simp [Shown] at h'
  | v :: vs, ws, _, _, h, h' => by
    simp only [Shown] at h
    obtain ⟨t, ts, g, gs, rfl, rfl, r, rest⟩ := h
    cases ws with
    | nil => simp [Shown] at h'
    | cons w ws =>
      obtain ⟨r', rest'⟩ := Shown.cons_iff.mp h'
      rw [Reads.unique field r r', Shown.unique field rest rest']
end

/-! ## Arrays that share cells -/

/-- **Overlap cannot change a value.** Take two arrays of one element type, where
the second starts `i` elements into the first. Wherever both have an element, it
is the same one. This holds for any memory, whoever placed the arrays. -/
theorem Reads.overlap (field : W.cap < PRIME) {nz nz' : Bool} {t t' u i j : Nat} {a b b' : Felt} {x y : AVal}
    (first : W.decls.node t = some ⟨nz, .arr u⟩) (second : W.decls.node t' = some ⟨nz', .arr u⟩)
    (h : Reads W (.arr vs) t [a, b]) (h' : Reads W (.arr ws) t' [a + Felt.ofNat' (i * W.decls.size u), b'])
    (hx : vs[i + j]? = some x) (hy : ws[j]? = some y) : x = y := by
  simp only [Reads, first, second, Option.some.injEq, Node.mk.injEq, Shape.arr.injEq] at h h'
  obtain ⟨_, _, _, _, gs, ⟨_, rfl⟩, _, _, e, _, cells, _, r⟩ := h
  obtain ⟨_, _, _, _, hs, ⟨_, rfl⟩, _, _, e', _, cells', _, r'⟩ := h'
  cases e
  cases e'
  obtain ⟨_, g, p, q, r⟩ := r.get hx
  obtain ⟨_, g', p', q', r'⟩ := r'.get hy
  rw [List.getElem?_replicate] at p p'
  split at p <;> cases p
  split at p' <;> cases p'
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp q
  obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.mp q'
  have same := cells.1.get l
  have other := cells'.1.get l'
  rw [Felt.add_assoc', ← ofNat'_add, ← Nat.add_mul] at other
  rw [Option.some.inj (same.symm.trans other)] at r
  exact r.unique field r'

/-- **An append adds one element**, with no premise that its cells are fresh.
`stored` is what the code of `array_append` proves (`append_stored`). -/
theorem Reads.append {nz : Bool} {a b : Felt} {x : AVal} (node : W.decls.node t = some ⟨nz, .arr u⟩)
    (h : Reads W (.arr vs) t [a, b]) (stored : W.heap.read b (W.decls.size u) = some g) (r : Reads W x u g)
    (keep : nz = true → b + Felt.ofNat' (W.decls.size u) ≠ 0) (small : (vs.length + 1) * W.decls.size u ≤ W.cap) :
    Reads W (.arr (vs ++ [x])) t [a, b + Felt.ofNat' (W.decls.size u)] := by
  simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.arr.injEq] at h ⊢
  obtain ⟨_, _, _, _, gs, ⟨_, rfl⟩, len, _, e, pos, cells, _, rs⟩ := h
  cases e
  have count : vs.length = gs.length := by simpa using rs.lengths.1
  refine ⟨nz, _, a, _, gs ++ [g], ⟨rfl, rfl⟩, len, fun z => ⟨_, by simp, keep z⟩, rfl, pos, ?_, ?_, ?_⟩
  · refine ⟨Elems.append_iff.mpr ⟨cells.1, cells.2 ▸ stored, trivial⟩, ?_⟩
    rw [cells.2, Felt.add_assoc', ← ofNat'_add]
    simp [Nat.add_mul]
  · simpa [← count] using small
  · rw [List.length_append, List.length_singleton, ← List.replicate_append_replicate]
    exact rs.append (Shown.cons_iff.mpr ⟨r, Shown.nil⟩)

/-! ## An address is not a number -/

/-- **Only a type declared as a number reads as one.** -/
theorem Reads.numeric {x : Int} (h : Reads W (.num x) t c) :
    ∃ nz lo hi fits, W.decls.node t = some ⟨nz, .num lo hi fits⟩ ∧ lo ≤ x ∧ x < hi := by
  simp only [Reads] at h
  obtain ⟨_, _, _, _, n, _, _, _, l, r⟩ := h
  exact ⟨_, _, _, _, n, l, r⟩

/-- A declared box never reads as a number. -/
theorem box_not_number {nz : Bool} (node : W.decls.node t = some ⟨nz, .box u⟩) (x : Int) :
    ¬Reads W (.num x) t c := fun h => by
  obtain ⟨_, _, _, _, n, _⟩ := h.numeric
  cases node.symm.trans n

/-- Neither does a declared array. -/
theorem array_not_number {nz : Bool} (node : W.decls.node t = some ⟨nz, .arr u⟩) (x : Int) :
    ¬Reads W (.num x) t c := fun h => by
  obtain ⟨_, _, _, _, n, _⟩ := h.numeric
  cases node.symm.trans n

/-- Neither does a builtin pointer. -/
theorem cursor_not_number {nz : Bool} (node : W.decls.node t = some ⟨nz, .cursor⟩) (x : Int) :
    ¬Reads W (.num x) t c := fun h => by
  obtain ⟨_, _, _, _, n, _⟩ := h.numeric
  cases node.symm.trans n

/-! ## The executable reader -/

/-- Read each group of cells at its type. -/
def readAll (f : Nat → Value → Option AVal) : List Nat → List Value → Option (List AVal)
  | [], [] => some []
  | t :: ts, g :: gs => do return (← f t g) :: (← readAll f ts gs)
  | _, _ => none

/-- Consecutive elements from an address on. -/
def elements (H : Heap) (n : Nat) : Nat → Felt → Option (List Value)
  | 0, _ => some []
  | k + 1, a => do return (← H.read a n) :: (← elements H n k (a + Felt.ofNat' n))

/-- The variant a selector names, among `n`. It is `n` or a wrong index if there is none. -/
def variantOf (n : Nat) (s : Felt) : Nat := (List.range n).findIdx fun k => s == Felt.ofInt (selector n k)

/-- The integer from `lo` on that a cell holds. -/
def lift (lo : Int) (y : Felt) : Int := lo + ((y.val : Int) - lo) % PRIME

instance : ∀ rs xs, Decidable (InRanges rs xs)
  | [], [] => .isTrue trivial
  | [], _ :: _ | _ :: _, [] => .isFalse id
  | r :: rs, x :: xs => @instDecidableAnd (r.1 ≤ x ∧ x < r.2) (InRanges rs xs) _ (instDecidableInRanges rs xs)

/-- One shape. `f` reads what is inside. -/
def readShape (W : View) (f : Nat → Value → Option AVal) (t : Nat) : Shape → Value → Option AVal
  | .num lo hi _, [y] =>
    if lo + ((y.val : Int) - lo) % PRIME < hi then some (.num (lo + ((y.val : Int) - lo) % PRIME)) else none
  | .cursor, [y] => (W.start t).bind fun p => if (y - p).val ≤ W.cap then some (.used (y - p).val) else none
  | .struct ts, c =>
    if c = (splitBy (ts.map W.decls.size) c).flatten then
      (readAll f ts (splitBy (ts.map W.decls.size) c)).map .struct
    else none
  | .enum ts _, s :: rest => ts[variantOf ts.length s]?.bind fun u =>
    if s = Felt.ofInt (selector ts.length (variantOf ts.length s)) ∧
        rest.take (W.decls.size t - 1 - W.decls.size u) = List.replicate (W.decls.size t - 1 - W.decls.size u) 0 then
      (f u (rest.drop (W.decls.size t - 1 - W.decls.size u))).map (.variant (variantOf ts.length s))
    else none
  | .box u, [a] => (W.heap.read a (W.decls.size u)).bind fun g => (f u g).map .box
  | .arr u, [a, b] =>
    if 0 < W.decls.size u ∧ (b - a).val % W.decls.size u = 0 ∧ (b - a).val ≤ W.cap then
      (elements W.heap (W.decls.size u) ((b - a).val / W.decls.size u) a).bind fun gs =>
        (readAll f (List.replicate gs.length u) gs).map .arr
    else none
  | .words rs sorted _, c =>
    let xs := rs.zipWith (fun r => lift r.1) c
    if c = xs.map Felt.ofInt ∧ InRanges rs xs ∧ (sorted = true → Ascending xs) then some (.words xs) else none
  | .nullable u, [a] =>
    if a = 0 then some .null else (W.heap.read a (W.decls.size u)).bind fun g => (f u g).map .full
  | .junk, _ => some .junk
  | _, _ => none

private theorem nonzero_iff {nz : Bool} : (!nz || c.any (· != 0)) = true ↔ (nz = true → ∃ y ∈ c, y ≠ 0) := by
  cases nz <;> simp

/-- **Read cells back.** The first argument bounds the nesting of the value. -/
def read (W : View) : Nat → Nat → Value → Option AVal
  | 0, _, _ => none
  | fuel + 1, t, c => (W.decls.node t).bind fun node =>
    if c.length = W.decls.size t ∧ (!node.nonzero || c.any (· != 0)) = true then
      readShape W (read W fuel) t node.shape c
    else none

private theorem readAll_sound {f : Nat → Value → Option AVal} (ok : ∀ {t c v}, f t c = some v → Reads W v t c) :
    ∀ {ts : List Nat} {gs : List Value} {vs : List AVal}, readAll f ts gs = some vs → Shown W vs ts gs
  | [], [], _, h => by cases h; exact Shown.nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | t :: ts, g :: gs, _, h => by
    simp only [readAll, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    exact Shown.cons_iff.mpr ⟨ok hv, readAll_sound ok hvs⟩

private theorem elements_iff {H : Heap} {n : Nat} : ∀ {k : Nat} {a : Felt} {gs : List Value},
    elements H n k a = some gs ↔ Elems H n a gs ∧ gs.length = k
  | 0, _, gs => by
    simp only [elements, Option.some.injEq]
    exact ⟨fun h => h ▸ ⟨trivial, rfl⟩, fun h => (List.eq_nil_of_length_eq_zero h.2).symm⟩
  | k + 1, a, gs => by
    simp only [elements, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      elements_iff]
    constructor
    · rintro ⟨g, hg, gs, ⟨cells, len⟩, rfl⟩
      exact ⟨⟨hg, cells⟩, by simp [len]⟩
    · rintro ⟨cells, len⟩
      cases gs with
      | nil => cases len
      | cons g gs => exact ⟨g, cells.1, gs, ⟨cells.2, Nat.succ.inj len⟩, rfl⟩

private theorem ofInt_back (lo : Int) (y : Felt) : y = Felt.ofInt (lo + ((y.val : Int) - lo) % PRIME) := by
  apply Fin.ext
  rw [Felt.val_ofInt]
  have := y.isLt
  generalize y.val = Y at *
  simp only [PRIME_eq] at *
  omega

private theorem residue {lo hi x : Int} (fits : hi - lo ≤ PRIME) (l : lo ≤ x) (r : x < hi) :
    lo + (((Felt.ofInt x).val : Int) - lo) % PRIME = x := by
  rw [Felt.val_ofInt]
  simp only [PRIME_eq] at *
  omega

private theorem distance (a b : Felt) : a + Felt.ofNat' (b - a).val = b := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_sub]
  have := a.isLt
  have := b.isLt
  generalize a.val = x at *
  generalize b.val = y at *
  simp only [PRIME_eq] at *
  omega

private theorem readShape_sound {f : Nat → Value → Option AVal} (ok : ∀ {t c v}, f t c = some v → Reads W v t c)
    {nz : Bool} {s : Shape} (node : W.decls.node t = some ⟨nz, s⟩) (len : c.length = W.decls.size t)
    (keep : nz = true → ∃ y ∈ c, y ≠ 0) (h : readShape W f t s c = some v) : Reads W v t c := by
  unfold readShape at h
  split at h
  · next lo hi fits y =>
    split at h <;> cases h
    next small =>
    simp only [Reads]
    refine ⟨nz, lo, hi, fits, node, len, keep, congrArg (fun z => [z]) (ofInt_back lo y), ?_, small⟩
    have := Int.emod_nonneg ((y.val : Int) - lo) (b := PRIME) (by rw [PRIME_eq]; decide)
    omega
  · next y =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p, start, h⟩ := h
    split at h <;> cases h
    next le =>
    simp only [Reads]
    exact ⟨nz, p, node, len, keep, start, by rw [distance], le⟩
  · next ts =>
    split at h
    · next split =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨vs, all, rfl⟩ := h
      simp only [Reads]
      exact ⟨nz, ts, _, node, len, keep, split, readAll_sound ok all⟩
    · cases h
  · next ts few s rest =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨u, at_, h⟩ := h
    split at h
    · next good =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨w, inner, rfl⟩ := h
      simp only [Reads]
      refine ⟨nz, ts, few, u, _, node, len, keep, at_, ?_, ok inner⟩
      rw [← good.1, ← good.2, List.take_append_drop]
    · cases h
  · next u a =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, cells, w, inner, rfl⟩ := h
    simp only [Reads]
    exact ⟨nz, u, a, g, node, len, keep, rfl, cells, ok inner⟩
  · next u a b =>
    split at h
    · next good =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨gs, cells, vs, inner, rfl⟩ := h
      obtain ⟨cells, count⟩ := elements_iff.mp cells
      have whole : gs.length * W.decls.size u = (b - a).val := by
        rw [count]
        exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero good.2.1)
      simp only [Reads]
      exact ⟨nz, u, a, b, gs, node, len, keep, rfl, good.1, ⟨cells, by rw [whole, distance]⟩, whole ▸ good.2.2,
        readAll_sound ok inner⟩
    · cases h
  · next rs sorted fits =>
    simp only at h
    split at h <;> cases h
    next good =>
    simp only [Reads]
    exact ⟨nz, rs, sorted, fits, node, len, keep, good⟩
  · next u a =>
    split at h
    · next zero =>
      cases h
      simp only [Reads]
      exact ⟨nz, u, node, len, keep, by rw [zero]⟩
    · next ne =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨g, cells, w, inner, rfl⟩ := h
      simp only [Reads]
      exact ⟨nz, u, a, g, node, len, keep, rfl, ne, cells, ok inner⟩
  · cases h
    simp only [Reads]
    exact ⟨nz, node, len, keep⟩
  · cases h

/-- **What the reader returns is the value of the cells.** -/
theorem read_sound : ∀ {fuel t : Nat} {c : Value} {v : AVal}, read W fuel t c = some v → Reads W v t c
  | 0, _, _, _, h => by cases h
  | fuel + 1, t, c, v, h => by
    simp only [read, Option.bind_eq_some_iff] at h
    obtain ⟨node, n, h⟩ := h
    split at h
    · next good => exact readShape_sound read_sound n good.1 (nonzero_iff.mp good.2) h
    · cases h

theorem split_flatten : ∀ {gs : List Value}, splitBy (gs.map List.length) gs.flatten = gs
  | [] => rfl
  | g :: gs => by simp [splitBy, split_flatten]

private theorem variantOf_selector {n k : Nat} (few : n ≤ 2 ^ 30) (small : k < n) :
    variantOf n (Felt.ofInt (selector n k)) = k := by
  refine (List.findIdx_eq (by simpa using small)).mpr ⟨by simp, fun j lt => ?_⟩
  rw [List.getElem_range, beq_eq_false_iff_ne]
  exact fun e => Nat.ne_of_gt lt (selector_inj few small (Nat.lt_trans lt small) e)

private theorem lift_back : ∀ {rs : List (Int × Int)} {xs : List Int}, (∀ r ∈ rs, r.2 - r.1 ≤ PRIME) → InRanges rs xs →
    rs.zipWith (fun r => lift r.1) (xs.map Felt.ofInt) = xs
  | [], [], _, _ => rfl
  | r :: rs, x :: xs, fits, h => by
    rw [List.map_cons, List.zipWith_cons_cons, lift_back (fun r m => fits r (List.mem_cons_of_mem _ m)) h.2, lift,
      residue (fits r List.mem_cons_self) h.1.1 h.1.2]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

mutual
/-- **The reader finds every value**, given enough fuel. -/
theorem read_complete (field : W.cap < PRIME) : ∀ {v : AVal} {t : Nat} {c : Value}, Reads W v t c →
    ∃ n, ∀ m, n ≤ m → read W m t c = some v
  | .num x, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, lo, hi, fits, n, len, keep, rfl, l, r⟩ := h
    refine ⟨1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
    simp only [read, n, Option.bind_some, readShape, residue fits l r]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩, ite_eq_left r]
  | .used k, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, p, n, len, keep, start, rfl, le⟩ := h
    refine ⟨1, fun m l => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
    simp only [read, n, Option.bind_some, readShape, start, add_sub_self, val_small (Nat.lt_of_le_of_lt le field)]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩, ite_eq_left le]
  | .struct vs, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, ts, gs, n, len, keep, rfl, r⟩ := h
    obtain ⟨k, all⟩ := readAll_complete field r
    refine ⟨k + 1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 k) le)
    simp only [read, n, Option.bind_some, readShape, ← r.lengths.2, split_flatten, ite_true,
      all m (Nat.le_of_succ_le_succ le), Option.map_some]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩]
  | .variant i v, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, ts, few, u, g, n, len, keep, at_, rfl, r⟩ := h
    obtain ⟨k, inner⟩ := read_complete field r
    refine ⟨k + 1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 k) le)
    simp only [read, n, Option.bind_some, readShape, variantOf_selector few (List.getElem?_eq_some_iff.mp at_).1, at_]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩, ite_eq_left ⟨trivial, List.take_left' List.length_replicate⟩,
      List.drop_left' List.length_replicate, inner m (Nat.le_of_succ_le_succ le), Option.map_some]
  | .box v, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, u, a, g, n, len, keep, rfl, cells, r⟩ := h
    obtain ⟨k, inner⟩ := read_complete field r
    refine ⟨k + 1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 k) le)
    simp only [read, n, Option.bind_some, readShape, cells, inner m (Nat.le_of_succ_le_succ le), Option.map_some]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩]
  | .arr vs, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, u, a, b, gs, n, len, keep, rfl, pos, ⟨cells, rfl⟩, le', r⟩ := h
    obtain ⟨k, all⟩ := readAll_complete field r
    refine ⟨k + 1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 k) le)
    simp only [read, n, Option.bind_some, readShape, add_sub_self, val_small (Nat.lt_of_le_of_lt le' field),
      Nat.mul_div_cancel _ pos, elements_iff.mpr ⟨cells, rfl⟩, all m (Nat.le_of_succ_le_succ le), Option.map_some]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩, ite_eq_left ⟨pos, Nat.mul_mod_left .., le'⟩]
  | .words xs, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, rs, sorted, fits, n, len, keep, rfl, r, asc⟩ := h
    refine ⟨1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
    simp only [read, n, Option.bind_some, readShape, lift_back fits r]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩, ite_eq_left ⟨trivial, r, asc⟩]
  | .null, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, u, n, len, keep, rfl⟩ := h
    refine ⟨1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
    simp only [read, n, Option.bind_some, readShape, ite_true]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩]
  | .full v, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, u, a, g, n, len, keep, rfl, ne, cells, r⟩ := h
    obtain ⟨k, inner⟩ := read_complete field r
    refine ⟨k + 1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 k) le)
    simp only [read, n, Option.bind_some, readShape, cells, inner m (Nat.le_of_succ_le_succ le), Option.map_some]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩, ite_eq_right ne]
  | .junk, t, c, h => by
    simp only [Reads] at h
    obtain ⟨_, n, len, keep⟩ := h
    refine ⟨1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
    simp only [read, n, Option.bind_some, readShape]
    rw [ite_eq_left ⟨len, nonzero_iff.mpr keep⟩]
/-- The same for several values. -/
theorem readAll_complete (field : W.cap < PRIME) : ∀ {vs : List AVal} {ts : List Nat} {gs : List Value},
    Shown W vs ts gs → ∃ n, ∀ m, n ≤ m → readAll (read W m) ts gs = some vs
  | [], _, _, h => by
    simp only [Shown] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, fun _ _ => rfl⟩
  | v :: vs, _, _, h => by
    simp only [Shown] at h
    obtain ⟨t, ts, g, gs, rfl, rfl, r, rest⟩ := h
    obtain ⟨i, one⟩ := read_complete field r
    obtain ⟨j, all⟩ := readAll_complete field rest
    refine ⟨max i j, fun m le => ?_⟩
    simp [readAll, one m (Nat.le_trans (Nat.le_max_left ..) le), all m (Nat.le_trans (Nat.le_max_right ..) le)]
end

end HairyCairoSpec.Refine.Contents
