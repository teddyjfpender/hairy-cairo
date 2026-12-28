import HairyCairoSpec.Refine.OwnershipToken

/-! # Which append tokens a typed value carries

A `Shape` is the part of a Sierra type that matters for array ownership. A
`Word` is one cell of a value together with the allocations it is derived
from. `Has H k own s ws ts` says that before step `k` the words `ws` are a
value of shape `s` that carries exactly the tokens `ts`:

* an owned array carries one token, whose allocation its end pointer is
  derived from and whose `stop` is the value of that pointer, and the tokens
  of its elements, read from the heap;
* a snapshot is the same value with `own = false`: it carries no token
  (`Has.unowned`), so it has no right to append;
* in both cases every cell of the buffer is `Settled`: a runner cell or a cell
  an earlier step read. Reading it can therefore take no right away.

Boxes, structs and enums carry the tokens of what they hold. `Shape.linear`
says a shape can carry a token; a value of any other shape carries none
(`Has.free`).

A `Flow` is the ownership meaning of an operation that neither allocates an
array nor appends: input and output shapes, a relation between input and
output words, and a proof that the outputs carry no token the inputs did not.
The proof is part of the structure, so an operation that would copy a right
is not a `Flow`: `Flow.no_array_dup` refuses `dup` of an array, for every
element shape, and `Flow.no_snapshot_append` refuses turning a snapshot back
into an array.
-/

namespace HairyCairoSpec.Refine.Ownership.Composed

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

/-! ## Words -/

/-- One cell of a value: its contents and the allocations it is derived from. -/
structure Word where
  /-- The contents. -/
  val : Felt
  /-- The allocations the contents point into, by derivation. -/
  owner : Nat → Prop

/-- `w'` has the contents of `w` and at least its provenance. -/
def Word.Le (w w' : Word) : Prop := w'.val = w.val ∧ ∀ i, w.owner i → w'.owner i

/-- Word by word. -/
inductive Les : List Word → List Word → Prop
  /-- No words. -/
  | nil : Les [] []
  /-- One more word. -/
  | cons {w w' : Word} {ws ws' : List Word} : w.Le w' → Les ws ws' → Les (w :: ws) (w' :: ws')

/-- The word in memory cell `c`. -/
def heapWord (H : Heap) (c : Nat) : Word := ⟨(H.mem c).getD 0, fun i => H.Derives i c⟩

/-- The `n` words from cell `a`. -/
def heapWords (H : Heap) (a n : Nat) : List Word := (List.range' a n).map (heapWord H)

theorem heapWords_length (H : Heap) (a n : Nat) : (heapWords H a n).length = n := by simp [heapWords]

theorem Word.Le.refl (w : Word) : w.Le w := ⟨rfl, fun _ h => h⟩

theorem Les.refl : ∀ ws : List Word, Les ws ws
  | [] => .nil
  | w :: ws => .cons (.refl w) (Les.refl ws)

theorem Les.trans {x y z : List Word} (h : Les x y) (g : Les y z) : Les x z := by
  induction h generalizing z with
  | nil => exact g
  | cons w _ ih =>
    cases g with
    | cons w' g => exact .cons ⟨w'.1.trans w.1, fun i o => w'.2 i (w.2 i o)⟩ (ih g)

theorem Les.length {ws ws' : List Word} (h : Les ws ws') : ws'.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Les.append {a a' b b' : List Word} (h : Les a a') (g : Les b b') : Les (a ++ b) (a' ++ b') := by
  induction h with
  | nil => exact g
  | cons w _ ih => exact .cons w ih

theorem Les.split : ∀ {a b ws : List Word}, Les (a ++ b) ws → ∃ a' b', ws = a' ++ b' ∧ Les a a' ∧ Les b b'
  | [], _, ws, h => ⟨[], ws, rfl, .nil, h⟩
  | _ :: _, _, _, .cons w h => by
    obtain ⟨a', b', rfl, ha, hb⟩ := Les.split h
    exact ⟨_ :: a', b', rfl, .cons w ha, hb⟩

/-- `Les`, from its elements. -/
theorem Les.of_getElem : ∀ {ws ws' : List Word} (_ : ws'.length = ws.length)
    (_ : ∀ j (h : j < ws.length) (h' : j < ws'.length), ws[j].Le ws'[j]), Les ws ws'
  | [], [], _, _ => .nil
  | w :: ws, w' :: ws', len, h =>
    .cons (h 0 (by simp) (by simp)) (.of_getElem (by simpa using len) fun j hj hj' =>
      h (j + 1) (by simpa using hj) (by simpa using hj'))
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

/-! ## Shapes -/

/-- The ownership structure of a type. -/
inductive Shape where
  /-- `n` cells that carry no right: numbers, builtin pointers, addresses. -/
  | word (n : Nat)
  /-- `Array<T>`: a start and an end pointer. -/
  | array (elem : Shape)
  /-- `Snapshot<T>`: the cells of `T` without its rights. -/
  | snap (t : Shape)
  /-- `Box<T>`: one pointer to the cells of `T`. -/
  | box (t : Shape)
  /-- Two consecutive values. -/
  | pair (a b : Shape)
  /-- No value. -/
  | void
  /-- An enum: this selector, `pad` cells and the payload, or one of the rest. -/
  | variant (sel : Felt) (pad : Nat) (t rest : Shape)
  deriving DecidableEq, Repr

namespace Shape

/-- Number of cells. -/
def size : Shape → Nat
  | word n => n
  | array _ => 2
  | snap t => t.size
  | box _ => 1
  | pair a b => a.size + b.size
  | void => 0
  | variant _ pad t _ => 1 + pad + t.size

/-- A value of this shape may carry an append right. -/
def linear : Shape → Bool
  | word _ | snap _ | void => false
  | array _ => true
  | box t => t.linear
  | pair a b => a.linear || b.linear
  | variant _ _ t rest => t.linear || rest.linear

/-- The shape itself, or its snapshot. -/
def view (own : Bool) (t : Shape) : Shape := if own then t else snap t

/-- The fields of a struct. -/
def fields : List Shape → Shape
  | [] => word 0
  | t :: ts => pair t (fields ts)

/-- One enum variant: selector, padding and payload. -/
abbrev Case := Felt × Nat × Shape

/-- The variants of an enum. -/
def cases : List Case → Shape
  | [] => void
  | (sel, pad, t) :: vs => variant sel pad t (cases vs)

end Shape

/-- The tokens of `cnt` elements. -/
def tokensOf (cnt : Nat) (of : Nat → List Token) : List Token := (List.range cnt).flatMap of

/-- **A typed value and its tokens** before step `k`. With `own = false` the
value is seen through a snapshot. -/
def Has (H : Heap) (k : Nat) : Shape → Bool → List Word → List Token → Prop
  | .word n, _, ws, ts => ws.length = n ∧ ts = []
  | .array t, own, ws, ts => ∃ s e cnt of, ws = [s, e] ∧ e.val.val = s.val.val + cnt * t.size ∧
      (∀ c, s.val.val ≤ c → c < e.val.val → H.Settled k c) ∧
      (∀ j, j < cnt → Has H k t own (heapWords H (s.val.val + j * t.size) t.size) (of j)) ∧
      match own with
      | true => ∃ i, e.owner i ∧ ts = ⟨i, e.val.val⟩ :: tokensOf cnt of
      | false => ts = []
  | .snap t, _, ws, ts => Has H k t false ws ts
  | .box t, own, ws, ts => ∃ p, ws = [p] ∧
      (∀ c, p.val.val ≤ c → c < p.val.val + t.size → H.Settled k c) ∧
      Has H k t own (heapWords H p.val.val t.size) ts
  | .pair a b, own, ws, ts => ∃ u v tu tv, ws = u ++ v ∧ ts = tu ++ tv ∧ Has H k a own u tu ∧
      Has H k b own v tv
  | .void, _, _, _ => False
  | .variant sel pad t rest, own, ws, ts => ws.length = 1 + pad + t.size ∧
      ((∃ hd gap v, ws = hd :: (gap ++ v) ∧ hd.val = sel ∧ gap.length = pad ∧ Has H k t own v ts) ∨
        Has H k rest own ws ts)

variable {H : Heap} {k k' : Nat} {own : Bool} {s t : Shape} {ws ws' : List Word} {ts : List Token}

theorem tokensOf_nil {cnt : Nat} {of : Nat → List Token} (h : ∀ j, j < cnt → of j = []) :
    tokensOf cnt of = [] := by
  simp only [tokensOf, List.flatMap_eq_nil_iff, List.mem_range]
  exact h

theorem Has.length (h : Has H k s own ws ts) : ws.length = s.size := by
  induction s generalizing own ws ts with
  | word n => exact h.1
  | array t => obtain ⟨_, _, _, _, rfl, _⟩ := h; rfl
  | snap t ih => exact ih h
  | box t => obtain ⟨_, rfl, _⟩ := h; rfl
  | pair a b iha ihb =>
    obtain ⟨u, v, _, _, rfl, _, hu, hv⟩ := h
    simp [Shape.size, iha hu, ihb hv]
  | void => exact h.elim
  | variant => exact h.1

/-- A value keeps its shape and tokens as the run goes on. -/
theorem Has.mono (h : Has H k s own ws ts) (le : k ≤ k') : Has H k' s own ws ts := by
  induction s generalizing own ws ts with
  | word n => exact h
  | array t ih =>
    obtain ⟨s, e, cnt, of, e1, e2, read, el, rights⟩ := h
    exact ⟨s, e, cnt, of, e1, e2, fun c a b => (read c a b).mono le, fun j hj => ih (el j hj), rights⟩
  | snap t ih => exact ih (own := false) h
  | box t ih =>
    obtain ⟨p, e, read, h⟩ := h
    exact ⟨p, e, fun c a b => (read c a b).mono le, ih h⟩
  | pair a b iha ihb =>
    obtain ⟨u, v, tu, tv, e1, e2, hu, hv⟩ := h
    exact ⟨u, v, tu, tv, e1, e2, iha hu, ihb hv⟩
  | void => exact h
  | variant sel pad t rest iht ihr =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨hd, gap, v, e, a, b, h⟩ | h
    · exact .inl ⟨hd, gap, v, e, a, b, iht h⟩
    · exact .inr (ihr h)

/-- A copy with at least the provenance is the same value. -/
theorem Has.le (h : Has H k s own ws ts) (g : Les ws ws') : Has H k s own ws' ts := by
  induction s generalizing own ws ws' ts with
  | word n => exact ⟨g.length.trans h.1, h.2⟩
  | array t =>
    obtain ⟨s, e, cnt, of, rfl, e2, read, el, rights⟩ := h
    cases g with
    | cons ls g =>
      cases g with
      | cons le g =>
        cases g
        refine ⟨_, _, cnt, of, rfl, by rw [le.1, ls.1]; exact e2, by rw [le.1, ls.1]; exact read,
          by rw [ls.1]; exact el, ?_⟩
        cases own
        · exact rights
        · obtain ⟨i, d, e⟩ := rights
          exact ⟨i, le.2 i d, by rw [le.1]; exact e⟩
  | snap t ih => exact ih (own := false) h g
  | box t =>
    obtain ⟨p, rfl, read, h⟩ := h
    cases g with
    | cons lp g =>
      cases g
      exact ⟨_, rfl, by rw [lp.1]; exact read, by rw [lp.1]; exact h⟩
  | pair a b iha ihb =>
    obtain ⟨u, v, tu, tv, rfl, e2, hu, hv⟩ := h
    obtain ⟨u', v', rfl, gu, gv⟩ := g.split
    exact ⟨u', v', tu, tv, rfl, e2, iha hu gu, ihb hv gv⟩
  | void => exact h
  | variant sel pad t rest iht ihr =>
    refine ⟨g.length.trans h.1, ?_⟩
    rcases h.2 with ⟨hd, gap, v, rfl, a, b, h⟩ | h
    · cases g with
      | cons lh g =>
        obtain ⟨gap', v', rfl, gg, gv⟩ := g.split
        exact .inl ⟨_, gap', v', rfl, lh.1.trans a, gg.length.trans b, iht h gv⟩
    · exact .inr (ihr h g)

/-- **A snapshot carries no append right.** -/
theorem Has.unowned (h : Has H k s false ws ts) : ts = [] := by
  induction s generalizing ws ts with
  | word n => exact h.2
  | array t => obtain ⟨_, _, _, _, _, _, _, _, e⟩ := h; exact e
  | snap t ih => exact ih h
  | box t ih => obtain ⟨_, _, _, h⟩ := h; exact ih h
  | pair a b iha ihb =>
    obtain ⟨_, _, _, _, _, rfl, hu, hv⟩ := h
    simp [iha hu, ihb hv]
  | void => exact h.elim
  | variant _ _ _ _ iht ihr =>
    rcases h.2 with ⟨_, _, _, _, _, _, h⟩ | h
    · exact iht h
    · exact ihr h

/-- **A shape without arrays carries no append right.** -/
theorem Has.free (nl : s.linear = false) (h : Has H k s own ws ts) : ts = [] := by
  induction s generalizing own ws ts with
  | word n => exact h.2
  | array t => simp [Shape.linear] at nl
  | snap t => exact Has.unowned (s := t) h
  | box t ih => obtain ⟨_, _, _, h⟩ := h; exact ih nl h
  | pair a b iha ihb =>
    simp only [Shape.linear, Bool.or_eq_false_iff] at nl
    obtain ⟨_, _, _, _, _, rfl, hu, hv⟩ := h
    simp [iha nl.1 hu, ihb nl.2 hv]
  | void => exact h.elim
  | variant _ _ _ _ iht ihr =>
    simp only [Shape.linear, Bool.or_eq_false_iff] at nl
    rcases h.2 with ⟨_, _, _, _, _, _, h⟩ | h
    · exact iht nl.1 h
    · exact ihr nl.2 h

/-- Every value has a snapshot. -/
theorem Has.snapshot (h : Has H k s own ws ts) : Has H k s false ws [] := by
  induction s generalizing own ws ts with
  | word n => exact ⟨h.1, rfl⟩
  | array t ih =>
    obtain ⟨s, e, cnt, of, e1, e2, read, el, _⟩ := h
    exact ⟨s, e, cnt, fun _ => [], e1, e2, read, fun j hj => ih (el j hj), rfl⟩
  | snap t ih => exact ih (own := false) h
  | box t ih => obtain ⟨p, e, read, h⟩ := h; exact ⟨p, e, read, ih h⟩
  | pair a b iha ihb =>
    obtain ⟨u, v, _, _, e, _, hu, hv⟩ := h
    exact ⟨u, v, [], [], e, rfl, iha hu, ihb hv⟩
  | void => exact h
  | variant _ _ _ _ iht ihr =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨hd, gap, v, e, a, b, h⟩ | h
    · exact .inl ⟨hd, gap, v, e, a, b, iht h⟩
    · exact .inr (ihr h)

theorem Has.view_iff {o : Bool} : Has H k (s.view o) true ws ts ↔ Has H k s o ws ts := by
  cases o <;> exact Iff.rfl

/-! ## Lists of values -/

/-- Values of these shapes, carrying together the tokens `ts`. -/
def HasAll (H : Heap) (k : Nat) : List Shape → List (List Word) → List Token → Prop
  | [], [], ts => ts = []
  | s :: ss, w :: ws, ts => ∃ a b, ts = a ++ b ∧ Has H k s true w a ∧ HasAll H k ss ws b
  | _, _, _ => False

variable {ss : List Shape} {vs vs' : List (List Word)}

theorem HasAll.one {w : List Word} : HasAll H k [s] [w] ts ↔ Has H k s true w ts := by
  constructor
  · rintro ⟨a, b, rfl, h, rfl⟩; simpa using h
  · exact fun h => ⟨ts, [], by simp, h, rfl⟩

theorem HasAll.length (h : HasAll H k ss vs ts) : vs.length = ss.length := by
  induction ss generalizing vs ts with
  | nil => cases vs with
    | nil => rfl
    | cons => exact h.elim
  | cons s ss ih => cases vs with
    | nil => exact h.elim
    | cons v vs => obtain ⟨_, _, _, _, h⟩ := h; simp [ih h]

theorem HasAll.mono (h : HasAll H k ss vs ts) (le : k ≤ k') : HasAll H k' ss vs ts := by
  induction ss generalizing vs ts with
  | nil => cases vs <;> exact h
  | cons s ss ih => cases vs with
    | nil => exact h
    | cons v vs => obtain ⟨a, b, e, hv, h⟩ := h; exact ⟨a, b, e, hv.mono le, ih h⟩

/-- Values, each copied with at least its provenance. -/
inductive Copies : List (List Word) → List (List Word) → Prop
  /-- No values. -/
  | nil : Copies [] []
  /-- One more value. -/
  | cons {w w' : List Word} {ws ws' : List (List Word)} : Les w w' → Copies ws ws' →
      Copies (w :: ws) (w' :: ws')

theorem Copies.refl : ∀ vs : List (List Word), Copies vs vs
  | [] => .nil
  | v :: vs => .cons (.refl v) (.refl vs)

theorem HasAll.le (h : HasAll H k ss vs ts) (g : Copies vs vs') : HasAll H k ss vs' ts := by
  induction g generalizing ss ts with
  | nil => exact h
  | cons lw _ ih => cases ss with
    | nil => exact h.elim
    | cons s ss => obtain ⟨a, b, e, hv, h⟩ := h; exact ⟨a, b, e, hv.le lw, ih h⟩

theorem HasAll.append {ss' : List Shape} {ts' : List Token} (h : HasAll H k ss vs ts)
    (h' : HasAll H k ss' vs' ts') : HasAll H k (ss ++ ss') (vs ++ vs') (ts ++ ts') := by
  induction ss generalizing vs ts with
  | nil => cases vs with
    | nil => cases h; exact h'
    | cons => exact h.elim
  | cons s ss ih => cases vs with
    | nil => exact h.elim
    | cons v vs =>
      obtain ⟨a, b, rfl, hv, h⟩ := h
      exact ⟨a, b ++ ts', by simp, hv, ih h⟩

theorem HasAll.split {ss' : List Shape} (len : vs.length = ss.length)
    (h : HasAll H k (ss ++ ss') (vs ++ vs') ts) :
    ∃ a b, ts = a ++ b ∧ HasAll H k ss vs a ∧ HasAll H k ss' vs' b := by
  induction ss generalizing vs ts with
  | nil =>
    have : vs = [] := List.length_eq_zero_iff.mp len
    subst this
    exact ⟨[], ts, rfl, rfl, h⟩
  | cons s ss ih => cases vs with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨a, b, rfl, hv, h⟩ := h
      obtain ⟨c, d, rfl, h1, h2⟩ := ih (by simpa using len) h
      exact ⟨a ++ c, d, by simp, ⟨a, c, rfl, hv, h1⟩, h2⟩

/-! ## Operations that move rights -/

/-- **The ownership meaning of an operation that neither allocates an array
nor appends.** `rel H k ws b os`: at step `k`, when the operation has left
through branch `b`, the outputs are `os`. The proof `sound` is part of the
data: the outputs of a branch carry only tokens the inputs carried, each at
most once. -/
structure Flow where
  /-- Input shapes. -/
  ins : List Shape
  /-- Output shapes, per branch. -/
  outs : List (List Shape)
  /-- Which outputs an execution may leave. -/
  rel : Heap → Nat → List (List Word) → Nat → List (List Word) → Prop
  /-- No right is created or copied. -/
  sound : ∀ {H : Heap} {k : Nat} {ws : List (List Word)} {b : Nat} {os : List (List Word)}
    {ss : List Shape} {ts : List Token}, HasAll H k ins ws ts → rel H k ws b os →
      outs[b]? = some ss → ∃ ts' lost, HasAll H k ss os ts' ∧ ts.Perm (ts' ++ lost)

namespace Flow

/-- Arithmetic, comparisons, constants, drops: the outputs are plain cells. -/
def plain (ins : List Shape) (outs : List (List Nat)) : Flow where
  ins := ins
  outs := outs.map (·.map Shape.word)
  rel _ _ _ b os := ∀ ns, outs[b]? = some ns → os.map List.length = ns
  sound {H k ws b os ss ts} _ r eq := by
    rw [List.getElem?_map, Option.map_eq_some_iff] at eq
    obtain ⟨ns, hb, rfl⟩ := eq
    refine ⟨[], ts, ?_, .refl _⟩
    have := r ns hb
    subst this
    clear r hb
    induction os with
    | nil => rfl
    | cons o os ih => exact ⟨[], [], rfl, ⟨rfl, rfl⟩, ih⟩

/-- Moves: `store_temp`, `store_local`, `rename` and jumps. -/
def keep (ss : List Shape) : Flow where
  ins := ss
  outs := [ss]
  rel _ _ ws _ os := Copies ws os
  sound {_ _ _ b _ _ ts} h r eq := by
    cases b <;> simp at eq
    subst eq
    exact ⟨ts, [], h.le r, by simp⟩

/-- `dup<T>`, only for a shape that carries no right. -/
def dup (t : Shape) (nl : t.linear = false) : Flow where
  ins := [t]
  outs := [[t, t]]
  rel _ _ ws _ os := ∃ w a b, ws = [w] ∧ os = [a, b] ∧ Les w a ∧ Les w b
  sound {_ _ _ b _ _ _} h r eq := by
    cases b <;> simp at eq
    subst eq
    obtain ⟨w, a, b, rfl, rfl, la, lb⟩ := r
    have h := HasAll.one.mp h
    have e := h.free nl
    subst e
    exact ⟨[], [], ⟨[], [], rfl, h.le la, HasAll.one.mpr (h.le lb)⟩, .refl _⟩

/-- `snapshot_take<T>`: the value keeps its rights and the snapshot has none. -/
def snapshot (t : Shape) : Flow where
  ins := [t]
  outs := [[t, .snap t]]
  rel _ _ ws _ os := ∃ w a b, ws = [w] ∧ os = [a, b] ∧ Les w a ∧ Les w b
  sound {_ _ _ b _ _ ts} h r eq := by
    cases b <;> simp at eq
    subst eq
    obtain ⟨w, a, b, rfl, rfl, la, lb⟩ := r
    have h := HasAll.one.mp h
    exact ⟨ts, [], ⟨ts, [], by simp, h.le la, HasAll.one.mpr (h.snapshot.le lb)⟩, by simp⟩

/-- `into_box<T>`: the box's cells hold the value and have been written. -/
def intoBox (t : Shape) : Flow where
  ins := [t]
  outs := [[.box t]]
  rel H k ws _ os := ∃ w p, ws = [w] ∧ os = [[p]] ∧ Les w (heapWords H p.val.val t.size) ∧
    ∀ c, p.val.val ≤ c → c < p.val.val + t.size → H.Settled k c
  sound {_ _ _ b _ _ ts} h r eq := by
    cases b <;> simp at eq
    subst eq
    obtain ⟨w, p, rfl, rfl, l, read⟩ := r
    exact ⟨ts, [], HasAll.one.mpr ⟨p, rfl, read, (HasAll.one.mp h).le l⟩, by simp⟩

/-- `unbox<T>`: the cells the box points to. -/
def unbox (t : Shape) : Flow where
  ins := [.box t]
  outs := [[t]]
  rel H _ ws _ os := ∃ p o, ws = [[p]] ∧ os = [o] ∧ Les (heapWords H p.val.val t.size) o
  sound {_ _ _ b _ _ ts} h r eq := by
    cases b <;> simp at eq
    subst eq
    obtain ⟨p, o, rfl, rfl, l⟩ := r
    obtain ⟨p', e, _, h⟩ := HasAll.one.mp h
    cases e
    exact ⟨ts, [], HasAll.one.mpr (h.le l), by simp⟩

/-- `array_pop_front` (`own`) and `array_snapshot_pop_front`: the array from
its second element and a box of the first, or the array unchanged. -/
def popFront (own : Bool) (t : Shape) : Flow where
  ins := [(Shape.array t).view own]
  outs := [[(Shape.array t).view own, .box (t.view own)], [(Shape.array t).view own]]
  rel _ _ ws b os := ∃ s e, ws = [[s, e]] ∧ match b with
    | 0 => s.val.val ≠ e.val.val ∧ ∃ s' e' p, os = [[s', e'], [p]] ∧
        s'.val.val = s.val.val + t.size ∧ e.Le e' ∧ p.val = s.val
    | _ => Copies ws os
  sound {H k _ b _ _ ts} h r eq := by
    obtain ⟨s, e, rfl, r⟩ := r
    match b with
    | 1 =>
      simp at eq; subst eq
      exact ⟨ts, [], h.le r, by simp⟩
    | b + 2 => simp at eq
    | 0 =>
      simp at eq; subst eq
      obtain ⟨ne, s', e', p, rfl, es, le, ep⟩ := r
      obtain ⟨s₀, e₀, cnt, of, eq, e2, read, el, rights⟩ := Has.view_iff.mp (HasAll.one.mp h)
      cases eq
      obtain ⟨m, rfl⟩ : ∃ m, cnt = m + 1 := by
        cases cnt with
        | zero => simp at e2; exact absurd e2.symm ne
        | succ m => exact ⟨m, rfl⟩
      have room : s.val.val + t.size ≤ e.val.val := by rw [e2, Nat.succ_mul]; omega
      have toks : tokensOf (m + 1) of = of 0 ++ tokensOf m fun j => of (j + 1) := by
        simp [tokensOf, List.range_succ_eq_map, List.flatMap_map]
      have first : Has H k (.box (t.view own)) true [p] (of 0) := by
        have sz : (t.view own).size = t.size := by cases own <;> rfl
        refine ⟨p, rfl, ?_, ?_⟩ <;> rw [ep, sz]
        · exact fun c a b => read c a (by omega)
        · simpa using Has.view_iff.mpr (el 0 (by omega))
      have shift : ∀ j, s.val.val + t.size + j * t.size = s.val.val + (j + 1) * t.size := by
        intro j; rw [Nat.succ_mul]; omega
      have rest : ∀ ts', (match own with
          | true => ∃ i, e'.owner i ∧ ts' = ⟨i, e'.val.val⟩ :: tokensOf m fun j => of (j + 1)
          | false => ts' = []) → Has H k ((Shape.array t).view own) true [s', e'] ts' := by
        refine fun ts' rt => Has.view_iff.mpr ⟨s', e', m, fun j => of (j + 1), rfl, ?_, ?_, ?_, by
          cases own <;> exact rt⟩
        · rw [le.1, es, e2, shift]
        · rw [le.1, es]; exact fun c a b => read c (by omega) b
        · intro j hj; rw [es, shift]; exact el (j + 1) (by omega)
      cases own
      · have none := (el 0 (by omega)).unowned
        rw [none] at first
        exact ⟨[], ts, ⟨[], [], rfl, rest [] rfl, HasAll.one.mpr first⟩, .refl _⟩
      · obtain ⟨i, d, rfl⟩ := rights
        refine ⟨_, [], ⟨_, _, rfl, rest _ ⟨i, le.2 i d, rfl⟩, HasAll.one.mpr first⟩, ?_⟩
        rw [toks, le.1, List.append_nil, List.cons_append]
        exact (List.perm_append_comm).cons _

private theorem has_fields {o : Bool} : ∀ {ss : List Shape} {vs : List (List Word)} {ts : List Token},
    HasAll H k (ss.map (Shape.view o)) vs ts → Has H k (Shape.fields ss) o vs.flatten ts
  | [], [], _, h => ⟨rfl, h⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | s :: ss, v :: vs, _, h => by
    obtain ⟨a, b, rfl, hv, h⟩ := h
    exact ⟨v, vs.flatten, a, b, rfl, rfl, Has.view_iff.mp hv, has_fields h⟩

private theorem fields_has {o : Bool} : ∀ {ss : List Shape} {vs : List (List Word)} {ts : List Token},
    vs.map List.length = ss.map Shape.size → Has H k (Shape.fields ss) o vs.flatten ts →
      HasAll H k (ss.map (Shape.view o)) vs ts
  | [], [], _, _, h => h.2
  | [], _ :: _, _, len, _ => by simp at len
  | _ :: _, [], _, len, _ => by simp at len
  | s :: ss, v :: vs, _, len, h => by
    simp only [List.map_cons, List.cons.injEq] at len
    obtain ⟨u, w, a, b, e, rfl, hu, hw⟩ := h
    obtain ⟨rfl, rfl⟩ := List.append_inj (by simpa using e) (by rw [len.1, hu.length])
    exact ⟨a, b, rfl, Has.view_iff.mpr hu, fields_has len.2 hw⟩

/-- `struct_construct`. -/
def pack (ss : List Shape) : Flow where
  ins := ss
  outs := [[Shape.fields ss]]
  rel _ _ ws _ os := ∃ o, os = [o] ∧ Les ws.flatten o
  sound {_ _ _ b _ _ ts} h r eq := by
    cases b <;> simp at eq
    subst eq
    obtain ⟨o, rfl, l⟩ := r
    have same : ss.map (Shape.view true) = ss := List.map_id'' (fun _ => rfl) ss
    exact ⟨ts, [], HasAll.one.mpr ((has_fields (o := true) (by rw [same]; exact h)).le l), by simp⟩

/-- `struct_deconstruct` (`own`) and `struct_snapshot_deconstruct`. -/
def unpack (own : Bool) (ss : List Shape) : Flow where
  ins := [(Shape.fields ss).view own]
  outs := [ss.map (Shape.view own)]
  rel _ _ ws _ os := os.map List.length = ss.map Shape.size ∧ ∃ w, ws = [w] ∧ Les w os.flatten
  sound {_ _ _ b _ _ ts} h r eq := by
    cases b <;> simp at eq
    subst eq
    obtain ⟨len, w, rfl, l⟩ := r
    exact ⟨ts, [], fields_has len ((Has.view_iff.mp (HasAll.one.mp h)).le l), by simp⟩

private theorem has_case {o : Bool} {hd : Word} {gap v : List Word} {pad : Nat} {t : Shape} :
    ∀ {cs : List Shape.Case} {b : Nat}, cs[b]? = some (hd.val, pad, t) →
      (∀ c ∈ cs, c.2.1 + c.2.2.size = pad + t.size) → gap.length = pad → Has H k t o v ts →
        Has H k (Shape.cases cs) o (hd :: (gap ++ v)) ts
  | [], _, at_b, _, _, _ => by simp at at_b
  | (sel, pad', t') :: cs, b, at_b, same, gl, h => by
    have sz := same (sel, pad', t') List.mem_cons_self
    refine ⟨by simp only [List.length_cons, List.length_append, gl, h.length]; simp only at sz; omega, ?_⟩
    cases b with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at at_b
      obtain ⟨rfl, rfl, rfl⟩ := at_b
      exact .inl ⟨hd, gap, v, rfl, rfl, gl, h⟩
    | succ b =>
      exact .inr (has_case (b := b) (by simpa using at_b)
        (fun c hc => same c (List.mem_cons_of_mem _ hc)) gl h)

private theorem case_has {o : Bool} {hd : Word} {tl : List Word} {pad : Nat} {t : Shape} :
    ∀ {cs : List Shape.Case} {b : Nat}, (cs.map Prod.fst).Nodup → cs[b]? = some (hd.val, pad, t) →
      Has H k (Shape.cases cs) o (hd :: tl) ts → Has H k t o (tl.drop pad) ts
  | [], _, _, at_b, _ => by simp at at_b
  | (sel, pad', t') :: cs, b, nd, at_b, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    cases b with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at at_b
      obtain ⟨rfl, rfl, rfl⟩ := at_b
      rcases h.2 with ⟨hd', gap, v, e, _, gl, pay⟩ | h
      · cases e
        rw [← gl, List.drop_left]
        exact pay
      · exact absurd (sel_mem h) nd.1
    | succ b =>
      have at_b : cs[b]? = some (hd.val, pad, t) := by simpa using at_b
      rcases h.2 with ⟨hd', gap, v, e, es, _, _⟩ | h
      · cases e
        have : hd.val ∈ cs.map Prod.fst :=
          List.mem_map.mpr ⟨_, List.mem_of_getElem? at_b, rfl⟩
        exact absurd (es ▸ this) nd.1
      · exact case_has nd.2 at_b h
where
  sel_mem {hd : Word} {tl : List Word} : ∀ {cs : List Shape.Case}, Has H k (Shape.cases cs) o (hd :: tl) ts →
      hd.val ∈ cs.map Prod.fst
    | [], h => h.elim
    | (sel, _, _) :: cs, h => by
      rcases h.2 with ⟨hd', _, _, e, es, _, _⟩ | h
      · cases e; simp [es]
      · exact List.mem_cons_of_mem _ (sel_mem h)

/-- `enum_init<E, b>`: all variants of `E` have the same number of cells. -/
def inject (cs : List Shape.Case) (b : Nat) (sel : Felt) (pad : Nat) (t : Shape)
    (at_b : cs[b]? = some (sel, pad, t)) (same : ∀ c ∈ cs, c.2.1 + c.2.2.size = pad + t.size) :
    Flow where
  ins := [t]
  outs := [[Shape.cases cs]]
  rel _ _ ws _ os := ∃ w hd gap v, ws = [w] ∧ os = [hd :: (gap ++ v)] ∧ hd.val = sel ∧
    gap.length = pad ∧ Les w v
  sound {_ _ _ b' _ _ ts} h r eq := by
    cases b' <;> simp at eq
    subst eq
    obtain ⟨w, hd, gap, v, rfl, rfl, rfl, gl, l⟩ := r
    exact ⟨ts, [], HasAll.one.mpr (has_case at_b same gl ((HasAll.one.mp h).le l)), by simp⟩

/-- `enum_match<E>` (`own`) and `enum_snapshot_match`: branch `b` is taken on
the selector of variant `b`, and the selectors are distinct. -/
def select (own : Bool) (cs : List Shape.Case) (nd : (cs.map Prod.fst).Nodup) : Flow where
  ins := [(Shape.cases cs).view own]
  outs := cs.map fun c => [c.2.2.view own]
  rel _ _ ws b os := ∃ hd tl o, ws = [hd :: tl] ∧ os = [o] ∧
    ∀ c, cs[b]? = some c → hd.val = c.1 ∧ Les (tl.drop c.2.1) o
  sound {_ _ _ b _ _ ts} h r eq := by
    rw [List.getElem?_map, Option.map_eq_some_iff] at eq
    obtain ⟨⟨sel, pad, t⟩, at_b, rfl⟩ := eq
    obtain ⟨hd, tl, o, rfl, rfl, r⟩ := r
    obtain ⟨es, l⟩ := r _ at_b
    simp only at es l
    subst es
    exact ⟨ts, [], HasAll.one.mpr (Has.view_iff.mpr
      ((case_has nd at_b (Has.view_iff.mp (HasAll.one.mp h))).le l)), by simp⟩

/-! ### Refusals -/

/-- A run with no memory and no allocations; the refusals below need only the
words of an empty array. -/
def emptyHeap : Heap := ⟨⟨0, 0, 0, [], []⟩, 0, [], [], [], fun _ => none, fun _ => ⟨0, 0, 0⟩, 0, []⟩

/-- An empty array at address 1, derived from allocation 0. -/
def emptyArray : List Word := [⟨1, fun _ => False⟩, ⟨1, fun i => i = 0⟩]

theorem emptyArray_has (t : Shape) : Has emptyHeap 0 (.array t) true emptyArray [⟨0, 1⟩] :=
  ⟨_, _, 0, fun _ => [], rfl, by simp, fun c a b => absurd b (Nat.not_lt.mpr a),
    fun _ hj => absurd hj (Nat.not_lt_zero _), 0, rfl, rfl⟩

/-- An owned array always carries a token. -/
theorem array_token {own : List Token} (h : Has H k (.array t) true ws own) : own ≠ [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  simp

/-- **`dup` of an array is refused.** No flow has the signature of
`dup<Array<T>>` and leaves two copies of its input, for any element shape. -/
theorem no_array_dup (F : Flow) (t : Shape) (ins : F.ins = [.array t])
    (outs : F.outs = [[.array t, .array t]])
    (copies : ∀ H k w, F.rel H k [w] 0 [w, w]) : False := by
  obtain ⟨ts', lost, h, p⟩ := F.sound (ins ▸ HasAll.one.mpr (emptyArray_has t)) (copies _ _ _)
    (by rw [outs]; rfl)
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  have l := p.length_eq
  have la := List.length_pos_iff.mpr (array_token ha)
  have lb := List.length_pos_iff.mpr (array_token (HasAll.one.mp hb))
  simp only [List.length_append, List.length_cons, List.length_nil] at l
  omega

/-- **A snapshot has no way back to an array.** No flow turns
`Snapshot<Array<T>>` into `Array<T>` by copying it. -/
theorem no_snapshot_append (F : Flow) (t : Shape) (ins : F.ins = [.snap (.array t)])
    (outs : F.outs = [[.array t]]) (copies : ∀ H k w, F.rel H k [w] 0 [w]) : False := by
  have snap : Has emptyHeap 0 (.snap (.array t)) true emptyArray [] := (emptyArray_has t).snapshot
  obtain ⟨ts', lost, h, p⟩ := F.sound (ins ▸ HasAll.one.mpr snap) (copies _ _ _) (by rw [outs]; rfl)
  have l := p.length_eq
  have la := List.length_pos_iff.mpr (array_token (HasAll.one.mp h))
  simp only [List.length_append, List.length_nil] at l
  omega

end Flow

end HairyCairoSpec.Refine.Ownership.Composed
