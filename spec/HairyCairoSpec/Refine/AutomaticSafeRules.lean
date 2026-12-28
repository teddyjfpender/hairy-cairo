import HairyCairoSpec.Refine.AutomaticSafe
import HairyCairoSpec.Refine.ChargedRanges
import HairyCairoSpec.Sierra.Libfuncs.EnumV2
import HairyCairoSpec.Sierra.Libfuncs.Runner
import HairyCairoSpec.Sierra.Libfuncs.Index
import HairyCairoSpec.Sierra.Libfuncs.Array
import HairyCairoSpec.Sierra.Libfuncs.Slice
import HairyCairoSpec.Sierra.Libfuncs.Stride
import HairyCairoSpec.Sierra.Libfuncs.Squash
import HairyCairoSpec.Sierra.Libfuncs.Tuples
import HairyCairoSpec.Sierra.Libfuncs.Static
import HairyCairoSpec.Sierra.Libfuncs.Dictionary
import HairyCairoSpec.Sierra.Libfuncs.Diagnostic
import HairyCairoSpec.Sierra.Libfuncs.Cheatcode
import HairyCairoSpec.Sierra.Libfuncs.Failure
import HairyCairoSpec.Sierra.Libfuncs.Blake

/-! # Rules for safe typing

Each rule holds in every heap and for every permitted outcome. The first group
moves values of any shape. The second reuses every deterministic rule. The rest
covers gas, enums with arbitrary payloads, and the libfuncs whose relation returns
pointers. For those only the number of cells is known: an array records neither
its contents nor a bound on its length, and an opened box is arbitrary cells.
-/

namespace HairyCairoSpec.Refine.TypedFlow.Safe

open HairyCairoSpec.Sierra

variable {n : Nat}

theorem one {s : Shape} {vs : List Value} (h : All n [s] vs) : ∃ v, vs = [v] ∧ s.Valid n v := by
  cases h with | cons h t => cases t; exact ⟨_, rfl, h⟩

theorem cell {v : Value} (h : (Shape.cells 1).Valid n v) : ∃ x, v = [x] :=
  List.length_eq_one_iff.mp h

theorem two {v : Value} (h : v.length = 2) : ∃ x y, v = [x, y] := by
  match v, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem span {v : Value} (h : (Shape.cells 2).Valid n v) : ∃ x y, v = [x, y] :=
  two h

/-! ## Any shape -/

/-- `store_temp` and `rename`. -/
def move (s : Shape) : SRule (fun _ => identity) where
  inputs := [s]
  outputs := [[s]]
  valid _ _ _ _ h := by
    obtain ⟨v, rfl, hv⟩ := one h
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, e, rfl⟩
    cases e
    exact ⟨_, rfl, h⟩

/-- `dup` and `snapshot_take`. -/
def copy (s : Shape) : SRule (fun _ => duplicate) where
  inputs := [s]
  outputs := [[s, s]]
  valid _ _ _ _ h := by
    obtain ⟨v, rfl, hv⟩ := one h
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, e, rfl⟩
    cases e
    exact ⟨_, rfl, .cons hv h⟩

/-- `drop`. -/
def erase (s : Shape) : SRule (fun _ => dropValue) where
  inputs := [s]
  outputs := [[]]
  valid _ _ _ _ h := by
    obtain ⟨v, rfl, hv⟩ := one h
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, rfl⟩
    exact ⟨_, rfl, .nil⟩

/-- `jump`, `branch_align` and `finalize_locals`. -/
def skip : SRule (fun _ => nothing) where
  inputs := []
  outputs := [[]]
  valid _ _ _ _ h := by
    cases h
    exact ⟨rfl, by rintro _ _ ⟨rfl, _, rfl⟩; exact ⟨_, rfl, .nil⟩⟩

/-- A conversion that keeps the cells keeps the shape. -/
def same (ss : List Shape) : SRule (fun _ => passthrough) where
  inputs := ss
  outputs := [ss]
  valid _ _ _ _ h := ⟨trivial, by rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, rfl, h⟩⟩

/-- A local holds unknown cells until it is written. -/
def reserve (k : Nat) : SRule (fun _ => allocLocal k) where
  inputs := []
  outputs := [[.cells k]]
  valid _ _ _ _ h := by
    cases h
    exact ⟨rfl, by rintro _ _ ⟨rfl, _, _, rfl, e⟩; exact ⟨_, rfl, .cons e .nil⟩⟩

/-- `store_local`. The slot must have the size of the value. -/
def store (s : Shape) (u : s.uniform) : SRule (fun _ => storeLocal) where
  inputs := [.cells s.size, s]
  outputs := [[s]]
  valid _ _ _ _ h := by
    cases h with | cons hu t =>
    obtain ⟨v, rfl, hv⟩ := one t
    refine ⟨⟨_, v, rfl, Eq.trans hu (hv.length u).symm⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, e, rfl⟩
    cases e
    exact ⟨_, rfl, t⟩

/-- The members of a struct in a row. -/
def row : List Shape → Shape
  | [] => .unit
  | s :: ss => .pair s (row ss)

theorem row_valid {ss : List Shape} {vs : List Value} (h : All n ss vs) :
    (row ss).Valid n vs.flatten := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact ⟨_, _, rfl, h, ih⟩

theorem row_split : ∀ {ss : List Shape} {v : Value}, ss.all Shape.uniform → (row ss).Valid n v →
    v.length = (ss.map Shape.size).sum ∧ All n ss (splitBy (ss.map Shape.size) v)
  | [], _, _, h => by rw [show _ = [] from h]; exact ⟨rfl, .nil⟩
  | s :: ss, _, u, ⟨x, y, e, hx, hy⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at u
    obtain ⟨len, rest⟩ := row_split u.2 hy
    have hl := hx.length u.1
    subst e
    refine ⟨by simp [hl, len], ?_⟩
    simp only [List.map_cons, splitBy, ← hl, List.take_left', List.drop_left']
    exact .cons hx rest

/-- `struct_construct` for members of any shape. -/
def pack (ss : List Shape) : SRule (fun _ => structConstruct) where
  inputs := ss
  outputs := [[row ss]]
  valid _ _ _ _ h := ⟨trivial, by
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, rfl, .cons (row_valid h) .nil⟩⟩

/-- `struct_deconstruct` for members of any shape. -/
def unpack (ss : List Shape) (u : ss.all Shape.uniform) :
    SRule (fun _ => structDeconstruct (ss.map Shape.size)) where
  inputs := [row ss]
  outputs := [ss]
  valid _ _ _ _ h := by
    obtain ⟨v, rfl, hv⟩ := one h
    obtain ⟨len, parts⟩ := row_split u hv
    refine ⟨⟨v, rfl, len⟩, ?_⟩
    rintro _ _ ⟨rfl, _, e, rfl⟩
    cases e
    exact ⟨_, rfl, parts⟩

/-! ## Rules of the deterministic fragment -/

theorem lifted {ts : List Ty} {vs : List Value} (h : Typed ts vs) : All n (ts.map .ty) vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem lowered : ∀ {ts : List Ty} {vs : List Value}, All n (ts.map .ty) vs → Typed ts vs
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, .cons h t => .cons h (lowered t)

/-- A relational rule. -/
def ofRelational {sem : ExecSem} (r : RRule sem) : SRule sem where
  inputs := r.inputs.map .ty
  outputs := r.outputs.map (·.map .ty)
  valid _ _ vs H h := by
    obtain ⟨pre, all⟩ := r.valid vs H (lowered h)
    refine ⟨pre, fun b ys rel => ?_⟩
    obtain ⟨ts, e, good⟩ := all b ys rel
    exact ⟨ts.map .ty, by rw [List.getElem?_map, e]; rfl, lifted good⟩

/-- A step with free results. -/
def ofStep {sem : ExecSem} (r : Step sem) : SRule sem := ofRelational {
  inputs := r.inputs
  outputs := r.outputs
  valid := fun vs H h => by
    obtain ⟨ts, e, _, all⟩ := r.valid vs h
    obtain ⟨pre, _, other⟩ := all H
    refine ⟨pre, fun b ys rel => ?_⟩
    obtain ⟨rfl, good, _⟩ := other b ys rel
    exact ⟨ts, e, good⟩ }

/-! ## Literals -/

/-- Whether a literal belongs to a shape. A gas counter has no literals. -/
def Shape.holds : Shape → Value → Bool
  | .ty t, v => decide (t.Valid v)
  | .gas _, _ | .none, _ => false
  | .cells k, v => v.length == k
  | .unit, v => v.isEmpty
  | .pair a b, v => a.holds (v.take a.size) && b.holds (v.drop a.size)
  | .alt _ _ _ _, [] => false
  | .alt s pad x rest, y :: v =>
    (y == s && decide (pad ≤ v.length) && x.holds (v.drop pad)) || rest.holds (y :: v)

theorem Shape.holds_valid {n : Nat} : ∀ {s : Shape} {v : Value}, s.holds v → s.Valid n v
  | .ty _, _, h => (of_decide_eq_true h : Ty.Valid _ _)
  | .cells _, _, h => beq_iff_eq.mp h
  | .unit, _, h => List.isEmpty_iff.mp h
  | .pair a b, v, h => by
    simp only [holds, Bool.and_eq_true] at h
    exact ⟨_, _, (List.take_append_drop a.size v).symm, holds_valid h.1, holds_valid h.2⟩
  | .alt s pad x rest, y :: v, h => by
    simp only [holds, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, len⟩, h⟩ | h
    · exact .inl ⟨v.take pad, v.drop pad, by rw [List.length_take]; omega,
        by rw [List.take_append_drop], holds_valid h⟩
    · exact .inr (holds_valid h)

/-- A constant of any shape. -/
def literal (ks : List Int) (s : Shape) (h : s.holds (ks.map Felt.ofInt)) :
    SRule (fun _ => constCells ks) where
  inputs := []
  outputs := [[s]]
  valid _ _ _ _ e := by
    cases e
    exact ⟨rfl, by rintro _ _ ⟨rfl, _, rfl⟩; exact ⟨_, rfl, .cons (Shape.holds_valid h) .nil⟩⟩

/-! ## Enums -/

/-- `enum_init`: the variant with this selector and padding admits the payload. -/
def Shape.accepts : Shape → Felt → Nat → Shape → Bool
  | .alt s q y rest, k, pad, x => (s == k && q == pad && x.sub y) || rest.accepts k pad x
  | _, _, _, _ => false

theorem Shape.accepts_valid {n : Nat} {k : Felt} {pad : Nat} {x : Shape} {v : Value}
    (hv : x.Valid n v) : ∀ {e : Shape}, e.accepts k pad x →
      e.Valid n (k :: (List.replicate pad 0 ++ v))
  | .ty _, h | .gas _, h | .cells _, h | .unit, h | .pair _ _, h | .none, h =>
    absurd h Bool.false_ne_true
  | .alt s q y rest, h => by
    simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, h⟩ | h
    · exact .inl ⟨_, v, List.length_replicate .., rfl, sub_valid h hv⟩
    · exact .inr (accepts_valid hv h)

/-- Construct a variant with any payload. -/
def inject (k : Int) (pad : Nat) (x e : Shape) (h : e.accepts (Felt.ofInt k) pad x) :
    SRule (fun _ => enumInit k pad) where
  inputs := [x]
  outputs := [[e]]
  valid _ _ _ _ hv := by
    obtain ⟨v, rfl, good⟩ := one hv
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, eq, rfl⟩
    cases eq
    exact ⟨_, rfl, .cons (Shape.accepts_valid good h) .nil⟩

/-- The variants of an enum in declaration order. -/
def Shape.variants : Shape → Option (List (Felt × Nat × Shape))
  | .none => some []
  | .alt s pad x rest => rest.variants.map ((s, pad, x) :: ·)
  | _ => Option.none

theorem Shape.variants_valid {n : Nat} : ∀ {e : Shape} {xs : List (Felt × Nat × Shape)} {v : Value},
    e.variants = some xs → e.Valid n v → ∃ (k : Nat) (s : Felt) (pad : Nat) (x : Shape) (q w : Value), xs[k]? = some (s, pad, x) ∧
      q.length = pad ∧ v = s :: (q ++ w) ∧ x.Valid n w
  | .ty _, _, _, e, _ | .gas _, _, _, e, _ | .cells _, _, _, e, _ | .unit, _, _, e, _
  | .pair _ _, _, _, e, _ => nomatch e
  | .none, _, _, _, h => h.elim
  | .alt s pad x rest, _, _, hx, h => by
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    rcases h with ⟨q, w, hq, e, hw⟩ | h
    · exact ⟨0, s, pad, x, q, w, rfl, hq, e, hw⟩
    · obtain ⟨k, rest⟩ := variants_valid hy h
      exact ⟨k + 1, rest⟩

/-- Selector of each variant in the code of a match. -/
def tag (count k : Nat) : Felt := if count ≤ 2 then Felt.ofInt k else Felt.ofInt (longSelector count k)

/-- The declared variants agree with the match: selector, padding and payload size,
and no two selectors are equal. -/
def agrees (size : Nat) (sizes : List Nat) (xs : List (Felt × Nat × Shape)) : Bool :=
  xs.length == sizes.length && (List.range xs.length).all fun k =>
    ((xs[k]?).any fun (s, pad, x) => s == tag sizes.length k && x.uniform &&
      x.size == sizes.getD k 0 && pad + x.size == size) &&
    (List.range xs.length).all fun j => tag sizes.length k != tag sizes.length j || k == j

/-- What a match on an enum does with a value of a declared variant. -/
def Selects (sem : LibfuncSem) (size : Nat) (sizes : List Nat) : Prop :=
  ∀ k s inner, k < sizes.length → s = tag sizes.length k → inner.length = size →
    sem.pre [s :: inner] ∧ ∀ b ys, sem.rel b [s :: inner] ys →
      b < sizes.length ∧ s = tag sizes.length b ∧ ys = [inner.drop (size - sizes.getD b 0)]

/-- A value of a variant whose sizes agree takes the branch of that variant. -/
theorem Selects.valid {sem : LibfuncSem} {size : Nat} {sizes : List Nat} (sel : Selects sem size sizes)
    {xs : List (Felt × Nat × Shape)} (len : xs.length = sizes.length) {k : Nat} (lt : k < xs.length)
    {s : Felt} {pad : Nat} {x : Shape} (hk : xs[k]? = some (s, pad, x)) (hs : s = tag sizes.length k)
    (u : x.uniform = true) (hx : x.size = sizes.getD k 0) (hp : pad + x.size = size)
    (inj : ∀ j < xs.length, tag sizes.length k ≠ tag sizes.length j ∨ k = j) {n : Nat} {q w : Value}
    (hq : q.length = pad) (hw : x.Valid n w) : sem.pre [s :: (q ++ w)] ∧
      ∀ b ys, sem.rel b [s :: (q ++ w)] ys → ∃ ts, (xs.map fun x => [x.2.2])[b]? = some ts ∧ All n ts ys := by
  have wl := hw.length u
  obtain ⟨pre, all⟩ := sel k s (q ++ w) (len ▸ lt) hs (by rw [List.length_append]; omega)
  refine ⟨pre, fun b ys rel => ?_⟩
  obtain ⟨hb, eq, rfl⟩ := all b ys rel
  have kb := (inj b (len ▸ hb)).resolve_left (fun ne => ne (hs ▸ eq))
  subst b
  refine ⟨[x], by rw [List.getElem?_map, hk]; rfl, ?_⟩
  rw [← hx, show size - x.size = q.length by omega, List.drop_left]
  exact .cons hw .nil

/-- Match on an enum with any payloads. -/
def choose {sem : LibfuncSem} {size : Nat} {sizes : List Nat} (sel : Selects sem size sizes)
    (e : Shape) (xs : List (Felt × Nat × Shape)) (he : e.variants = some xs)
    (ok : agrees size sizes xs) : SRule (fun _ => sem) where
  inputs := [e]
  outputs := xs.map fun x => [x.2.2]
  valid _ _ _ _ h := by
    obtain ⟨v, rfl, hv⟩ := one h
    obtain ⟨k, s, pad, x, q, w, hk, hq, rfl, hw⟩ := Shape.variants_valid he hv
    simp only [agrees, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
    obtain ⟨len, ok⟩ := ok
    have lt : k < xs.length := (List.getElem?_eq_some_iff.mp hk).1
    have at' := ok k lt
    simp only [hk, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at at'
    obtain ⟨⟨⟨⟨hs, u⟩, hx⟩, hp⟩, inj⟩ := at'
    exact sel.valid len lt hk hs u hx hp inj hq hw

/-- A constructor-free enum selected by its index. -/
def index (count : Nat) (t : Ty) (e : Shape)
    (small : ∀ v, t.Valid v → ∃ x : Felt, v = [x] ∧ x.val < count)
    (ok : (List.range count).all fun k => e.holds [tag count k]) :
    SRule (fun _ => indexEnum count) where
  inputs := [.ty t]
  outputs := [[e]]
  valid n _ _ _ h := by
    obtain ⟨v, rfl, hv⟩ := one h
    obtain ⟨x, rfl, hx⟩ := small v hv
    refine ⟨⟨x, rfl, hx⟩, ?_⟩
    rintro _ _ ⟨rfl, _, eq, rfl⟩
    cases eq
    have good := Shape.holds_valid (n := n) (List.all_eq_true.mp ok x.val (List.mem_range.mpr hx))
    refine ⟨_, rfl, .cons ?_ .nil⟩
    have cast : Felt.ofInt x.val = x := by
      apply Fin.ext
      rw [Felt.val_ofInt_of_nonneg (by omega) (by have := x.isLt; omega)]
      omega
    unfold tag at good
    split at good <;> rename_i hc <;> simp only [hc, ite_true, ite_false]
    · rwa [cast] at good
    · exact good

theorem cell_of {t : Option Nat} {c : Cell} {v : Value} (h : (Shape.ty (.mk t [c])).Valid n v) :
    ∃ x, v = [x] ∧ c.ok x := by
  cases h with | cons hx t => cases t; exact ⟨_, rfl, hx⟩

/-- Domains that bound an index below the number of variants. -/
def indexes (count : Nat) : Ty → Bool
  | .mk _ [.carry hi _] => decide (hi < count)
  | .mk _ [.nonpositive lo _ _ _] => lo == 0 && decide (0 < count)
  | _ => false

theorem indexes_small {count : Nat} {t : Ty} (h : indexes count t) :
    ∀ v, t.Valid v → ∃ x : Felt, v = [x] ∧ x.val < count := by
  intro v hv
  unfold indexes at h
  split at h
  · obtain ⟨x, rfl, hx⟩ := cell_of (n := 0) hv
    exact ⟨x, rfl, Nat.lt_of_le_of_lt hx (of_decide_eq_true h)⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, pos⟩ := h
    obtain ⟨x, rfl, hx⟩ := cell_of (n := 0) hv
    refine ⟨x, rfl, ?_⟩
    have low : 0 ≤ nonpositiveInt x := hx.1
    have := x.isLt
    unfold nonpositiveInt at low
    split at low <;> omega
  · cases h

theorem two_selects (a b : Nat) {size : Nat} : Selects (enumMatch2 size a b) size [a, b] := by
  intro k s inner hk hs len
  have key : k = 0 ∧ s = 0 ∨ k = 1 ∧ s = 1 := by
    have : k = 0 ∨ k = 1 := by simp only [List.length_cons, List.length_nil] at hk; omega
    rcases this with rfl | rfl
    · exact .inl ⟨rfl, hs⟩
    · exact .inr ⟨rfl, hs⟩
  refine ⟨⟨s, inner, rfl, len, key.imp (·.2) (·.2)⟩, ?_⟩
  rintro b' _ ⟨_, _, e, h⟩
  cases e
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨by simp, rfl, rfl⟩
  · exact ⟨by simp, rfl, rfl⟩

theorem many_selects (size : Nat) (sizes : List Nat) (long : 2 < sizes.length) :
    Selects (enumMatchN size sizes) size sizes := by
  have t : ∀ k, tag sizes.length k = Felt.ofInt (longSelector sizes.length k) := fun k => by
    unfold tag; rw [ite_eq_right (by omega)]
  intro k s inner hk hs len
  rw [t] at hs
  refine ⟨⟨s, inner, rfl, len, k, hk, hs⟩, ?_⟩
  rintro b _ ⟨_, _, e, hb, hs', rfl⟩
  cases e
  exact ⟨hb, by rw [t]; exact hs', rfl⟩

theorem one_selects (a : Nat) : Selects (enumMatchOne a) a [a] := by
  intro k s inner hk hs len
  have : k = 0 := by simpa using hk
  subst this
  have zero : s = 0 := hs
  subst zero
  refine ⟨⟨inner, rfl, len⟩, ?_⟩
  rintro _ _ ⟨rfl, _, e, _, rfl⟩
  cases e
  exact ⟨by simp, rfl, by simp⟩

/-- An enum without variants has no value, so its match returns on no branch. -/
def absurdEnum (e : Shape) : SRule (fun _ => emptyEnum) where
  inputs := [e]
  outputs := []
  valid _ _ _ _ _ := ⟨trivial, fun _ _ h => h.elim⟩

/-- `unsafe_panic` never returns. -/
def panic : SRule (fun _ => unsafePanic) where
  inputs := []
  outputs := []
  valid _ _ _ _ h := by cases h; exact ⟨rfl, fun _ _ h => h.elim⟩

/-! ## Gas -/

theorem gas_add {g : Felt} {k : Nat} (small : g.val + k < 2 ^ 128) :
    (g + Felt.ofNat' k).val = g.val + k := by
  have p : 2 ^ 128 ≤ PRIME := by decide
  rw [Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (show k < PRIME by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- `withdraw_gas` earns its amount as slack on success. -/
def withdraw (k a : Nat) : SRule (fun _ => withdrawGas k) where
  inputs := [.cells 1, .gas a]
  outputs := [[.cells 1, .gas (a + k)], [.cells 1, .gas a]]
  valid n small _ _ h := by
    replace small : n < 2 ^ 128 := small
    cases h with | cons hr t =>
    obtain ⟨rc, rfl⟩ := cell hr
    obtain ⟨_, rfl, g, rfl, hg⟩ := one t
    refine ⟨⟨rc, g, rfl, by omega⟩, ?_⟩
    rintro b _ ⟨_, _, r, e, rfl, h⟩
    cases e
    rcases h with ⟨rfl, le, hr⟩ | ⟨rfl, _, rfl⟩
    · exact ⟨_, rfl, .cons rfl (.cons ⟨r, rfl, by omega⟩ .nil)⟩
    · exact ⟨_, rfl, .cons rfl (.cons ⟨_, rfl, hg⟩ .nil)⟩

/-- `redeposit_gas` spends slack. -/
def redeposit (k a : Nat) (le : k ≤ a) : SRule (fun _ => redepositGas k) where
  inputs := [.gas a]
  outputs := [[.gas (a - k)]]
  valid n small _ _ h := by
    replace small : n < 2 ^ 128 := small
    obtain ⟨_, rfl, g, rfl, hg⟩ := one h
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, e, rfl⟩
    cases e
    have v := gas_add (g := g) (k := k) (by omega)
    exact ⟨_, rfl, .cons ⟨_, rfl, by omega⟩ .nil⟩

/-- `get_unspent_gas`. The balance is a `u128` because the slack covers the refund. -/
def unspent (k a : Nat) (le : k ≤ a) : SRule (fun _ => unspentGas k) where
  inputs := [.gas a]
  outputs := [[.gas a, .ty (scalar (.word 128))]]
  valid n small _ _ h := by
    replace small : n < 2 ^ 128 := small
    obtain ⟨_, rfl, g, rfl, hg⟩ := one h
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, e, rfl⟩
    cases e
    have v := gas_add (g := g) (k := k) (by omega)
    exact ⟨_, rfl, .cons ⟨g, rfl, hg⟩ (.cons (.cons (show _ < 2 ^ 128 by omega) .nil) .nil)⟩

/-- `get_available_gas`. -/
def available (a : Nat) : SRule (fun _ => duplicate) where
  inputs := [.gas a]
  outputs := [[.gas a, .ty (scalar (.word 128))]]
  valid n small _ _ h := by
    replace small : n < 2 ^ 128 := small
    obtain ⟨_, rfl, g, rfl, hg⟩ := one h
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, e, rfl⟩
    cases e
    exact ⟨_, rfl, .cons ⟨g, rfl, hg⟩ (.cons (.cons (show _ < 2 ^ 128 by omega) .nil) .nil)⟩

/-- Without a charged builtin the price table is not read. -/
theorem charge_plain {counts : List Nat} (free : Price.terms counts = []) (R : RunContext) (k : Nat) :
    R.charge k counts = k := by
  unfold RunContext.charge
  rw [free]; rfl

/-- `withdraw_gas` in a program that counts builtins, at a statement that charges none. -/
def pricedWithdraw (k a : Nat) (counts : List Nat) (free : Price.terms counts = [])
    (small : k < 2 ^ 128) : SRule (pricedWithdrawal k counts) where
  inputs := (withdraw k a).inputs
  outputs := (withdraw k a).outputs
  valid n lt vs H h := by
    obtain ⟨pre, all⟩ := (withdraw k a).valid n lt vs H h
    simp only [pricedWithdrawal, charge_plain free]
    exact ⟨⟨pre, small⟩, all⟩

/-- The refund at a statement that charges no builtin. -/
def pricedRedeposit (k a : Nat) (counts : List Nat) (free : Price.terms counts = []) (le : k ≤ a) :
    SRule (pricedRefund false k counts) where
  inputs := [.gas a]
  outputs := [[.gas (a - k)]]
  valid n lt vs H h := by
    obtain ⟨pre, all⟩ := (redeposit k a le).valid n lt vs H h
    refine ⟨by obtain ⟨g, e⟩ := pre; exact ⟨_, e⟩, fun b ys => ?_⟩
    rintro ⟨rfl, g, e, rfl⟩
    rw [charge_plain free]
    exact all 0 _ ⟨rfl, g, e, rfl⟩

/-- The query at a statement that charges no builtin. -/
def pricedQuery (k a : Nat) (counts : List Nat) (free : Price.terms counts = []) (le : k ≤ a) :
    SRule (pricedRefund true k counts) where
  inputs := [.gas a]
  outputs := [[.gas a, .ty (scalar (.word 128))]]
  valid n lt vs H h := by
    obtain ⟨pre, all⟩ := (unspent k a le).valid n lt vs H h
    refine ⟨by obtain ⟨g, e⟩ := pre; exact ⟨_, e⟩, fun b ys => ?_⟩
    rintro ⟨rfl, g, e, rfl⟩
    rw [charge_plain free]
    exact all 0 _ ⟨rfl, g, e, rfl⟩

/-- `withdraw_gas_all` with no charged builtin. -/
def withdrawAll (k a : Nat) (counts : List Nat) (free : Price.terms counts = [])
    (small : k < 2 ^ 128) : SRule (Sierra.withdrawGasAll k counts).atRun where
  inputs := [.cells 1, .gas a, .cells 1]
  outputs := (withdraw k a).outputs
  valid n lt vs H h := by
    have small' : n < 2 ^ 128 := lt
    cases h with | @cons _ _ r _ hr t =>
    cases t with | @cons _ _ g _ hg t =>
    obtain ⟨_, rfl, hp⟩ := one t
    obtain ⟨p, rfl⟩ := cell hp
    obtain ⟨rc, rfl⟩ := cell hr
    obtain ⟨x, rfl, hx⟩ := hg
    obtain ⟨_, all⟩ := (withdraw k a).valid n lt [[rc], [x]] H (.cons hr (.cons ⟨x, rfl, hx⟩ .nil))
    simp only [HeapSem.atRun, Sierra.withdrawGasAll, Price.affordableInput, free, Price.total,
      List.foldl_nil]
    refine ⟨⟨rc, x, p, rfl, by omega, small⟩, ?_⟩
    rintro b ys ⟨_, _, _, e, rel⟩
    cases e
    exact all b ys rel

/-! ## Relations between numbers of cells

For the rest a value matters only through its number of cells. -/

/-- Lengths on each side of a relation. -/
def counted (sem : ExecSem) (ins : List Nat) (outs : List (List Nat))
    (h : ∀ H vs, vs.map List.length = ins → (sem H).pre vs ∧
      ∀ b ys, (sem H).rel b vs ys → outs[b]? = some (ys.map List.length)) : SRule sem where
  inputs := ins.map .cells
  outputs := outs.map (·.map .cells)
  valid n _ vs H hv := by
    have lens : ∀ {ks : List Nat} {xs : List Value}, All n (ks.map .cells) xs →
        xs.map List.length = ks := by
      intro ks
      induction ks with
      | nil => intro xs h; cases h; rfl
      | cons k ks ih =>
        intro xs h
        cases h with | cons h t => rw [List.map_cons, show _ = k from h, ih t]
    have back : ∀ xs : List Value, All n ((xs.map List.length).map .cells) xs := by
      intro xs
      induction xs with
      | nil => exact .nil
      | cons x xs ih => exact .cons rfl ih
    obtain ⟨pre, all⟩ := h H vs (lens hv)
    exact ⟨pre, fun b ys rel => ⟨_, by rw [List.getElem?_map, all b ys rel]; rfl, back ys⟩⟩

theorem lengths_nil {vs : List Value} (h : vs.map List.length = []) : vs = [] :=
  List.map_eq_nil_iff.mp h

theorem lengths_cons {vs : List Value} {k : Nat} {ks : List Nat} (h : vs.map List.length = k :: ks) :
    ∃ v ws, vs = v :: ws ∧ v.length = k ∧ ws.map List.length = ks :=
  List.map_eq_cons_iff.mp h

theorem lengths_one {vs : List Value} {k : Nat} (h : vs.map List.length = [k]) :
    ∃ v, vs = [v] ∧ v.length = k := by
  obtain ⟨v, _, rfl, hv, rest⟩ := lengths_cons h
  cases lengths_nil rest
  exact ⟨v, rfl, hv⟩

theorem lengths_cell {vs : List Value} {ks : List Nat} (h : vs.map List.length = 1 :: ks) :
    ∃ x ws, vs = [x] :: ws ∧ ws.map List.length = ks := by
  obtain ⟨_, ws, rfl, hv, rest⟩ := lengths_cons h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hv
  exact ⟨x, ws, rfl, rest⟩

theorem lengths_last {vs : List Value} (h : vs.map List.length = [1]) : ∃ x, vs = [[x]] := by
  obtain ⟨x, _, rfl, rest⟩ := lengths_cell h
  exact ⟨x, by rw [lengths_nil rest]⟩

theorem lengths_two {vs : List Value} (h : vs.map List.length = [1, 1]) : ∃ x y, vs = [[x], [y]] := by
  obtain ⟨x, _, rfl, rest⟩ := lengths_cell h
  obtain ⟨y, rfl⟩ := lengths_last rest
  exact ⟨x, y, rfl⟩

theorem lengths_span {vs : List Value} (h : vs.map List.length = [2]) : ∃ x y, vs = [[x, y]] := by
  obtain ⟨_, rfl, hv⟩ := lengths_one h
  obtain ⟨x, y, rfl⟩ := two hv
  exact ⟨x, y, rfl⟩

/-- `array_new`. -/
def newArray : SRule (fun _ => arrayNew) := counted _ [] [[2]] fun _ _ h => by
  cases lengths_nil h
  exact ⟨rfl, by rintro _ _ ⟨rfl, _, _, rfl⟩; rfl⟩

/-- `array_append`. The relation does not say that the element was stored. -/
def append (k : Nat) : SRule (fun _ => arrayAppend) := counted _ [2, k] [[2]] fun _ _ h => by
  obtain ⟨a, _, rfl, ha, rest⟩ := lengths_cons h
  obtain ⟨v, rfl, _⟩ := lengths_one rest
  obtain ⟨x, y, rfl⟩ := two ha
  exact ⟨⟨x, y, v, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, _, rfl⟩; rfl⟩

/-- `array_pop_front` and its snapshot and consuming forms. -/
def popFront (k : Nat) (consume : Bool) : SRule (fun _ => arrayPopFront k consume) :=
  counted _ [2] [[2, 1], if consume then [] else [2]] fun _ _ h => by
    obtain ⟨x, y, rfl⟩ := lengths_span h
    refine ⟨⟨x, y, rfl⟩, ?_⟩
    rintro _ _ ⟨_, _, _, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩
    · rfl
    · cases consume <;> rfl

/-- `array_snapshot_pop_back`. -/
def popBack (k : Nat) : SRule (fun _ => arrayPopBack k) := counted _ [2] [[2, 1], [2]] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_span h
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨_, _, _, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;> rfl⟩

/-- `array_len`. The relation returns a difference of two addresses, and nothing
bounds it, so the result is a field element and not a `u32`. -/
def length (k : Nat) : SRule (fun _ => arrayLength k) := counted _ [2] [[1]] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_span h
  unfold arrayLength
  split
  · exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩
  · exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, _, rfl, _⟩; rfl⟩

/-- `array_get`. -/
def get (k : Nat) : SRule (fun _ => arrayGet k) where
  inputs := [.cells 1, .cells 2, .ty (scalar (.word 32))]
  outputs := [[.cells 1, .cells 1], [.cells 1]]
  valid _ _ _ _ h := by
    cases h with | cons hr t =>
    cases t with | cons ha t =>
    obtain ⟨rc, rfl⟩ := cell hr
    obtain ⟨x, y, rfl⟩ := span ha
    obtain ⟨i, _, rfl, hi, rest⟩ := takeCell (ts := []) (lowered t)
    cases rest
    refine ⟨⟨rc, x, y, i, rfl, hi⟩, ?_⟩
    rintro _ _ ⟨_, _, _, _, _, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩
    · exact ⟨_, rfl, .cons rfl (.cons rfl .nil)⟩
    · exact ⟨_, rfl, .cons rfl .nil⟩

/-- `array_slice`. -/
def slice (k : Nat) : SRule (fun _ => arraySlice k) where
  inputs := [.cells 1, .cells 2, .ty (scalar (.word 32)), .ty (scalar (.word 32))]
  outputs := [[.cells 1, .cells 2], [.cells 1]]
  valid _ _ _ _ h := by
    cases h with | cons hr t =>
    cases t with | cons ha t =>
    obtain ⟨rc, rfl⟩ := cell hr
    obtain ⟨x, y, rfl⟩ := span ha
    obtain ⟨i, _, rfl, hi, rest⟩ := takeCell (ts := [scalar (.word 32)]) (lowered t)
    obtain ⟨l, rfl, hl⟩ := oneCell rest
    refine ⟨⟨rc, x, y, i, l, rfl, hi, hl⟩, ?_⟩
    rintro _ _ ⟨_, _, _, _, _, _, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩
    · exact ⟨_, rfl, .cons rfl (.cons rfl .nil)⟩
    · exact ⟨_, rfl, .cons rfl .nil⟩

/-- `span_from_tuple`. -/
def spanOf (k : Nat) : SRule (fun _ => spanFromTuple k) := counted _ [1] [[2]] fun _ _ h => by
  obtain ⟨x, rfl⟩ := lengths_last h
  exact ⟨⟨x, rfl⟩, by rintro _ _ ⟨rfl, _, _, rfl⟩; rfl⟩

/-- `tuple_from_span`. -/
def tupleOf (k : Nat) : SRule (fun _ => tupleFromSpan k) := counted _ [2] [[1], []] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_span h
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨_, _, _, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;> rfl⟩

theorem read_length {H : Heap} {p : Felt} {k : Nat} {v : Value} (h : H.read p k = some v) :
    v.length = k := by
  simpa using Refine.mapM_length h

/-- `unbox`. The cells come from memory, so nothing but their number is known. -/
def unboxed (k : Nat) : SRule (Sierra.unbox k).atRun := counted _ [1] [[k]] fun _ _ h => by
  obtain ⟨x, rfl⟩ := lengths_last h
  exact ⟨⟨x, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, r, rfl⟩; simp [read_length r]⟩

/-- `into_box`. -/
def boxed (k : Nat) : SRule (Sierra.intoBox k).atRun := counted _ [k] [[1]] fun _ _ h => by
  obtain ⟨a, rfl, ha⟩ := lengths_one h
  exact ⟨⟨a, rfl, ha⟩, by rintro _ _ ⟨rfl, _, _, _, rfl, _⟩; rfl⟩

/-- `const_as_box`. -/
def constant (ks : List Int) : SRule (Sierra.constBox ks).atRun := counted _ [] [[1]] fun _ _ h => by
  cases lengths_nil h
  exact ⟨rfl, by rintro _ _ ⟨rfl, _, _, rfl, _⟩; rfl⟩

/-- `struct_boxed_deconstruct`: one box for each field. -/
def fields (ks : List Nat) : SRule (fun _ => boxedStruct ks) :=
  counted _ [1] [List.replicate ks.length 1] fun _ _ h => by
    obtain ⟨x, rfl⟩ := lengths_last h
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, rfl⟩
    have len : ∀ (ks : List Nat) (p : Felt),
        (fieldPointers p ks).map List.length = List.replicate ks.length 1 := by
      intro ks
      induction ks with
      | nil => intro _; rfl
      | cons k ks ih => intro p; simp [fieldPointers, ih, List.replicate_succ]
    exact congrArg some (len ks _).symm

theorem lengths_singles {vs : List Value} {k : Nat} (h : vs.map List.length = List.replicate k 1) :
    ∃ xs, vs = singles xs ∧ xs.length = k := by
  induction k generalizing vs with
  | zero => exact ⟨[], lengths_nil h, rfl⟩
  | succ k ih =>
    obtain ⟨x, _, rfl, tail⟩ := lengths_cell h
    obtain ⟨xs, rfl, hl⟩ := ih tail
    exact ⟨x :: xs, rfl, by simp [hl]⟩

theorem singles_lengths : ∀ ys : Value,
    (singles ys).map List.length = List.replicate ys.length 1
  | [] => rfl
  | _ :: ys => congrArg (1 :: ·) (singles_lengths ys)

/-- One record of a builtin. Its results are cells: their range is part of the
builtin contract, which the relation does not assume. -/
def record (op : Builtin) : SRule (Sierra.builtin op).atRun :=
  counted _ (1 :: List.replicate op.inputs 1) [1 :: List.replicate op.outputs 1] fun _ _ h => by
    obtain ⟨x, _, rfl, tail⟩ := lengths_cell h
    obtain ⟨xs, rfl, hl⟩ := lengths_singles tail
    refine ⟨⟨x, xs, rfl, hl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, ys, _, rfl, _, len, _⟩
    rw [← len, ← singles_lengths]; rfl

/-- `get_builtin_costs`. -/
def costs : SRule Sierra.getBuiltinCosts := counted _ [] [[1]] fun _ _ h => by
  cases lengths_nil h
  exact ⟨rfl, by rintro _ _ ⟨rfl, _, rfl⟩; rfl⟩

/-- `match_nullable`: null, or the box itself. -/
def nullable : SRule (fun _ => felt252IsZero) := counted _ [1] [[], [1]] fun _ _ h => by
  obtain ⟨x, rfl⟩ := lengths_last h
  exact ⟨⟨x, rfl⟩, by rintro _ _ ⟨_, _, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;> rfl⟩

/-- `null`. -/
def null (k : Int) : SRule (fun _ => felt252Const k) := counted _ [] [[1]] fun _ _ h => by
  cases lengths_nil h
  exact ⟨rfl, by rintro _ _ ⟨rfl, _, rfl⟩; rfl⟩

/-- A cheatcode returns a span chosen by the host. -/
def cheat (selector : Int) : SRule (Cheatcode.meaning selector).atRun :=
  counted _ [2] [[2]] fun _ _ h => by
    obtain ⟨x, y, rfl⟩ := lengths_span h
    exact ⟨⟨⟨x, y⟩, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, _, _, rfl⟩; rfl⟩

/-- `felt252_dict_new`. -/
def newDict : SRule Sierra.dictNew.atRun := counted _ [1] [[1, 1]] fun _ _ h => by
  obtain ⟨x, rfl⟩ := lengths_last h
  exact ⟨⟨x, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, _, _, _, _, _, _, rfl⟩; rfl⟩

/-- `felt252_dict_entry_get`. The previous value comes from memory. -/
def entry : SRule Sierra.dictGet.atRun := counted _ [1, 1] [[1, 1]] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_two h
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, _, _, _, _, rfl⟩; rfl⟩

/-- `felt252_dict_entry_finalize`. -/
def finalizeEntry : SRule Sierra.dictFinalize.atRun := counted _ [1, 1] [[1]] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_two h
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, _, _, _, rfl⟩; rfl⟩

/-- `felt252_dict_squash`. The refund depends on the accesses recorded in memory,
so the returned counter is only a cell. -/
def squash : SRule Sierra.dictSquash.atRun := counted _ [1, 1, 1, 1] [[1, 1, 1, 2]] fun _ _ h => by
  obtain ⟨x, _, rfl, rest⟩ := lengths_cell h
  obtain ⟨y, _, rfl, rest₂⟩ := lengths_cell rest
  obtain ⟨z, _, rfl, rest₃⟩ := lengths_cell rest₂
  obtain ⟨w, rfl⟩ := lengths_last rest₃
  exact ⟨⟨x, y, z, w, rfl⟩, by
    rintro _ _ ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩; rfl⟩

/-- `print`. -/
def print : SRule (fun _ => Diagnostic.meaning .print) := counted _ [2] [[]] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_span h
  exact ⟨⟨_, rfl⟩, by rintro _ _ ⟨rfl, rfl, _⟩; rfl⟩

/-- `trace`. -/
def trace (flag : Int) : SRule (fun _ => Diagnostic.meaning (.trace flag)) :=
  counted _ [] [[]] fun _ _ h => by
    cases lengths_nil h
    exact ⟨⟨_, rfl⟩, by rintro _ _ ⟨rfl, rfl, _⟩; rfl⟩

/-- One Blake2s compression. The result is a box of the new state. -/
def blake (last : Bool) : SRule (Blake2s.update last).atRun := counted _ [1, 1, 1] [[1]] fun _ _ h => by
  obtain ⟨x, _, rfl, rest⟩ := lengths_cell h
  obtain ⟨y, _, rfl, rest₂⟩ := lengths_cell rest
  obtain ⟨z, rfl⟩ := lengths_last rest₂
  exact ⟨⟨x, y, z, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, _, _, _, _, _, rfl, _⟩; rfl⟩

/-! ## Circuits -/

/-- `try_into_circuit_modulus`. -/
def modulus : SRule (fun _ => Circuit.modulus) := counted _ [4] [[4], []] fun _ _ h => by
  obtain ⟨v, rfl, hv⟩ := lengths_one h
  refine ⟨⟨v, rfl, hv⟩, ?_⟩
  rintro _ _ ⟨w, _, hw, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩
  · simp [hw]
  · rfl

/-- `init_circuit_data`. -/
def openCircuit (l : Circuit.Layout) : SRule (fun _ => Circuit.init l) :=
  counted _ [1] [[1, 2]] fun _ _ h => by
    obtain ⟨x, rfl⟩ := lengths_last h
    exact ⟨⟨x, rfl⟩, by rintro _ _ ⟨rfl, _, _, rfl⟩; rfl⟩

/-- `add_circuit_input`. -/
def input : SRule Circuit.input.atRun := counted _ [2, 4] [[1], [2]] fun _ _ h => by
  obtain ⟨a, _, rfl, ha, rest⟩ := lengths_cons h
  obtain ⟨v, rfl, hv⟩ := lengths_one rest
  obtain ⟨x, y, rfl⟩ := two ha
  exact ⟨⟨x, y, v, rfl, hv⟩, by
    rintro _ _ ⟨_, _, _, _, _, _, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;> rfl⟩

/-- `get_circuit_descriptor`. -/
def descriptor (l : Circuit.Layout) : SRule (Circuit.descriptor l).atRun :=
  counted _ [] [[4]] fun _ _ h => by
    cases lengths_nil h
    exact ⟨rfl, by rintro _ _ ⟨rfl, _, _, rfl, _⟩; rfl⟩

/-- `circuit_get_output`. -/
def output (offset : Nat) : SRule (Circuit.output offset).atRun :=
  counted _ [5] [[4, 8]] fun _ _ h => by
    obtain ⟨v, rfl, hv⟩ := lengths_one h
    cases v with
    | nil => cases hv
    | cons p m =>
      refine ⟨⟨p, m, rfl, Nat.succ.inj hv⟩, ?_⟩
      rintro _ _ ⟨rfl, _, _, xs, _, hm, hx, rfl, _⟩
      simp [hm, hx]

/-- `u96_guarantee_verify`. -/
def verify96 : SRule Circuit.verify.atRun := counted _ [1, 1] [[1]] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_two h
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl, _⟩; rfl⟩

/-- The last limb of a comparison. -/
def single96 : SRule (fun _ => Circuit.single) := counted _ [2] [[1]] fun _ _ h => by
  obtain ⟨x, y, rfl⟩ := lengths_span h
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩

/-- One limb of a comparison. -/
def peel96 (k : Nat) : SRule (fun _ => Circuit.peel k) :=
  counted _ [k + k] [[(k - 1) + (k - 1)], [1]] fun _ _ h => by
    obtain ⟨v, rfl, hv⟩ := lengths_one h
    refine ⟨⟨v.take k, v.drop k, by rw [List.take_append_drop],
      by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩, ?_⟩
    rintro _ _ ⟨xs, ys, _, _, _, hx, hy, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩
    · simp only [List.getElem?_cons_zero, List.map_cons, List.map_nil, List.length_append,
        Option.some.injEq, List.cons.injEq, and_true]
      omega
    · rfl

/-- The complete comparison. -/
def compare96 (k : Nat) : SRule (Circuit.compareAll k).atRun := counted _ [1, 2 * k] [[1]] fun _ _ h => by
  obtain ⟨x, _, rfl, rest⟩ := lengths_cell h
  obtain ⟨v, rfl, hv⟩ := lengths_one rest
  exact ⟨⟨x, v, rfl, hv⟩, by rintro _ _ ⟨rfl, _, _, _, rfl, _⟩; rfl⟩

/-- A shape with one value. -/
def Shape.Only (s : Shape) (x : Felt) : Prop := ∀ n v, s.Valid n v → v = [x]

/-- The singleton intervals of the circuit constants. -/
def Shape.is : Shape → Nat → Bool
  | .ty (.mk _ [.nonpositive lo _ _ _]), k => lo == 0 && k == 0
  | .ty (.mk _ [.positive _ hi _ _]), k => hi == 1 && k == 1
  | _, _ => false

theorem Shape.is_only {s : Shape} {k : Nat} (h : s.is k) : s.Only (Felt.ofInt k) := by
  intro n v hv
  unfold Shape.is at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨x, rfl, hx⟩ := cell_of hv
    have low : 0 ≤ nonpositiveInt x := hx.1
    have := x.isLt
    unfold nonpositiveInt at low
    congr 1
    apply Fin.ext
    split at low
    · assumption
    · omega
  · rename_i valid _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨x, rfl, hx⟩ := cell_of hv
    have low : _ ≤ (x.val : Int) := hx.1
    have high : (x.val : Int) ≤ 1 := hx.2
    congr 1
    apply Fin.ext
    change x.val = 1
    omega
  · cases h

/-- `eval_circuit`. The last two operands are the constants zero and one. -/
def evalCircuit (l : Circuit.Layout) (z o : Shape) (hz : z.Only 0) (ho : o.Only 1) :
    SRule (Circuit.evaluate l).atRun where
  inputs := [.cells 1, .cells 1, .cells 4, .cells 1, .cells 4, z, o]
  outputs := [[.cells 1, .cells 1, .cells 5], [.cells 1, .cells 1, .cells 6, .cells 8]]
  valid _ _ _ _ h := by
    cases h with | cons _ t =>
    cases t with | cons _ t =>
    cases t with | cons _ t =>
    cases t with | cons _ t =>
    cases t with | cons _ t =>
    cases t with | cons h₀ t =>
    cases t with | cons h₁ t =>
    cases t
    cases hz _ _ h₀
    cases ho _ _ h₁
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨q, _, len, ⟨rfl, _, rfl⟩ | ⟨rfl, _, _, _, rfl⟩⟩
    · exact ⟨_, rfl, .cons rfl (.cons rfl (.cons (by simp [Shape.Valid, len]) .nil))⟩
    · exact ⟨_, rfl, .cons rfl (.cons rfl (.cons (by simp [Shape.Valid, len])
        (.cons (by simp [Shape.Valid, Circuit.Query.token, len]) .nil)))⟩

/-- `circuit_failure_guarantee_verify`. -/
def failCircuit (z o : Shape) (hz : z.Only 0) (ho : o.Only 1) : SRule Circuit.failure.atRun where
  inputs := [.cells 1, .cells 1, .cells 8, z, o]
  outputs := [[.cells 1, .cells 1, .cells 8]]
  valid _ _ _ _ h := by
    cases h with | cons _ t =>
    cases t with | cons _ t =>
    cases t with | cons _ t =>
    cases t with | cons h₀ t =>
    cases t with | cons h₁ t =>
    cases t
    cases hz _ _ h₀
    cases ho _ _ h₁
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, f, _, _, _, xs, _, len, ⟨_, _, _, _, _, hx, _⟩, rfl⟩
    exact ⟨_, rfl, .cons rfl (.cons rfl (.cons (by simp [Shape.Valid, len, hx]) .nil))⟩

end HairyCairoSpec.Refine.TypedFlow.Safe
