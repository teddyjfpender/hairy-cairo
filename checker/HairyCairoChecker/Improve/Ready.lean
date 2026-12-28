import HairyCairoChecker.Improve.JoinCases
import HairyCairoChecker.Improve.Typing

/-! # The precondition of an operation, from the types of its operands

`ready_sound` proves the table `ready` of `Typing`: if it accepts the types of the operands, they satisfy the
precondition of the operation. An operation without a rule is not ready. Then its precondition stays a premise of the claim that
uses this file. -/

namespace HairyCairoChecker.Improve

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext asInt)

local notation "Value" => HairyCairoSpec.Sierra.Value

namespace Infer

/-! ## Operands of known types -/

variable {R : RunContext}

private theorem no_operand {ins : List Value} (h : Ty.Goods R [] ins) : ins = [] := by
  match ins, h with
  | [], _ => rfl

private theorem one {a : Ty} {ins : List Value} (h : Ty.Goods R [a] ins) : ∃ v, ins = [v] ∧ a.Good R v := by
  match ins, h with
  | [v], h => exact ⟨v, rfl, h.1⟩

private theorem two {a b : Ty} {ins : List Value} (h : Ty.Goods R [a, b] ins) :
    ∃ v w, ins = [v, w] ∧ a.Good R v ∧ b.Good R w := by
  match ins, h with
  | [v, w], h => exact ⟨v, w, rfl, h.1, h.2.1⟩

private theorem three {a b c : Ty} {ins : List Value} (h : Ty.Goods R [a, b, c] ins) :
    ∃ u v w, ins = [u, v, w] ∧ a.Good R u ∧ b.Good R v ∧ c.Good R w := by
  match ins, h with
  | [u, v, w], h => exact ⟨u, v, w, rfl, h.1, h.2.1, h.2.2.1⟩

private theorem four {a b c d : Ty} {ins : List Value} (h : Ty.Goods R [a, b, c, d] ins) :
    ∃ t u v w, ins = [t, u, v, w] ∧ a.Good R t ∧ b.Good R u ∧ c.Good R v ∧ d.Good R w := by
  match ins, h with
  | [t, u, v, w], h => exact ⟨t, u, v, w, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem single {a : Ty} {v : Value} (good : a.Good R v) (h : a.size = 1) : ∃ x, v = [x] := by
  match v, good.length.trans h with
  | [x], _ => exact ⟨x, rfl⟩

private theorem double {a : Ty} {v : Value} (good : a.Good R v) (h : a.size = 2) : ∃ x y, v = [x, y] := by
  match v, good.length.trans h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

private theorem number {a : Ty} {n : Nat} {v : Value} (good : a.Good R v) (h : under a n = true) :
    ∃ x, v = [x] ∧ x.val < n := by
  have : (range a).isSome := by unfold under at h; split at h <;> simp_all
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.mp this
  obtain ⟨z, -, -, rfl⟩ := range_sound e good
  exact ⟨_, rfl, under_sound h good⟩

private theorem whole_number {a : Ty} {s : Int × Int} {v : Value} (good : a.Good R v) (h : signed a = some s) :
    ∃ x, v = [x] ∧ s.1 ≤ asInt x ∧ asInt x ≤ s.2 ∧ -(2 ^ 128) ≤ asInt x := by
  have e := h
  simp only [signed, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨lo, hi⟩, e, lim⟩ := e
  obtain ⟨z, -, -, rfl⟩ := range_sound e good
  have := signed_sound h good
  refine ⟨_, rfl, this.1, this.2, ?_⟩
  dsimp only at lim
  split at lim
  · cases lim; dsimp only at this; omega
  · cases lim

private theorem inside_sound {a : Ty} {lo hi : Int} {v : Value} (good : a.Good R v) (h : inside a lo hi = true) :
    ∃ x, v = [x] ∧ lo ≤ asInt x ∧ asInt x ≤ hi ∧ -(2 ^ 128) ≤ asInt x := by
  simp only [inside, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨s, e, l, r⟩ := h
  obtain ⟨x, rfl, a, b, c⟩ := whole_number good e
  exact ⟨x, rfl, by omega, by omega, c⟩

private theorem positive_sound {a : Ty} {x : Felt} (good : a.Good R [x]) (h : positive a = true) : 0 < x.val := by
  unfold positive at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨z, l, r, e⟩ := good
    cases e
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
    omega
  · obtain ⟨c, mem, ne⟩ := good.2
    cases List.mem_singleton.mp mem
    exact Nat.pos_of_ne_zero fun zero => ne (Fin.ext zero)
  · cases h

private theorem limbs_sound {a : Ty} {v : Value} (good : a.Good R v) (h : limbs a = true) :
    ∃ x y, v = [x, y] ∧ x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 := by
  unfold limbs at h
  split at h
  · rename_i ts
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    match ts, h.1, h.2, good with
    | [s, t], _, all, good =>
      obtain ⟨a, _, rfl, ga, b, _, rfl, gb, e⟩ := good
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at all
      obtain ⟨x, rfl, lx⟩ := number ga all.1
      obtain ⟨y, rfl, ly⟩ := number gb all.2
      cases e
      exact ⟨x, y, rfl, lx, ly⟩
  · cases h

private theorem quads_sound {a : Ty} {v : Value} (good : a.Good R v) (h : quads a = true) :
    ∃ x y z w, v = [x, y, z, w] ∧ x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ z.val < 2 ^ 128 ∧ w.val < 2 ^ 128 := by
  unfold quads at h
  split at h
  · rename_i ts
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    match ts, h.1, h.2, good with
    | [s, t, u, v], _, all, good =>
      obtain ⟨_, _, rfl, ga, _, _, rfl, gb, _, _, rfl, gc, _, _, rfl, gd, e⟩ := good
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at all
      obtain ⟨x, rfl, lx⟩ := number ga all.1
      obtain ⟨y, rfl, ly⟩ := number gb all.2.1
      obtain ⟨z, rfl, lz⟩ := number gc all.2.2.1
      obtain ⟨w, rfl, lw⟩ := number gd all.2.2.2
      cases e
      exact ⟨x, y, z, w, rfl, lx, ly, lz, lw⟩
  · cases h

/-- A divisor of two limbs that is not zero is positive. -/
private theorem wide_positive {d e : Felt} (h : ∃ c ∈ [d, e], c ≠ 0) : 0 < Sierra.wideValue d e := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  obtain ⟨c, mem, ne⟩ := h
  simp only [Sierra.wideValue] at zero
  have hd : d.val = 0 := by omega
  have he : e.val = 0 := by omega
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ne (Fin.ext hd)
  · cases List.mem_singleton.mp mem; exact ne (Fin.ext he)

/-- The charge is small. -/
private theorem modest_sound {k : Nat} {counts : List Nat} (h : modest k counts = true) (costs : Trust.BuiltinCosts R) :
    R.charge k counts < 2 ^ 128 := by
  simp only [modest, Bool.and_eq_true, decide_eq_true_eq] at h
  exact charge_small h.1 h.2 costs

private theorem widest_max : ∀ (ts : List Ty) (m : Nat), (ts.map Ty.size).foldl max m = max m (Ty.widest ts)
  | [], m => by simp [Ty.widest]
  | t :: ts, m => by simp only [List.map_cons, List.foldl_cons, widest_max ts, Ty.widest]; omega

/-- A value of an enum has a selector of the enum and a payload of the widest variant. -/
private theorem enum_view {ts : List Ty} {v : Value} (good : (Ty.enum ts).Good R v) :
    ∃ k inner, v = Shape.selector ts.length k :: inner ∧ k < ts.length ∧ inner.length = Ty.widest ts := by
  obtain ⟨k, pad, w, rfl, len, good⟩ := good
  obtain ⟨_, look, -⟩ := Ty.goodAt_iff.mp good
  exact ⟨k, _, rfl, (List.getElem?_eq_some_iff.mp look).1, by rw [List.length_append, len]⟩

private theorem truth_view {v : Value} (good : truth.Good R v) : ∃ x, v = [Sierra.bit x] := by
  obtain ⟨k, inner, rfl, lt, len⟩ := enum_view good
  cases List.eq_nil_of_length_eq_zero (len.trans (by simp [Ty.widest, Ty.size, Ty.total]))
  match k, lt with
  | 0, _ => exact ⟨false, by decide⟩
  | 1, _ => exact ⟨true, by decide⟩

private theorem singles_of : ∀ {as : List Ty} {vs : List Value}, Ty.Goods R as vs → (as.all (·.size == 1)) = true →
    ∃ xs : Value, vs = Sierra.singles xs ∧ xs.length = as.length
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | a :: as, v :: vs, h, all => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
    obtain ⟨x, rfl⟩ := single h.1 all.1
    obtain ⟨xs, rfl, len⟩ := singles_of h.2 all.2
    exact ⟨x :: xs, rfl, by simp [len]⟩

private theorem sizes_of : ∀ {as : List Ty} {vs : List Value}, Ty.Goods R as vs → vs.map List.length = as.map Ty.size
  | [], [], _ => rfl
  | a :: as, v :: vs, h => by simp [h.1.length, sizes_of h.2]

/-- Two whole numbers whose differences lie below `n`. -/
private theorem near_sound {a b : Ty} {n : Int} {v w : Value} (g : a.Good R v) (g' : b.Good R w)
    (h : (match signed a, signed b with
      | some x, some y => x.2 - y.1 < n && y.2 - x.1 < n
      | _, _ => false) = true) :
    ∃ x y, v = [x] ∧ w = [y] ∧ asInt x - asInt y < n ∧ asInt y - asInt x < n := by
  split at h
  · rename_i s t es et
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, rfl, a, b, -⟩ := whole_number g es
    obtain ⟨y, rfl, c, d, -⟩ := whole_number g' et
    exact ⟨x, y, rfl, rfl, by omega, by omega⟩
  · cases h

/-! ## Soundness -/

set_option hygiene false in
/-- Preconditions that only ask for the sizes of the operands, or for a cursor and a bounded number.
`good` says that the operands have their types and `h` what the check found. -/
local macro "plain_operands " good:ident h:ident : tactic => `(tactic| first
  | exact no_operand $good
  | (obtain ⟨v, rfl, g⟩ := one $good; obtain ⟨x, rfl⟩ := single g $h; exact ⟨x, rfl⟩)
  | (obtain ⟨v, rfl, g⟩ := one $good; obtain ⟨x, y, rfl⟩ := double g $h; exact ⟨x, y, rfl⟩)
  | (obtain ⟨v, rfl, g⟩ := one $good; exact ⟨v, rfl, g.length.trans $h⟩)
  | (obtain ⟨v, w, rfl, g, g'⟩ := two $good
     obtain ⟨x, rfl⟩ := single g (And.left $h); obtain ⟨y, rfl⟩ := single g' (And.right $h)
     exact ⟨x, y, rfl⟩)
  | (obtain ⟨v, w, rfl, g, g'⟩ := two $good
     obtain ⟨p, rfl⟩ := single g (And.left $h); obtain ⟨x, rfl, small⟩ := number g' (And.right $h)
     exact ⟨p, x, rfl, small⟩))

open HairyCairoChecker.Gas.Pointers in
/-- Operands that `readyRare` accepts satisfy the precondition. -/
theorem readyRare_sound {i : Impl} {ss : List Ty} {ins : List Value} (h : readyRare i ss = true)
    (good : Ty.Goods R ss ins) : ((strictSem i) R).pre ins := by
  unfold readyRare at h
  split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  all_goals try plain_operands good h
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl⟩ := single g'.1 h.2
    obtain ⟨c, mem, ne⟩ := g'.2
    cases List.mem_singleton.mp mem
    exact ⟨x, y, rfl, ne⟩
  · rename_i n _
    obtain ⟨v, rfl, g⟩ := one good
    have len := g.length.trans h
    exact ⟨v.take n, v.drop n, by rw [List.take_append_drop], by rw [List.length_take]; omega,
      by rw [List.length_drop]; omega⟩
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨r, rfl⟩ := single g h.1
    exact ⟨r, w, rfl, g'.length.trans h.2⟩
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨p, q, rfl⟩ := double g h.1
    exact ⟨p, q, w, rfl, g'.length.trans h.2⟩

open HairyCairoChecker.Gas.Pointers in
attribute [local irreducible] Sierra.Curve.On in
set_option maxHeartbeats 1000000 in
/-- **Operands of these types satisfy the precondition.** -/
theorem ready_sound {i : Impl} {ss : List Ty} {ins : List Value} (h : ready i ss = true) (good : Ty.Goods R ss ins)
    (costs : Trust.BuiltinCosts R) : ((strictSem i) R).pre ins := by
  unfold ready at h
  split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  all_goals first
    | exact trivial
    | (obtain ⟨v, rfl, -⟩ := one good; exact ⟨v, rfl⟩)
    | plain_operands good h
    | skip
  · obtain ⟨v, w, rfl, g, g'⟩ := two good; exact ⟨v, w, rfl, by rw [g.length, g'.length, h]⟩
  -- gas
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := single g h.1.1; obtain ⟨y, rfl, small⟩ := number g' h.1.2
    exact ⟨⟨x, y, rfl, small⟩, modest_sound h.2 costs⟩
  · obtain ⟨v, w, p, rfl, g, g', table⟩ := three good
    obtain ⟨x, rfl⟩ := single g h.1.1; obtain ⟨y, rfl, small⟩ := number g' h.1.2
    cases table
    exact ⟨x, y, _, rfl, small, modest_sound h.2 costs⟩
  -- arrays
  · obtain ⟨v, w, rfl, g, -⟩ := two good
    obtain ⟨x, y, rfl⟩ := double g h
    exact ⟨x, y, w, rfl⟩
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨x, y, rfl⟩ := double g h
    show (Sierra.arrayLength _).pre _
    unfold Sierra.arrayLength
    split <;> exact ⟨x, y, rfl⟩
  · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
    obtain ⟨p, rfl⟩ := single g h.1.1; obtain ⟨x, y, rfl⟩ := double g' h.1.2; obtain ⟨i, rfl, li⟩ := number g'' h.2
    exact ⟨p, x, y, i, rfl, li⟩
  · obtain ⟨u, v, w, z, rfl, g, g', g'', g'''⟩ := four good
    obtain ⟨p, rfl⟩ := single g h.1.1.1; obtain ⟨x, y, rfl⟩ := double g' h.1.1.2
    obtain ⟨i, rfl, li⟩ := number g'' h.1.2; obtain ⟨l, rfl, ll⟩ := number g''' h.2
    exact ⟨p, x, y, i, l, rfl, li, ll⟩
  -- arithmetic
  iterate 3
    · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
      obtain ⟨p, rfl⟩ := single g h.1.1; obtain ⟨x, rfl, lx⟩ := number g' h.1.2; obtain ⟨y, rfl, ly⟩ := number g'' h.2
      exact ⟨p, x, y, rfl, lx, ly⟩
  iterate 2
    · obtain ⟨v, w, rfl, g, g'⟩ := two good
      obtain ⟨x, rfl, lx⟩ := number g h.1; obtain ⟨y, rfl, ly⟩ := number g' h.2
      exact ⟨x, y, rfl, lx, ly⟩
  iterate 4
    · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
      obtain ⟨p, rfl⟩ := single g h.1.1.1; obtain ⟨x, rfl, lx⟩ := number g' h.1.1.2
      obtain ⟨y, rfl, ly⟩ := number g'' h.1.2
      exact ⟨p, x, y, rfl, lx, ly, positive_sound g'' h.2⟩
  · obtain ⟨v, w, rfl, -, g⟩ := two good
    obtain ⟨x, rfl⟩ := single g h
    exact ⟨v, x, rfl⟩
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨p, rfl⟩ := single g h.1; obtain ⟨x, y, rfl, lx, ly⟩ := limbs_sound g' h.2
    exact ⟨p, x, y, rfl, lx, ly⟩
  · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
    obtain ⟨p, rfl⟩ := single g h.1.1; obtain ⟨x, y, rfl, lx, ly⟩ := limbs_sound g' h.1.2
    obtain ⟨d, e, rfl, ld, le⟩ := limbs_sound g''.1 h.2
    exact ⟨p, x, y, d, e, rfl, lx, ly, ld, le, wide_positive g''.2⟩
  -- casts
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := single g h.1.1; obtain ⟨y, rfl, small⟩ := number g' h.1.2
    obtain ⟨s, e, le⟩ := Option.any_eq_true _ _ |>.mp h.2
    have u := h.1.2
    unfold under at u
    rw [e] at u
    simp only [Bool.and_eq_true, decide_eq_true_eq] at u le
    refine ⟨x, y, rfl, ?_, small⟩
    obtain ⟨z, l, r, same⟩ := range_sound e g'
    cases same
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
    omega
  iterate 2
    · obtain ⟨v, w, rfl, g, g'⟩ := two good
      obtain ⟨s, e⟩ := Option.isSome_iff_exists.mp h.2
      obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl, -, -, small⟩ := whole_number g' e
      exact ⟨x, y, rfl, small⟩
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl, -, lt, small⟩ := inside_sound g' h.2
    exact ⟨x, y, rfl, small, by omega⟩
  · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
    obtain ⟨p, rfl⟩ := single g h.1.1; obtain ⟨x, rfl, a, b, -⟩ := inside_sound g' h.1.2
    obtain ⟨y, rfl, c, d, -⟩ := inside_sound g'' h.2
    exact ⟨p, x, y, rfl, a, by omega, c, by omega⟩
  · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
    obtain ⟨p, rfl⟩ := single g h.1; obtain ⟨x, y, rfl, rfl, l, r⟩ := near_sound g' g'' h.2
    exact ⟨p, x, y, rfl, by omega, by omega⟩
  -- products, truth values and enums
  iterate 2
    · obtain ⟨v, w, rfl, -, a, _, rfl, ga, b, _, rfl, gb, c, _, rfl, gc, d, _, rfl, gd, rfl⟩ := two good
      obtain ⟨x, rfl, lx⟩ := number ga h.1.1.1; obtain ⟨y, rfl, ly⟩ := number gb h.1.1.2
      obtain ⟨hi, rfl⟩ := single gc h.1.2; obtain ⟨lo, rfl⟩ := single gd h.2
      exact ⟨v, x, y, hi, lo, rfl, lx, ly⟩
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨x, rfl⟩ := truth_view g
    exact ⟨x, rfl⟩
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := truth_view g; obtain ⟨y, rfl⟩ := truth_view g'
    exact ⟨x, y, rfl⟩
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨x, rfl, small⟩ := number g h
    exact ⟨x, rfl, small⟩
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨k, inner, rfl, lt, len⟩ := enum_view g
    subst h
    rename_i ts
    match ts with
    | [] => exact trivial
    | [a] =>
      cases (show k = 0 by simpa using lt)
      exact ⟨inner, rfl, by simpa [Ty.widest] using len⟩
    | [a, b] =>
      refine ⟨_, inner, rfl, by simpa [Ty.widest] using len, ?_⟩
      match k, lt with
      | 0, _ => exact .inl (show Shape.selector 2 0 = 0 by decide)
      | 1, _ => exact .inr (show Shape.selector 2 1 = 1 by decide)
    | a :: b :: c :: ts =>
      refine ⟨_, inner, rfl, ?_, k, by simpa using lt, ?_⟩
      · exact (len.trans (Nat.zero_max _).symm).trans (widest_max (a :: b :: c :: ts) 0).symm
      · simp [Shape.selector]
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨k, inner, rfl, lt, len⟩ := enum_view g
    obtain ⟨⟨rfl, rfl⟩, long⟩ := h
    refine ⟨_, inner, rfl, len, k, by simpa using lt, ?_⟩
    rw [Shape.selector, ite_eq_right (by omega), List.length_map]
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨k, inner, rfl, lt, len⟩ := enum_view g
    obtain ⟨two, rfl⟩ := h
    rw [two] at lt ⊢
    refine ⟨_, inner, rfl, len, ?_⟩
    match k, lt with
    | 0, _ => exact .inl (by decide)
    | 1, _ => exact .inr (by decide)
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨k, inner, rfl, lt, len⟩ := enum_view g
    obtain ⟨one, rfl⟩ := h
    rw [one] at lt ⊢
    cases (show k = 0 by omega)
    exact ⟨inner, rfl, len⟩
  · obtain ⟨v, rfl, g⟩ := one good
    obtain ⟨k, inner, rfl, lt, -⟩ := enum_view g
    exact (Nat.not_lt_zero k lt).elim
  -- wide division, points and ranges
  · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
    obtain ⟨p, rfl⟩ := single g h.1.1; obtain ⟨x, y, z, w, rfl, lx, ly, lz, lw⟩ := quads_sound g' h.1.2
    obtain ⟨d, e, rfl, ld, le⟩ := limbs_sound g''.1 h.2
    exact ⟨p, x, y, z, w, d, e, rfl, lx, ly, lz, lw, ld, le, wide_positive g''.2⟩
  · obtain ⟨v, rfl, g⟩ := one good
    rcases g with rfl | ⟨x, y, rfl, on⟩
    · exact ⟨0, 0, rfl, fun _ => rfl⟩
    · exact ⟨x, y, rfl, fun zero => absurd zero (CurveProof.ordinate_nonzero on)⟩
  · obtain ⟨v, rfl, x, y, p, a, b, rfl, on, cells, start⟩ := one good
    exact ⟨x, y, p, a, b, rfl, on, cells, start⟩
  · obtain ⟨v, w, rfl, ⟨x, y, p, a, b, rfl, on, -⟩, g⟩ := two good
    obtain ⟨c, d, rfl, on'⟩ := point_on g
    exact ⟨x, y, p, c, d, rfl, on, on'⟩
  · obtain ⟨r, s, k, a, rfl, g, g', g'', g'''⟩ := four good
    obtain ⟨r, rfl⟩ := single g h.1.1.1; obtain ⟨k, rfl⟩ := single g'' h.1.2; obtain ⟨x, y, rfl⟩ := double g''' h.2
    match s, g'.length.trans h.1.1.2 with
    | [u, v, p], _ => exact ⟨r, u, v, p, k, x, y, rfl⟩
  · obtain ⟨u, v, w, rfl, g, g', g''⟩ := three good
    obtain ⟨p, rfl⟩ := single g h.1; obtain ⟨x, y, rfl, rfl, l, r⟩ := near_sound g' g'' h.2
    exact ⟨p, x, y, rfl, by omega, by omega⟩
  -- builtins and the host
  · match ins, good with
    | v :: vs, good =>
      obtain ⟨x, rfl⟩ := single good.1 h.1.1
      obtain ⟨xs, rfl, len⟩ := singles_of good.2 h.2
      exact ⟨x, xs, rfl, len.trans h.1.2⟩
  · match ins, good with
    | v :: w :: vs, good =>
      obtain ⟨x, rfl⟩ := single good.1 h.1.1
      obtain ⟨y, rfl⟩ := single good.2.1 h.1.2
      exact ⟨x, y, vs, rfl, (sizes_of good.2.2).trans h.2⟩
  · exact readyRare_sound h good

end Infer

end HairyCairoChecker.Improve
