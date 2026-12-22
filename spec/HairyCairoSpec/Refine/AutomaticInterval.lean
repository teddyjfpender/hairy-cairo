import HairyCairoSpec.Refine.AutomaticSigned
import HairyCairoSpec.Sierra.Libfuncs.FieldCast
import HairyCairoSpec.Sierra.Libfuncs.Divmod
import HairyCairoSpec.Sierra.Libfuncs.Narrow

/-! # Interval arithmetic on bounded integers

Every scalar integer domain is a set of integers `lo ≤ z ≤ hi`, possibly without
zero, encoded as field residues. `Cell.span` recovers that set and `span_iff`
proves that the encoding is exact. The rules below need only inclusions between
such sets, so one theorem covers every width and every bound: conversions,
endpoint tests, sums, differences, products, splits, checked casts and division.
No rule names a particular type. An output domain that is too small for the
integers the relation can produce fails the decidable side condition.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- The integers between two inclusive bounds, without zero when flagged. -/
structure Span where
  /-- Least integer. -/
  lo : Int
  /-- Greatest integer. -/
  hi : Int
  /-- Zero is excluded. -/
  nz : Bool
  deriving DecidableEq, Repr

namespace Span

/-- Membership of an integer. -/
def Has (s : Span) (z : Int) : Prop := s.lo ≤ z ∧ z ≤ s.hi ∧ (s.nz = true → z ≠ 0)

instance (s : Span) (z : Int) : Decidable (s.Has z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Zero cannot occur, by the flag or by the bounds. -/
def nonzero (s : Span) : Bool := s.nz || decide (0 < s.lo) || decide (s.hi < 0)

theorem Has.nonzero {s : Span} {z : Int} (h : s.Has z) (n : s.nonzero = true) : z ≠ 0 := by
  obtain ⟨lo, hi, nz⟩ := h
  simp only [Span.nonzero, Bool.or_eq_true, decide_eq_true_eq] at n
  rcases n with (n | n) | n
  · exact nz n
  · omega
  · omega

/-- Every integer between the bounds, and zero unless the source excludes it. -/
def covers (t : Span) (lo hi : Int) (nz : Bool) : Prop :=
  t.lo ≤ lo ∧ hi ≤ t.hi ∧ (t.nz = true → nz = true)

instance (t : Span) (lo hi : Int) (nz : Bool) : Decidable (t.covers lo hi nz) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem covers.has {t : Span} {lo hi z : Int} {nz : Bool} (h : t.covers lo hi nz)
    (l : lo ≤ z) (u : z ≤ hi) (n : nz = true → z ≠ 0) : t.Has z :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, fun e => n (h.2.2 e)⟩

end Span

/-- The integers encoded by a scalar domain. Tokens, pointers, addresses, plain
field elements and words wider than 128 bits have no span. -/
def Cell.span : Cell → Option Span
  | .word b => if b ≤ 128 then some ⟨0, ((2^b : Nat) : Int) - 1, false⟩ else none
  | .divisor b _ => if b ≤ 128 then some ⟨0, ((2^b : Nat) : Int) - 1, true⟩ else none
  | .signed b => if b ≤ 128 then some ⟨-signedBound b, signedBound b - 1, false⟩ else none
  | .positive lo hi _ _ => some ⟨lo, hi, false⟩
  | .crossing lo hi _ nz => some ⟨lo, hi, nz⟩
  | .carry hi _ => some ⟨0, hi, false⟩
  | .nonzeroCarry hi _ => some ⟨0, hi, true⟩
  | .nonpositive lo hi nz _ => some ⟨lo, hi, nz⟩
  | _ => none

private theorem natural_iff {hi : Int} (small : hi < PRIME) (x : Felt) (nz : Bool) :
    (((x.val : Int) ≤ hi) ∧ (nz = true → x.val ≠ 0)) ↔
      ∃ z, (Span.mk 0 hi nz).Has z ∧ x = Felt.ofInt z := by
  constructor
  · rintro ⟨h, n⟩
    refine ⟨x.val, ⟨by simp, h, fun e => by have := n e; omega⟩, Fin.ext ?_⟩
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
    rfl
  · rintro ⟨z, ⟨lo, up, n⟩, rfl⟩
    simp only at lo up n
    rw [Felt.val_ofInt_of_nonneg lo (by omega)]
    exact ⟨by omega, fun e => by have := n e; omega⟩

/-- The span is exactly the encoded set. -/
theorem Cell.span_iff {c : Cell} {s : Span} (h : c.span = some s) (x : Felt) :
    c.ok x ↔ ∃ z, s.Has z ∧ x = Felt.ofInt z := by
  have big : ∀ b ≤ 128, ((2^b : Nat) : Int) - 1 < PRIME := by
    intro b hb
    have p : 2^b ≤ 2^128 := Nat.pow_le_pow_right (by decide) hb
    have : 2^128 < PRIME := by decide
    omega
  cases c <;> simp only [Cell.span] at h <;> try contradiction
  case word b =>
    split at h <;> cases h
    rename_i small
    rw [← natural_iff (big b small)]
    simp only [Cell.ok]
    constructor
    · intro h; exact ⟨by omega, by simp⟩
    · intro h; have := h.1; omega
  case divisor b pos =>
    split at h <;> cases h
    rename_i small
    rw [← natural_iff (big b small)]
    simp only [Cell.ok]
    constructor
    · intro h; exact ⟨by omega, fun _ => by omega⟩
    · intro h; have := h.1; have := h.2 trivial; omega
  case signed b =>
    split at h <;> cases h
    rename_i small
    rw [signed_iff small]
    constructor
    · rintro ⟨z, lo, hi, rfl⟩; exact ⟨z, ⟨lo, by simp only; omega, by simp⟩, rfl⟩
    · rintro ⟨z, ⟨lo, hi, _⟩, rfl⟩; exact ⟨z, lo, by simp only at hi; omega, rfl⟩
  case positive lo hi valid w =>
    cases h
    simp only [Cell.ok]
    constructor
    · intro h
      obtain ⟨z, ⟨_, up, _⟩, eq⟩ := (natural_iff valid.2.2 x false).mp ⟨h.2, by simp⟩
      refine ⟨z, ⟨?_, up, by simp⟩, eq⟩
      subst eq
      rw [Felt.val_ofInt_of_nonneg (by assumption) (by simp only at up; omega)] at h
      simp only; omega
    · rintro ⟨z, ⟨low, up, _⟩, rfl⟩
      simp only at low up
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
      omega
  case crossing lo hi valid nz =>
    cases h
    simp only [Cell.ok]
    constructor
    · intro h
      refine ⟨asInt x, ⟨h.1, h.2.1, fun e zero => h.2.2 e ?_⟩, (ofInt_asInt x).symm⟩
      have eq := ofInt_asInt x
      rw [zero] at eq
      rw [← eq]
      decide
    · rintro ⟨z, ⟨low, up, n⟩, rfl⟩
      simp only at low up n
      rw [asInt_ofInt (by omega) (by omega)]
      refine ⟨low, up, fun e zero => n e ?_⟩
      have eq := asInt_ofInt (n := z) (by omega) (by omega)
      rw [← eq, asInt, zero]
      decide
  case carry hi valid =>
    cases h
    rw [← natural_iff (by have := PRIME_eq; omega)]
    simp [Cell.ok]
  case nonzeroCarry hi valid =>
    cases h
    rw [← natural_iff (by have := PRIME_eq; omega)]
    simp only [Cell.ok]
    constructor
    · intro h; exact ⟨by omega, fun _ => by omega⟩
    · intro h; have := h.1; have := h.2 trivial; omega
  case nonpositive lo hi nz valid =>
    cases h
    rw [nonpositive_iff valid]
    constructor
    · rintro ⟨z, l, u, n, rfl⟩; exact ⟨z, ⟨l, u, n⟩, rfl⟩
    · rintro ⟨z, ⟨l, u, n⟩, rfl⟩; exact ⟨z, l, u, n, rfl⟩

/-! ## The encoding is a ring homomorphism, injective on short intervals -/

theorem ofInt_add (x y : Int) : Felt.ofInt (x + y) = Felt.ofInt x + Felt.ofInt y := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofInt, Felt.val_ofInt, Felt.val_ofInt]
  simp only [PRIME_eq]
  omega

theorem ofInt_sub (x y : Int) : Felt.ofInt (x - y) = Felt.ofInt x - Felt.ofInt y := by
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_ofInt, Felt.val_ofInt, Felt.val_ofInt]
  simp only [PRIME_eq]
  omega

theorem ofInt_mul (x y : Int) : Felt.ofInt (x * y) = Felt.ofInt x * Felt.ofInt y := by
  apply Fin.ext
  have pos : (0 : Int) < PRIME := by decide
  rw [Felt.val_mul, Felt.val_ofInt, Felt.val_ofInt, Felt.val_ofInt, Int.mul_emod]
  have hx := Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ne_of_gt pos))
  have hy := Int.toNat_of_nonneg (Int.emod_nonneg y (Int.ne_of_gt pos))
  rw [← hx, ← hy, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
  simp only [Int.toNat_natCast]

theorem ofInt_inj {x y : Int} (close : x - y < PRIME ∧ y - x < PRIME)
    (h : Felt.ofInt x = Felt.ofInt y) : x = y := by
  have h := congrArg Fin.val h
  rw [Felt.val_ofInt, Felt.val_ofInt] at h
  simp only [PRIME_eq] at close h
  omega

/-! ## Conversions -/

/-- Inclusion of the encoded integers. -/
def widen {a b : Cell} {s t : Span} (ha : a.span = some s) (hb : b.span = some t)
    (fit : t.covers s.lo s.hi s.nonzero) : Rule (fun _ => passthrough) :=
  coerce a b fun x hx => by
    obtain ⟨z, h, rfl⟩ := (Cell.span_iff ha x).mp hx
    exact (Cell.span_iff hb _).mpr ⟨z, fit.has h.1 h.2.1 h.nonzero, rfl⟩

/-! ## Endpoint tests -/

/-- `t` keeps every integer of `s` other than `k`. `k` is inside `s`, so no
second integer of `s` has its residue. -/
def Span.trims (s t : Span) (k : Int) : Prop :=
  s.hi - s.lo < PRIME ∧ s.lo ≤ k ∧ k ≤ s.hi ∧
  t.covers (if k = s.lo then s.lo + 1 else s.lo) (if k = s.hi then s.hi - 1 else s.hi)
    (s.nonzero || k == 0)

instance (s t : Span) (k : Int) : Decidable (s.trims t k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Remove one endpoint. The hit branch returns nothing. -/
def trimSpan {a b : Cell} {s t : Span} {k : Int} (ha : a.span = some s) (hb : b.span = some t)
    (fit : s.trims t k) : Rule (fun _ => boundedTrim k) where
  inputs := [scalar a]
  outputs := [[], [scalar b]]
  eval vs := if part (vs.headD []) 0 = Felt.ofInt k then (0, []) else (1, vs)
  valid := by
    intro _ h
    obtain ⟨x, _, rfl, hx, he⟩ := takeCell h
    cases he
    by_cases hit : part ([[x]].headD []) 0 = Felt.ofInt k
    · rw [ite_eq_left hit]
      exact ⟨[], rfl, .nil, fun _ => ⟨⟨x, rfl⟩, boundedTrim_det _, x, rfl, .inl ⟨rfl, hit, rfl⟩⟩⟩
    · rw [ite_eq_right hit]
      refine ⟨_, rfl, .cons (.cons ?_ .nil) .nil, fun _ =>
        ⟨⟨x, rfl⟩, boundedTrim_det _, x, rfl, .inr ⟨rfl, hit, rfl⟩⟩⟩
      obtain ⟨z, hz, rfl⟩ := (Cell.span_iff ha x).mp hx
      have ne : z ≠ k := fun e => hit (by rw [e]; rfl)
      obtain ⟨_, _, _, cover⟩ := fit
      refine (Cell.span_iff hb _).mpr ⟨z, cover.has ?_ ?_ ?_, rfl⟩
      · have := hz.1; split <;> omega
      · have := hz.2.1; split <;> omega
      · intro n
        simp only [Bool.or_eq_true, beq_iff_eq] at n
        rcases n with n | n
        · exact hz.nonzero n
        · exact fun e => ne (e.trans n.symm)

/-! ## Exact sums, differences and products -/

/-- Bounded operations that the backend computes in the field. -/
inductive SpanOp where
  /-- Sum. -/
  | add
  /-- Difference. -/
  | sub
  /-- Product. -/
  | mul
  deriving DecidableEq, Repr

/-- The field operation. -/
def SpanOp.field : SpanOp → Felt → Felt → Felt
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- The integer operation. -/
def SpanOp.int : SpanOp → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

theorem SpanOp.exact (op : SpanOp) (x y : Int) :
    op.field (Felt.ofInt x) (Felt.ofInt y) = Felt.ofInt (op.int x y) := by
  cases op
  · exact (ofInt_add x y).symm
  · exact (ofInt_sub x y).symm
  · exact (ofInt_mul x y).symm

/-- The least and greatest results over the endpoints. -/
def SpanOp.range (op : SpanOp) (s t : Span) : Int × Int :=
  let corners := [op.int s.lo t.lo, op.int s.lo t.hi, op.int s.hi t.lo, op.int s.hi t.hi]
  (corners.foldl min (op.int s.lo t.lo), corners.foldl max (op.int s.lo t.lo))

private theorem between {l h x : Int} (y : Int) (lo : l ≤ x) (hi : x ≤ h) :
    min (l * y) (h * y) ≤ x * y ∧ x * y ≤ max (l * y) (h * y) := by
  rcases Int.le_total 0 y with p | n
  · have := Int.mul_le_mul_of_nonneg_right lo p
    have := Int.mul_le_mul_of_nonneg_right hi p
    omega
  · have := Int.mul_le_mul_of_nonpos_right lo n
    have := Int.mul_le_mul_of_nonpos_right hi n
    omega

theorem SpanOp.bounds (op : SpanOp) {s t : Span} {x y : Int}
    (hx : s.lo ≤ x ∧ x ≤ s.hi) (hy : t.lo ≤ y ∧ y ≤ t.hi) :
    (op.range s t).1 ≤ op.int x y ∧ op.int x y ≤ (op.range s t).2 := by
  cases op
  · simp only [SpanOp.range, SpanOp.int, List.foldl_cons, List.foldl_nil]; omega
  · simp only [SpanOp.range, SpanOp.int, List.foldl_cons, List.foldl_nil]; omega
  · simp only [SpanOp.range, SpanOp.int, List.foldl_cons, List.foldl_nil]
    have a := between y hx.1 hx.2
    have b := between s.lo hy.1 hy.2
    have c := between s.hi hy.1 hy.2
    simp only [Int.mul_comm _ s.lo, Int.mul_comm _ s.hi] at b c
    omega

/-- The integer result, never a wrapped residue. -/
def combineSpans {a b c : Cell} {s t u : Span} (op : SpanOp) (ha : a.span = some s)
    (hb : b.span = some t) (hc : c.span = some u)
    (fit : u.covers (op.range s t).1 (op.range s t).2 false) :
    Rule (fun _ => felt252BinOp op.field) :=
  single _ [scalar a, scalar b] [scalar c]
    (fun vs => [[op.field (part (vs.headD []) 0) (part (vs[1]?.getD []) 0)]])
    (felt252BinOp_det _) fun _ hv => by
      obtain ⟨x, _, rfl, hx, h⟩ := takeCell hv
      obtain ⟨y, _, rfl, hy, he⟩ := takeCell h
      cases he
      refine ⟨.cons (.cons ?_ .nil) .nil, ⟨x, y, rfl⟩, rfl, x, y, rfl, rfl⟩
      obtain ⟨m, hm, rfl⟩ := (Cell.span_iff ha x).mp hx
      obtain ⟨n, hn, rfl⟩ := (Cell.span_iff hb y).mp hy
      have r := op.bounds (s := s) (t := t) ⟨hm.1, hm.2.1⟩ ⟨hn.1, hn.2.1⟩
      exact (Cell.span_iff hc _).mpr ⟨op.int m n, fit.has r.1 r.2 (by simp), op.exact m n⟩

/-! ## Checked splits and casts -/

/-- Machine integers: the range on which `asInt` recovers the integer. -/
def Span.machine (s : Span) : Prop := -(2^128) ≤ s.lo ∧ s.hi < 2^128

instance (s : Span) : Decidable s.machine := inferInstanceAs (Decidable (_ ∧ _))

theorem Span.machine.read {s : Span} {z : Int} (m : s.machine) (h : s.Has z) :
    asInt (Felt.ofInt z) = z :=
  asInt_ofInt (by have := m.1; have := h.1; omega) (by have := m.2; have := h.2.1; omega)

/-- A decision on one scalar after a range-check pointer. -/
private def forkRule (a : Cell) (outs : List (List Ty)) (sem : LibfuncSem)
    (f : Felt → Felt → Nat × List Value)
    (law : ∀ p x, a.ok x → ∃ b ys ts, f p x = (b, ys) ∧ outs[b]? = some ts ∧ Typed ts ys ∧
      sem.pre [[p], [x]] ∧ sem.Deterministic ∧ sem.rel b [[p], [x]] ys) : Rule (fun _ => sem) where
  inputs := [scalar .rc, scalar a]
  outputs := outs
  eval vs := f (part (vs.headD []) 0) (part (vs[1]?.getD []) 0)
  valid := by
    intro _ h
    obtain ⟨p, _, rfl, _, h⟩ := takeCell h
    obtain ⟨x, _, rfl, hx, he⟩ := takeCell h
    cases he
    obtain ⟨b, ys, ts, eq, br, typed, step⟩ := law p x hx
    change ∃ ts, outs[(f p x).1]? = some ts ∧ Typed ts (f p x).2 ∧
      ∀ _ : RunContext, _ ∧ _ ∧ sem.rel (f p x).1 _ (f p x).2
    rw [eq]
    exact ⟨ts, br, typed, fun _ => step⟩

private theorem pointerOnly (p : Felt) : Typed [scalar .rc] [[p]] := .cons (.cons trivial .nil) .nil

private theorem pointerAnd {c : Cell} (p : Felt) {x : Felt} (h : c.ok x) :
    Typed [scalar .rc, scalar c] [[p], [x]] := .cons (.cons trivial .nil) (.cons (.cons h .nil) .nil)

/-- `lo` covers the integers of `s` below `k` and `hi` those at least `k`. -/
def splitSpan {a b c : Cell} {s t u : Span} {k : Int} (ha : a.span = some s)
    (hb : b.span = some t) (hc : c.span = some u) (small : s.machine)
    (low : t.covers s.lo (k - 1) s.nonzero) (high : u.covers k s.hi s.nonzero) :
    Rule (fun _ => constrainInt k) :=
  forkRule a [[scalar .rc, scalar b], [scalar .rc, scalar c]] _
    (fun p x => (if asInt x < k then 0 else 1, [[p + 1], [x]])) fun p x hx => by
    obtain ⟨z, hz, rfl⟩ := (Cell.span_iff ha x).mp hx
    have read := small.read hz
    have pre : (constrainInt k).pre [[p], [Felt.ofInt z]] :=
      ⟨p, _, rfl, by unfold machineInteger; rw [read]; exact Int.le_trans small.1 hz.1⟩
    by_cases less : z < k
    · refine ⟨0, _, _, by rw [read, ite_eq_left less], rfl, pointerAnd _ ?_, pre,
        constrainInt_det k, p, _, rfl, rfl, .inl ⟨rfl, by rw [read]; exact less⟩⟩
      exact (Cell.span_iff hb _).mpr ⟨z, low.has hz.1 (by omega) hz.nonzero, rfl⟩
    · refine ⟨1, _, _, by rw [read, ite_eq_right less], rfl, pointerAnd _ ?_, pre,
        constrainInt_det k, p, _, rfl, rfl, .inr ⟨rfl, by rw [read]; omega⟩⟩
      exact (Cell.span_iff hc _).mpr ⟨z, high.has (by omega) hz.2.1 hz.nonzero, rfl⟩

private theorem natural_read {s : Span} {z : Int} (h : s.Has z) (lo : 0 ≤ s.lo) (hi : s.hi < PRIME) :
    ((Felt.ofInt z).val : Int) = z := by
  have := h.1; have := h.2.1
  rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
  omega

/-- A one-check cast, with the same value on success and only a pointer on failure. -/
private def castRule (a b : Cell) (dst : Nat) (sem : LibfuncSem)
    (law : ∀ p x : Felt, a.ok x → sem.pre [[p], [x]] ∧ sem.Deterministic ∧
      (x.val < dst → sem.rel 0 [[p], [x]] [[p + 1], [x]] ∧ b.ok x) ∧
      (dst ≤ x.val → sem.rel 1 [[p], [x]] [[p + 1]])) : Rule (fun _ => sem) :=
  forkRule a [[scalar .rc, scalar b], [scalar .rc]] _
    (fun p x => if x.val < dst then (0, [[p + 1], [x]]) else (1, [[p + 1]])) fun p x hx => by
    obtain ⟨pre, det, yes, no⟩ := law p x hx
    by_cases less : x.val < dst
    · exact ⟨0, _, _, ite_eq_left less, rfl, pointerAnd _ (yes less).2, pre, det, (yes less).1⟩
    · exact ⟨1, _, _, ite_eq_right less, rfl, pointerOnly _, pre, det, no (by omega)⟩

/-- Nonnegative source below `src`, tested against the exclusive bound `dst`. -/
def Span.narrows (s t : Span) (src dst : Nat) : Prop :=
  0 ≤ s.lo ∧ s.hi < src ∧ s.hi < PRIME ∧ t.covers s.lo ((dst : Int) - 1) s.nonzero

instance (s t : Span) (src dst : Nat) : Decidable (s.narrows t src dst) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem Span.narrows.keeps {a b : Cell} {s t : Span} {src dst : Nat}
    (ha : a.span = some s) (hb : b.span = some t) (fit : s.narrows t src dst) {x : Felt}
    (hx : a.ok x) : s.lo ≤ x.val ∧ x.val < src ∧ (x.val < dst → b.ok x) := by
  obtain ⟨z, hz, rfl⟩ := (Cell.span_iff ha x).mp hx
  obtain ⟨lo, hi, small, cover⟩ := fit
  have read := natural_read hz lo small
  refine ⟨by have := hz.1; omega, by have := hz.2.1; omega, fun less => ?_⟩
  exact (Cell.span_iff hb _).mpr ⟨z, cover.has hz.1 (by omega) hz.nonzero, rfl⟩

/-- `downcast` between nonnegative ranges. -/
def narrowSpan {a b : Cell} {s t : Span} {src dst : Nat} (ha : a.span = some s)
    (hb : b.span = some t) (fit : s.narrows t src dst) : Rule (fun _ => downcast src dst) :=
  castRule a b dst _ fun p x hx => by
    obtain ⟨_, below, keep⟩ := Span.narrows.keeps ha hb fit hx
    exact ⟨⟨p, x, rfl, below⟩, downcast_det _ _,
      fun h => ⟨⟨p, x, rfl, .inl ⟨rfl, h, rfl⟩⟩, keep h⟩, fun h => ⟨p, x, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩

/-- `downcast` between ranges with a common positive lower bound. -/
def narrowPositive {a b : Cell} {s t : Span} {lower src dst : Nat} (ha : a.span = some s)
    (hb : b.span = some t) (low : (lower : Int) ≤ s.lo) (fit : s.narrows t src dst) :
    Rule (fun _ => positiveCast lower src dst) :=
  castRule a b dst _ fun p x hx => by
    obtain ⟨least, below, keep⟩ := Span.narrows.keeps ha hb fit hx
    have least : lower ≤ x.val := by omega
    exact ⟨⟨p, x, rfl, least, below⟩, positiveCast_det _ _ _,
      fun h => ⟨⟨p, x, rfl, least, .inl ⟨rfl, h, rfl⟩⟩, keep h⟩,
      fun h => ⟨p, x, rfl, least, .inr ⟨rfl, h, rfl⟩⟩⟩

/-- `downcast` from any scalar into a half-open integer interval, decided on residues. -/
def narrowField {b : Cell} {t : Span} (a : Cell) {lo hi : Int} (hb : b.span = some t)
    (size : hi - lo ≤ PRIME) (fit : t.covers lo (hi - 1) false) :
    Rule (fun _ => fieldDowncast lo hi) :=
  forkRule a [[scalar .rc, scalar b], [scalar .rc]] _
    (fun p x => if (x + Felt.ofInt (-lo)).val < (hi - lo).toNat then (0, [[p + Felt.ofNat' 2], [x]])
      else (1, [[p + Felt.ofNat' 3]])) fun p x _ => by
    have same := represents_iff (x := x) size
    by_cases yes : (x + Felt.ofInt (-lo)).val < (hi - lo).toNat
    · have inside := same.mpr yes
      refine ⟨0, _, _, ite_eq_left yes, rfl, pointerAnd _ ?_, ⟨p, x, rfl⟩, fieldDowncast_det _ _,
        p, x, rfl, .inl ⟨rfl, rfl, inside⟩⟩
      obtain ⟨z, l, u, rfl⟩ := inside
      exact (Cell.span_iff hb _).mpr ⟨z, fit.has l (by omega) (by simp), rfl⟩
    · exact ⟨1, _, _, ite_eq_right yes, rfl, pointerOnly _, ⟨p, x, rfl⟩, fieldDowncast_det _ _,
        p, x, rfl, .inr ⟨rfl, rfl, mt same.mp yes⟩⟩

/-! ## Division with remainder -/

/-- Operand limits, a nonzero divisor, and domains for the quotient and remainder.
The quotient lies between `lo / hi'` and `hi / lo'`, the remainder below `hi'`. -/
def Span.divides (s t q r : Span) (N D : Nat) : Prop :=
  0 ≤ s.lo ∧ s.hi < N ∧ s.hi < PRIME ∧ 0 ≤ t.lo ∧ t.hi < D ∧ t.hi < PRIME ∧ t.nonzero = true ∧
  q.covers (s.lo / max t.hi 1) (s.hi / max t.lo 1) false ∧ r.covers 0 (t.hi - 1) false

instance (s t q r : Span) (N D : Nat) : Decidable (s.divides t q r N D) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The quotient is monotone in the dividend and antitone in the positive divisor. -/
private theorem quotient_between {l h l' h' m n : Int} (low : 0 ≤ l) (m0 : l ≤ m) (m1 : m ≤ h)
    (pos : 0 < n) (n0 : l' ≤ n) (n1 : n ≤ h') :
    l / max h' 1 ≤ m / n ∧ m / n ≤ h / max l' 1 := by
  have q0 : 0 ≤ l / max h' 1 := Int.ediv_nonneg low (by omega)
  have q1 : 0 ≤ m / n := Int.ediv_nonneg (by omega) (by omega)
  constructor
  · rw [Int.le_ediv_iff_mul_le pos]
    have a := Int.mul_le_mul_of_nonneg_left (show n ≤ max h' 1 by omega) q0
    have b := Int.ediv_mul_le l (show max h' 1 ≠ 0 by omega)
    omega
  · rw [Int.le_ediv_iff_mul_le (by omega)]
    have a := Int.mul_le_mul_of_nonneg_left (show max l' 1 ≤ n by omega) q1
    have b := Int.ediv_mul_le m (show n ≠ 0 by omega)
    omega

/-- One rule for every divisor shape. The number of range checks is that of the relation. -/
private def divisionRule {a b c d : Cell} {s t q r : Span} {N D : Nat} (cost : Felt)
    (sem : LibfuncSem) (det : sem.Deterministic)
    (law : ∀ p x y m n : Felt, x.val < N → y.val < D → 0 < y.val →
      b.ok y → m.val = x.val / y.val → n.val = x.val % y.val →
      sem.pre [[p], [x], [y]] ∧ sem.rel 0 [[p], [x], [y]] [[p + cost], [m], [n]])
    (ha : a.span = some s) (hb : b.span = some t) (hc : c.span = some q) (hd : d.span = some r)
    (fit : s.divides t q r N D) : Rule (fun _ => sem) :=
  single _ [scalar .rc, scalar a, scalar b] [scalar .rc, scalar c, scalar d]
    (fun vs =>
      let x := (part (vs[1]?.getD []) 0).val
      let y := (part (vs[2]?.getD []) 0).val
      [[part (vs.headD []) 0 + cost], [Felt.ofNat' (x / y)], [Felt.ofNat' (x % y)]]) det
    fun _ h => by
      obtain ⟨p, _, rfl, _, h⟩ := takeCell h
      obtain ⟨x, _, rfl, hx, h⟩ := takeCell h
      obtain ⟨y, _, rfl, hy, he⟩ := takeCell h
      cases he
      have keep := hy
      obtain ⟨m, hm, rfl⟩ := (Cell.span_iff ha x).mp hx
      obtain ⟨n, hn, rfl⟩ := (Cell.span_iff hb y).mp hy
      obtain ⟨la, ua, pa, lb, ub, pb, nz, cq, cr⟩ := fit
      have rm := natural_read hm la pa
      have rn := natural_read hn lb pb
      have ne := hn.nonzero nz
      have ⟨m0, m1, _⟩ := hm
      have ⟨n0, n1, _⟩ := hn
      have pos : 0 < n := by omega
      have divLt : (Felt.ofInt m).val / (Felt.ofInt n).val < PRIME :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Felt.ofInt m).isLt
      have modLt : (Felt.ofInt m).val % (Felt.ofInt n).val < PRIME :=
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Felt.ofInt m).isLt
      have rq : (Felt.ofNat' ((Felt.ofInt m).val / (Felt.ofInt n).val)) = Felt.ofInt (m / n) := by
        rw [← Felt.ofInt_natCast, Int.natCast_ediv, rm, rn]
      have rr : (Felt.ofNat' ((Felt.ofInt m).val % (Felt.ofInt n).val)) = Felt.ofInt (m % n) := by
        rw [← Felt.ofInt_natCast, Int.natCast_emod, rm, rn]
      have quotient : c.ok (Felt.ofInt (m / n)) := by
        have r := quotient_between la m0 m1 pos n0 n1
        exact (Cell.span_iff hc _).mpr ⟨_, cq.has r.1 r.2 (by simp), rfl⟩
      have remainder : d.ok (Felt.ofInt (m % n)) := by
        have h0 := Int.emod_nonneg m (Int.ne_of_gt pos)
        have h1 := Int.emod_lt_of_pos m pos
        exact (Cell.span_iff hd _).mpr ⟨_, cr.has h0 (by omega) (by simp), rfl⟩
      have step := law p (Felt.ofInt m) (Felt.ofInt n) (Felt.ofNat' _) (Felt.ofNat' _)
        (by omega) (by omega) (by omega) keep
        ((Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt divLt))
        ((Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt modLt))
      refine ⟨.cons (.cons trivial .nil) (.cons (.cons ?_ .nil) (.cons (.cons ?_ .nil) .nil)), step⟩
      · exact rq ▸ quotient
      · exact rr ▸ remainder

variable {a b c d : Cell} {s t q r : Span} {N D : Nat}

/-- Three range checks. -/
def divideSpans (ha : a.span = some s) (hb : b.span = some t) (hc : c.span = some q)
    (hd : d.span = some r) (fit : s.divides t q r N D) : Rule (fun _ => rangedDivmod N D) :=
  divisionRule 3 _ (rangedDivmod_det N D) (fun p x y m n hx hy pos _ hm hn =>
    ⟨⟨p, x, y, rfl, hx, hy, pos⟩, rfl, p, x, y, m, n, rfl, rfl, hm, hn⟩) ha hb hc hd fit

/-- Four range checks. -/
def divideWideSpans (ha : a.span = some s) (hb : b.span = some t) (hc : c.span = some q)
    (hd : d.span = some r) (fit : s.divides t q r N D) : Rule (fun _ => fourCheckDivmod N D) :=
  divisionRule (Felt.ofNat' 4) _ (fourCheckDivmod_det N D) (fun p x y m n hx hy pos _ hm hn =>
    ⟨⟨p, x, y, rfl, hx, hy, pos⟩, rfl, p, x, y, m, n, rfl, rfl, hm, hn⟩) ha hb hc hd fit

/-- A singleton divisor. Its domain fixes the value that the relation presumes. -/
def divideConstantSpan {k : Nat} (ha : a.span = some s) (hb : b.span = some t)
    (hc : c.span = some q) (hd : d.span = some r) (only : t.lo = k ∧ t.hi = k)
    (fit : s.divides t q r N (k + 1)) : Rule (fun _ => constantDivmod N k) :=
  divisionRule 3 _ (constantDivmod_det N k) (fun p x y m n hx _ pos keep hm hn => by
    have same : y.val = k := by
      obtain ⟨z, hz, rfl⟩ := (Cell.span_iff hb y).mp keep
      have := natural_read hz fit.2.2.2.1 fit.2.2.2.2.2.1
      have := hz.1; have := hz.2.1; omega
    exact ⟨⟨p, x, y, rfl, hx, same, same ▸ pos⟩, rfl, p, x, y, m, n, rfl, rfl, hm, hn⟩)
    ha hb hc hd fit

end HairyCairoSpec.Refine.TypedFlow
