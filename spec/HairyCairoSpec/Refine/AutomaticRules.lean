import HairyCairoSpec.Refine.Automatic
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoSpec.Sierra.Libfuncs.Enum
import HairyCairoSpec.Sierra.Libfuncs.Boolean

/-! # Executable typing rules for scalar arithmetic and small aggregates -/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra HairyCairoSpec.Math.Unsigned MathUnsigned

private theorem one {t : Ty} {vs : List Value} (h : Typed [t] vs) :
    ∃ v, vs = [v] ∧ Good t.cells v := by
  cases h with
  | cons hv ht => cases ht; exact ⟨_, rfl, hv⟩

private theorem takeCell {c : Cell} {ts : List Ty} {vs : List Value}
    (h : Typed (scalar c :: ts) vs) : ∃ x vs', vs = [x] :: vs' ∧ c.ok x ∧ Typed ts vs' := by
  cases h with
  | cons hv ht =>
    cases hv with
    | cons hx he => cases he; exact ⟨_, _, rfl, hx, ht⟩

private def single (sem : LibfuncSem) (ins outs : List Ty) (f : List Value → List Value)
    (det : sem.Deterministic)
    (valid : ∀ vs, Typed ins vs → Typed outs (f vs) ∧ sem.pre vs ∧ sem.rel 0 vs (f vs)) :
    Rule (fun _ => sem) :=
  ⟨ins, [outs], fun vs => (0, f vs), fun vs hv =>
    let h := valid vs hv
    ⟨outs, rfl, h.1, fun _ => ⟨h.2.1, det, h.2.2⟩⟩⟩

/-- Zero or more cells, unchanged. -/
def forward (t : Ty) : Rule (fun _ => identity) :=
  single identity [t] [t] id identity_det fun _ h => by
    obtain ⟨v, rfl, _⟩ := one h
    exact ⟨h, ⟨v, rfl⟩, rfl, v, rfl, rfl⟩

/-- No argument and no result. -/
def skip : Rule (fun _ => nothing) :=
  single nothing [] [] id nothing_det fun _ h => by
    cases h; exact ⟨.nil, rfl, rfl, rfl, rfl⟩

/-- Duplicate a whole value. -/
def copy (t : Ty) : Rule (fun _ => duplicate) :=
  single duplicate [t] [t, t] (fun vs => vs ++ vs) duplicate_det fun _ h => by
    obtain ⟨v, rfl, hv⟩ := one h
    exact ⟨.cons hv h, ⟨v, rfl⟩, rfl, v, rfl, rfl⟩

/-- Read the counter as a u128. Only the first output is a gas token. -/
def availableGas : Rule (fun _ => duplicate) :=
  single duplicate [scalar .gas] [scalar .gas, scalar (.word 128)]
    (fun vs => vs ++ vs) duplicate_det fun _ h => by
      obtain ⟨g, _, rfl, hg, he⟩ := takeCell h
      cases he
      have bound := Nat.lt_trans (show g.val < 2^64 from hg) (by decide : 2^64 < 2^128)
      exact ⟨.cons (.cons hg .nil) (.cons (.cons bound .nil) .nil),
        ⟨[g], rfl⟩, rfl, [g], rfl, rfl⟩

/-- Bound the refund before seeing the argument. The field addition then
coincides with ordinary addition, with no reduction of either operand. -/
theorem gas_read {g : Felt} {k : Nat} (hg : Cell.gas.ok g) (hk : k + 2^64 ≤ 2^128) :
    (g + Felt.ofNat' k).val = g.val + k ∧ (g + Felt.ofNat' k).val < 2^128 := by
  change g.val < 2^64 at hg
  have space : 2^128 < PRIME := by decide
  have raw : (Felt.ofNat' k).val = k := (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (by omega))
  rw [Felt.val_add_of_lt (by omega), raw]
  omega

/-- This refund limit is exact for the whole 64-bit input domain. -/
theorem gas_limit (k : Nat) : k + 2^64 ≤ 2^128 ↔
    ∀ g : Felt, Cell.gas.ok g → g.val + k < 2^128 := by
  constructor
  · intro hk g hg
    exact (gas_read hg hk).1 ▸ (gas_read hg hk).2
  · intro all
    have high := all (Felt.ofNat' (2^64 - 1)) (by decide)
    rw [show (Felt.ofNat' (2^64 - 1)).val = 2^64 - 1 by decide] at high
    omega

/-- The unspent amount is observed, never credited to the returned gas token. -/
def unspent (k : Nat) (safe : k + 2^64 ≤ 2^128) : Rule (fun _ => unspentGas k) :=
  single (unspentGas k) [scalar .gas] [scalar .gas, scalar (.word 128)]
    (fun vs => vs ++ [[((vs.headD []).headD 0) + Felt.ofNat' k]])
    (unspentGas_det k) fun _ h => by
      obtain ⟨g, _, rfl, hg, he⟩ := takeCell h
      cases he
      exact ⟨.cons (.cons hg .nil) (.cons (.cons (gas_read hg safe).2 .nil) .nil),
        ⟨g, rfl⟩, rfl, g, rfl, rfl⟩

/-- Discard one value. -/
def erase (t : Ty) : Rule (fun _ => dropValue) :=
  single dropValue [t] [] (fun _ => []) dropValue_det fun _ h => by
    obtain ⟨v, rfl, _⟩ := one h
    exact ⟨.nil, ⟨v, rfl⟩, rfl, ⟨v, rfl⟩, rfl⟩

/-- An immediate of one cell after checking its actual representative. -/
def literal (t : Ty) (k : Int) (h : Good t.cells [Felt.ofInt k]) : Rule (fun _ => felt252Const k) :=
  single (felt252Const k) [] [t] (fun _ => [[Felt.ofInt k]]) (felt252Const_det k) fun _ hv => by
    cases hv; exact ⟨.cons h .nil, rfl, rfl, rfl, rfl⟩

/-- An aggregate immediate, checking all cells. -/
def aggregate (t : Ty) (ks : List Int) (h : Good t.cells (ks.map Felt.ofInt)) :
    Rule (fun _ => constCells ks) :=
  single (constCells ks) [] [t] (fun _ => [ks.map Felt.ofInt]) (constCells_det ks) fun _ hv => by
    cases hv; exact ⟨.cons h .nil, rfl, rfl, rfl, rfl⟩

/-- A nominal struct assembled from the indicated members. -/
def pack (n : Nat) (ts : List Ty) : Rule (fun _ => structConstruct) :=
  single structConstruct ts [⟨some n, ts.flatMap Ty.cells⟩] (fun vs => [vs.flatten])
    structConstruct_det fun _ h => ⟨.cons h.flatten .nil, trivial, rfl, rfl⟩

/-- Split at exactly the declared member boundaries. This includes empty members. -/
def unpack (n : Nat) (ts : List Ty) :
    Rule (fun _ => structDeconstruct (ts.map (·.cells.length))) :=
  single _ [⟨some n, ts.flatMap Ty.cells⟩] ts
    (fun vs => splitBy (ts.map (·.cells.length)) (vs.headD [])) (structDeconstruct_det _)
    fun _ h => by
      obtain ⟨v, rfl, hv⟩ := one h
      exact ⟨hv.members, ⟨v, rfl, by simpa using hv.length⟩, rfl, v, rfl, rfl⟩

/-- Discriminant with a zero-sized payload. -/
def inject (n unit : Nat) (k : Int) (hk : Cell.bit.ok (Felt.ofInt k)) :
    Rule (fun _ => enumInit k 0) :=
  single _ [⟨some unit, []⟩] [⟨some n, [.bit]⟩] (fun _ => [[Felt.ofInt k]]) (enumInit_det _ _)
    fun _ h => by
      obtain ⟨_, rfl, hv⟩ := one h
      cases hv
      exact ⟨.cons (.cons hk .nil) .nil, ⟨[], rfl⟩, rfl, [], rfl, rfl⟩

/-- A binary operation on the field, including multiplication. -/
def binary (op : Felt → Felt → Felt) : Rule (fun _ => felt252BinOp op) :=
  single _ [scalar .field, scalar .field] [scalar .field]
    (fun vs => [[op ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0)]])
    (felt252BinOp_det _) fun _ h => by
      obtain ⟨x, _, rfl, _, ht⟩ := takeCell h
      obtain ⟨y, _, rfl, _, he⟩ := takeCell ht
      cases he
      exact ⟨.cons (.cons trivial .nil) .nil, ⟨x, y, rfl⟩, rfl, x, y, rfl, rfl⟩

private theorem division_ok (x y : Felt) (nz : y ≠ 0) :
    (Felt.div? x y).getD 0 * y = x := by
  apply (CairoPrime.div_iff nz).mpr
  obtain ⟨_, h⟩ := CairoPrime.inverse_complete nz
  rw [Felt.div?, h]
  rfl

/-- The nonzero domain guarantees a unique, computable quotient for every input. -/
def fieldDivision : Rule (fun _ => felt252Div) :=
  single _ [scalar .field, scalar .nonzero] [scalar .field]
    (fun vs => [[(Felt.div? ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0)).getD 0]])
    felt252Div_det fun _ h => by
      obtain ⟨x, _, rfl, _, ht⟩ := takeCell h
      obtain ⟨y, _, rfl, nz, he⟩ := takeCell ht
      cases he
      exact ⟨.cons (.cons trivial .nil) .nil, ⟨x, y, rfl, nz⟩,
        rfl, x, y, _, rfl, rfl, division_ok x y nz⟩

private def specialize {sem : LibfuncSem} (r : Rule (fun _ => sem)) (t : Ty) (k : Int)
    (sig : r.inputs = [scalar .field, t]) (val : Good t.cells [Felt.ofInt k]) :
    Rule (fun _ => sem.atConst k) where
  inputs := [scalar .field]
  outputs := r.outputs
  eval vs := r.eval (vs ++ [[Felt.ofInt k]])
  valid := by
    intro vs h
    obtain ⟨v, rfl, hv⟩ := one h
    obtain ⟨ts, hb, hy, hs⟩ := r.valid [v, [Felt.ofInt k]] (by
      rw [sig]
      exact .cons hv (.cons val .nil))
    exact ⟨ts, hb, hy, fun H =>
      ⟨(hs H).1, LibfuncSem.atConst_det (hs H).2.1 k, (hs H).2.2⟩⟩

/-- Fix the second operand only when the specialized rule's domain holds. -/
def fieldImmediate (op : CellOp) (k : Int) (safe : op = .div → Felt.ofInt k ≠ 0) :
    Rule (fun _ => feltOpConst op k) := by
  unfold feltOpConst
  split
  · rename_i h
    exact specialize fieldDivision (scalar .nonzero) k rfl (.cons (safe h) .nil)
  · exact specialize (binary op.fn) (scalar .field) k rfl (.cons trivial .nil)

private def fromAnswer (a : Answer) := (a.branch, a.outputs)

private def asAddress (p x : Felt) : Nat × List Value :=
  let rc := [p + Felt.ofNat' 3]
  match narrow (2^251) x.val with
  | some v => (0, [rc, [Felt.ofNat' v]])
  | none => (1, [rc])

/-- A 251-bit checked cast advances the pointer by three on both branches. -/
def checkedAddress (kind : AddressKind) : Rule (fun _ => intoInterval 0 (2^251) 3 3) where
  inputs := [scalar .rc, scalar .field]
  outputs := [[scalar .rc, scalar (.address kind)], [scalar .rc]]
  eval vs := asAddress ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0)
  valid := by
    intro _ h
    obtain ⟨p, _, rfl, _, ht⟩ := takeCell h
    obtain ⟨x, _, rfl, _, he⟩ := takeCell ht
    cases he
    have e : Felt.ofNat' x.val = x := Fin.ext (read_nat x.isLt (Nat.le_refl _))
    have z : x + Felt.ofInt (0 : Nat) = x := by change x + 0 = x; simp
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.headD_cons]
    by_cases hx : x.val < 2^251
    · simp only [asAddress, narrow, hx, ite_true, e]
      exact ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons hx .nil) .nil), fun _ =>
        ⟨⟨p, x, rfl⟩, intoInterval_det 0 _ 3 3, p, x, rfl, .inl ⟨rfl, rfl, by rw [z]; exact hx⟩⟩⟩
    · simp only [asAddress, narrow, hx, ite_false]
      exact ⟨_, rfl, .cons (.cons trivial .nil) .nil, fun _ =>
        ⟨⟨p, x, rfl⟩, intoInterval_det 0 _ 3 3, p, x, rfl, .inr ⟨rfl, rfl, by rw [z]; omega⟩⟩⟩

/-- Zero test with the nonzero refinement preserved on the second arm. -/
def zero (a nz : Cell) (valid : ∀ x, a.ok x → x.val ≠ 0 → nz.ok x) :
    Rule (fun _ => felt252IsZero) where
  inputs := [scalar a]
  outputs := [[], [scalar nz]]
  eval vs := fromAnswer (isZero ((vs.headD []).headD 0))
  valid := by
    intro vs h
    obtain ⟨x, _, rfl, ha, he⟩ := takeCell h
    cases he
    have r := zero_exact (x := x)
    refine ⟨if x.val = 0 then [] else [scalar nz], ?_, ?_,
      fun _ => ⟨r.typed, r.det, r.valid⟩⟩
    · simp [fromAnswer, isZero, equalNat_iff]; split <;> simp_all
    · by_cases hx : x.val = 0
      · simp [fromAnswer, isZero, equalNat_iff, hx]; exact .nil
      · simp [fromAnswer, isZero, equalNat_iff, hx]
        exact .cons (.cons (valid x ha hx) .nil) .nil

/-- Equality of two values of the same unsigned width. -/
def same (bits : Nat) : Rule (fun _ => uintEq) where
  inputs := [scalar (.word bits), scalar (.word bits)]
  outputs := [[], []]
  eval vs := fromAnswer (equal ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0))
  valid := by
    intro vs h
    obtain ⟨x, _, rfl, _, ht⟩ := takeCell h
    obtain ⟨y, _, rfl, _, he⟩ := takeCell ht
    cases he
    have r := eq_exact (x := x) (y := y)
    refine ⟨[], ?_, .nil, fun _ => ⟨r.typed, r.det, r.valid⟩⟩
    simp [fromAnswer, equal]; split <;> rfl

/-- Eliminate a two-unit enum, producing the empty value on either branch. -/
def choose (n unit : Nat) : Rule (fun _ => enumMatch2 0 0 0) where
  inputs := [⟨some n, [.bit]⟩]
  outputs := [[⟨some unit, []⟩], [⟨some unit, []⟩]]
  eval vs := (if (vs.headD []).headD 0 = 0 then 0 else 1, [[]])
  valid := by
    intro vs h
    obtain ⟨_, rfl, hv⟩ := one h
    cases hv with
    | @cons _ _ x _ hx ht =>
      cases ht
      refine ⟨[⟨some unit, []⟩], ?_, .cons .nil .nil, fun _ =>
        ⟨⟨x, [], rfl, rfl, hx⟩, enumMatch2_det 0 0 0, x, [], rfl, ?_⟩⟩
      · split <;> rfl
      · by_cases he : x = 0
        · exact .inl ⟨ite_eq_left he, he, rfl⟩
        · exact .inr ⟨ite_eq_right he, Or.resolve_left hx he, rfl⟩

private def wraps (bits : Nat) (sem : LibfuncSem) (f : Nat → Nat → Result)
    (fits : 2 ^ bits ≤ PRIME)
    (exactResult : ∀ p x y : Felt, x.val < 2 ^ bits → y.val < 2 ^ bits →
      Exact sem [[p], [x], [y]] (wrap p (f x.val y.val)))
    (bounded : ∀ x y, x < 2 ^ bits → y < 2 ^ bits → (f x y).value < 2 ^ bits) :
    Rule (fun _ => sem) where
  inputs := [scalar .rc, scalar (.word bits), scalar (.word bits)]
  outputs := List.replicate 2 [scalar .rc, scalar (.word bits)]
  eval vs := fromAnswer (wrap ((vs[0]?.getD []).headD 0)
    (f ((vs[1]?.getD []).headD 0).val ((vs[2]?.getD []).headD 0).val))
  valid := by
    intro vs h
    obtain ⟨p, _, rfl, _, ht⟩ := takeCell h
    obtain ⟨x, _, rfl, hx, ht⟩ := takeCell ht
    obtain ⟨y, _, rfl, hy, he⟩ := takeCell ht
    cases he
    have r := exactResult p x y hx hy
    have bound := bounded x.val y.val hx hy
    refine ⟨[scalar .rc, scalar (.word bits)], ?_,
      .cons (.cons trivial .nil) (.cons (.cons ?_ .nil) .nil), fun _ => ⟨r.typed, r.det, r.valid⟩⟩
    · change (List.replicate 2 _)[(f x.val y.val).overflow.toNat]? = _
      cases (f x.val y.val).overflow <;> rfl
    · change (Felt.ofNat' (f x.val y.val).value).val < 2 ^ bits
      rw [read_nat bound fits]
      exact bound

/-- Addition with an explicit overflow branch, interpreted in the naturals. -/
def add (bits : Nat) (fits : 2 ^ bits ≤ PRIME) :
    Rule (fun _ => uintOverflowingAdd (2 ^ bits)) :=
  wraps bits _ (addMod (2 ^ bits)) fits (fun _ _ _ => add_exact fits)
    fun _ _ hx hy => (add_spec hx hy).1

/-- Subtraction with an explicit underflow branch, interpreted in the naturals. -/
def sub (bits : Nat) (fits : 2 ^ bits ≤ PRIME) :
    Rule (fun _ => uintOverflowingSub (2 ^ bits)) :=
  wraps bits _ (subMod (2 ^ bits)) fits (fun _ _ _ => sub_exact fits)
    fun _ _ hx hy => (sub_spec hx hy).1

/-- Widen to twice the source width, checking that no modular reduction occurs. -/
def wide (bits : Nat) (fits : 2 ^ bits * 2 ^ bits ≤ PRIME) :
    Rule (fun _ => uintWideMul (2 ^ bits)) :=
  single _ [scalar (.word bits), scalar (.word bits)] [scalar (.word (bits + bits))]
    (fun vs => (product ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0)).outputs)
    (uintWideMul_det _) fun _ h => by
      obtain ⟨x, _, rfl, hx, ht⟩ := takeCell h
      obtain ⟨y, _, rfl, hy, he⟩ := takeCell ht
      cases he
      have r := mul_exact (x := x) (y := y) fits hx hy
      have bound := Nat.mul_lt_mul_of_lt_of_lt (show x.val < 2 ^ bits from hx)
        (show y.val < 2 ^ bits from hy)
      refine ⟨.cons (.cons ?_ .nil) .nil, r.typed, r.valid⟩
      change (Felt.ofNat' (x.val * y.val)).val < 2 ^ (bits + bits)
      rw [read_nat bound fits, Nat.pow_add]
      exact bound

/-- A representation-preserving coercion with a semantic inclusion proof. -/
def coerce (a b : Cell) (incl : ∀ x, a.ok x → b.ok x) : Rule (fun _ => passthrough) :=
  single _ [scalar a] [scalar b] id passthrough_det fun _ h => by
    obtain ⟨x, _, rfl, hx, ht⟩ := takeCell h
    cases ht
    exact ⟨.cons (.cons (incl x hx) .nil) .nil, trivial, rfl, rfl⟩

private theorem wordOfNat {bits v : Nat} (h : v < 2 ^ bits) :
    Cell.ok (.word bits) (Felt.ofNat' v) :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

private def quotient (bits : Nat) (pos : 0 < bits) (cost : Nat) (sem : LibfuncSem)
    (correct : ∀ p x y : Felt, ∀ q r, x.val < 2 ^ bits → y.val < 2 ^ bits →
      x.val = q * y.val + r ∧ r < y.val →
      Exact sem [[p], [x], [y]] (division cost p q r)) : Rule (fun _ => sem) where
  inputs := [scalar .rc, scalar (.word bits), scalar (.divisor bits pos)]
  outputs := [[scalar .rc, scalar (.word bits), scalar (.word bits)]]
  eval vs :=
    let x := ((vs[1]?.getD []).headD 0).val
    let y := ((vs[2]?.getD []).headD 0).val
    fromAnswer (division cost ((vs[0]?.getD []).headD 0) (x / y) (x % y))
  valid := by
    intro _ h
    obtain ⟨p, _, rfl, _, ht⟩ := takeCell h
    obtain ⟨x, _, rfl, hx, ht⟩ := takeCell ht
    obtain ⟨y, _, rfl, hy, he⟩ := takeCell ht
    cases he
    change 0 < y.val ∧ y.val < 2 ^ bits at hy
    have hq := Nat.div_le_self x.val y.val
    have hr := Nat.mod_lt x.val hy.1
    have law := correct p x y (x.val / y.val) (x.val % y.val) hx hy.2
      ⟨by rw [Nat.mul_comm, Nat.div_add_mod], hr⟩
    have hbq := wordOfNat (bits := bits) (Nat.lt_of_le_of_lt hq hx)
    have hbr := wordOfNat (bits := bits) (Nat.lt_trans hr hy.2)
    exact ⟨_, rfl, .cons (.cons trivial .nil)
      (.cons (.cons hbq .nil) (.cons (.cons hbr .nil) .nil)),
      fun _ => ⟨law.typed, law.det, law.valid⟩⟩

/-- Division with a checked nonzero divisor and three range checks. -/
def divide (bits : Nat) (pos : 0 < bits) : Rule (fun _ => uintSafeDivmod (2 ^ bits)) :=
  quotient bits pos 3 _ fun _ _ _ _ _ => div_exact

/-- The 128-bit variant consumes one additional range check. -/
def divide128 : Rule (fun _ => uint128Divmod) :=
  quotient 128 (by decide) 4 _ fun _ _ _ _ _ => div128_exact

private def checkedUnary (a : Cell) (outs : List (List Ty)) (sem : LibfuncSem)
    (f : Felt → Felt → Answer)
    (law : ∀ p x : Felt, a.ok x → Exact sem [[p], [x]] (f p x))
    (pres : ∀ p x : Felt, a.ok x →
      ∃ ts, outs[(f p x).branch]? = some ts ∧ Typed ts (f p x).outputs) :
    Rule (fun _ => sem) where
  inputs := [scalar .rc, scalar a]
  outputs := outs
  eval vs := fromAnswer (f ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0))
  valid := by
    intro _ h
    obtain ⟨p, _, rfl, _, ht⟩ := takeCell h
    obtain ⟨x, _, rfl, hx, he⟩ := takeCell ht
    cases he
    obtain ⟨ts, hb, hy⟩ := pres p x hx
    have r := law p x hx
    exact ⟨ts, hb, hy, fun _ => ⟨r.typed, r.det, r.valid⟩⟩

/-- Unsigned square roots use half the operand width, with a minimum of eight bits. -/
def rootBits (bits : Nat) := max 8 (bits / 2)

/-- The floor root is bounded by the smaller result domain. -/
def squareRoot (bits : Nat) (fit : 2 ^ bits ≤ 2 ^ 128 ∧
    2 ^ bits ≤ 2 ^ rootBits bits * 2 ^ rootBits bits) : Rule (fun _ => uintSqrt) :=
  checkedUnary (.word bits) [[scalar .rc, scalar (.word (rootBits bits))]] _ root
    (fun _ _ hx => sqrt_exact (Nat.lt_of_lt_of_le hx fit.1)) fun _ x hx => by
      refine ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons (wordOfNat ?_) .nil) .nil)⟩
      exact Nat.lt_of_not_ge fun h => Nat.not_le_of_gt (show x.val < 2 ^ bits from hx)
        (Nat.le_trans fit.2 (Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le x.val)))

/-- On failure, the small conversion returns only the advanced range-check pointer. -/
def checkedWord (bits : Nat) : Rule (fun _ => intoInterval 0 (2 ^ bits) 2 3) :=
  checkedUnary .field [[scalar .rc, scalar (.word bits)], [scalar .rc]] _ (fromField (2 ^ bits))
    (fun _ _ _ => fromField_exact) fun _ x _ => by
      by_cases h : x.val < 2 ^ bits
      · simp only [fromField, narrow, h, ite_true]
        exact ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons (wordOfNat h) .nil) .nil)⟩
      · simp only [fromField, narrow, h, ite_false]
        exact ⟨_, rfl, .cons (.cons trivial .nil) .nil⟩

/-- On the two-limb arm, both quotient and remainder are unsigned 128-bit values. -/
def splitWords : Rule (fun _ => uint128sFromFelt) :=
  checkedUnary .field [[scalar .rc, scalar (.word 128)],
    [scalar .rc, scalar (.word 128), scalar (.word 128)]] _ limbs
    (fun _ _ _ => limbs_exact) fun _ x _ => by
      by_cases h : x.val < 2^128
      · simp only [limbs, h, ite_true]
        exact ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons h .nil) .nil)⟩
      · simp only [limbs, h, ite_false]
        have hi := Nat.lt_of_lt_of_le x.isLt (by decide : PRIME ≤ 2^128 * 2^128)
        obtain ⟨_, hq, hr, _⟩ := split_spec (by decide : 0 < 2^128) (Nat.le_of_not_lt h) hi
        exact ⟨_, rfl, .cons (.cons trivial .nil)
          (.cons (.cons (wordOfNat hq) .nil) (.cons (.cons (wordOfNat hr) .nil) .nil))⟩

private def boolean (n : Nat) : Ty := ⟨some n, [.bit]⟩
private def readBool (v : Value) : Bool := v.headD 0 == 1

private theorem readBit (b : Bool) : readBool [bit b] = b := by cases b <;> decide

private theorem goodBit (b : Bool) : Good [.bit] [bit b] := by
  apply Good.cons _ .nil
  cases b <;> decide

private theorem bitInj {a b : Bool} : bit a = bit b → a = b := by
  cases a <;> cases b <;> decide

private theorem takeBool {n : Nat} {ts : List Ty} {vs : List Value}
    (h : Typed (boolean n :: ts) vs) : ∃ b vs', vs = [bit b] :: vs' ∧ Typed ts vs' := by
  cases h with
  | cons hv ht =>
    cases hv with
    | cons hx he =>
      cases he
      rcases hx with rfl | rfl
      · exact ⟨false, _, rfl, ht⟩
      · exact ⟨true, _, rfl, ht⟩

private theorem negationDet : boolNot.Deterministic := by
  rintro _ _ _ _ _ _ ⟨rfl, x, rfl, rfl⟩ ⟨rfl, y, h, rfl⟩
  simp only [List.cons.injEq, and_true] at h
  cases bitInj h
  exact ⟨rfl, rfl⟩

/-- Negating a checked Boolean tag returns exactly the opposite tag. -/
def negate (n : Nat) : Rule (fun _ => boolNot) :=
  single _ [boolean n] [boolean n] (fun vs => [[bit (!readBool (vs.headD []))]]) negationDet
    fun _ h => by
      obtain ⟨x, _, rfl, he⟩ := takeBool h
      cases he
      simp only [List.headD_cons, readBit]
      exact ⟨.cons (goodBit _) .nil, ⟨x, rfl⟩, rfl, x, rfl, rfl⟩

/-- Boolean conversion returns the same checked tag as a field element. -/
def bitToField (n : Nat) : Rule (fun _ => passthrough) :=
  single _ [boolean n] [scalar .field] id passthrough_det fun _ h => by
    obtain ⟨_, _, rfl, he⟩ := takeBool h
    cases he
    exact ⟨.cons (.cons trivial .nil) .nil, trivial, rfl, rfl⟩

private theorem binaryDet (op : BoolOp) : (boolBinary op).Deterministic := by
  rintro _ _ _ _ _ _ ⟨rfl, x, y, rfl, rfl⟩ ⟨rfl, a, b, h, rfl⟩
  simp only [List.cons.injEq, and_true] at h
  cases bitInj h.1
  cases bitInj h.2
  exact ⟨rfl, rfl⟩

/-- Both operands and the output of AND, OR and XOR have the same Boolean type. -/
def combine (n : Nat) (op : BoolOp) : Rule (fun _ => boolBinary op) :=
  single _ [boolean n, boolean n] [boolean n]
    (fun vs => [[bit (op.fn (readBool (vs.headD [])) (readBool (vs.tail.headD [])))]])
    (binaryDet op) fun _ h => by
      obtain ⟨x, _, rfl, ht⟩ := takeBool h
      obtain ⟨y, _, rfl, he⟩ := takeBool ht
      cases he
      simp only [List.headD_cons, List.tail_cons, readBit]
      exact ⟨.cons (goodBit _) .nil, ⟨x, y, rfl⟩, rfl, x, y, rfl, rfl⟩

end HairyCairoSpec.Refine.TypedFlow
