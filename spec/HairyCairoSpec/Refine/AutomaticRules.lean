import HairyCairoSpec.Sierra.Libfuncs.Words
import HairyCairoSpec.Refine.Automatic
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.MathField
import HairyCairoSpec.Sierra.Libfuncs.Enum
import HairyCairoSpec.Sierra.Libfuncs.Boolean
import HairyCairoSpec.Opt.Embed

/-! # Executable typing rules for scalar arithmetic and small aggregates

One `Rule` for each operation: it computes the results from the inputs, and proves that the types are kept and that no other
result is possible. The checks behind the claims `typed` and `typed-family` look the rules up in
`SierraCasm/AutomaticRegistry.lean` of the checker. -/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra HairyCairoSpec.Math.Unsigned MathUnsigned

/-- Recover the unique input and its cell evidence. -/
theorem oneValid {t : Ty} {vs : List Value} (h : Typed [t] vs) :
    ∃ v, vs = [v] ∧ t.Valid v := by
  cases h with
  | cons hv ht => cases ht; exact ⟨_, rfl, hv⟩

/-- Per-cell evidence, retaining the original public projection. -/
theorem one {t : Ty} {vs : List Value} (h : Typed [t] vs) :
    ∃ v, vs = [v] ∧ Good t.cells v := by
  obtain ⟨v, rfl, hv⟩ := oneValid h
  exact ⟨v, rfl, hv.good⟩

/-- Consume a scalar input, preserving the evidence for the tail. -/
theorem takeCell {c : Cell} {ts : List Ty} {vs : List Value}
    (h : Typed (scalar c :: ts) vs) : ∃ x vs', vs = [x] :: vs' ∧ c.ok x ∧ Typed ts vs' := by
  cases h with
  | cons hv ht =>
    cases hv with
    | cons hx he => cases he; exact ⟨_, _, rfl, hx, ht⟩

/-- Exactly one scalar input. -/
theorem oneCell {c : Cell} {vs : List Value} (h : Typed [scalar c] vs) : ∃ x, vs = [[x]] ∧ c.ok x := by
  obtain ⟨x, _, rfl, hx, ⟨⟩⟩ := takeCell h
  exact ⟨x, rfl, hx⟩

/-- Exactly two scalar inputs. -/
theorem twoCells {c d : Cell} {vs : List Value} (h : Typed [scalar c, scalar d] vs) :
    ∃ x y, vs = [[x], [y]] ∧ c.ok x ∧ d.ok y := by
  obtain ⟨x, _, rfl, hx, h⟩ := takeCell h
  obtain ⟨y, rfl, hy⟩ := oneCell h
  exact ⟨x, y, rfl, hx, hy⟩

/-- Exactly three scalar inputs. -/
theorem threeCells {c d e : Cell} {vs : List Value} (h : Typed [scalar c, scalar d, scalar e] vs) :
    ∃ x y z, vs = [[x], [y], [z]] ∧ c.ok x ∧ d.ok y ∧ e.ok z := by
  obtain ⟨x, _, rfl, hx, h⟩ := takeCell h
  obtain ⟨y, z, rfl, hy, hz⟩ := twoCells h
  exact ⟨x, y, z, rfl, hx, hy, hz⟩

/-- The two cells of one value. -/
theorem Good.two {c d : Cell} {v : Value} (h : Good [c, d] v) : ∃ x y, v = [x, y] ∧ c.ok x ∧ d.ok y := by
  cases h with | @cons _ _ x _ hx h =>
  cases h with | @cons _ _ y _ hy h =>
  cases h
  exact ⟨x, y, rfl, hx, hy⟩

/-- A single-branch rule proved on the entire input domain. -/
def single (sem : LibfuncSem) (ins outs : List Ty) (f : List Value → List Value)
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
    obtain ⟨v, rfl, hv⟩ := oneValid h
    exact ⟨.cons hv h, ⟨v, rfl⟩, rfl, v, rfl, rfl⟩

/-- Read the counter as a u128. Only the first output is a gas token. -/
def availableGas : Rule (fun _ => duplicate) :=
  single duplicate [scalar .gas] [scalar .gas, scalar (.word 128)]
    (fun vs => vs ++ vs) duplicate_det fun _ h => by
      obtain ⟨g, rfl, hg⟩ := oneCell h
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
      obtain ⟨g, rfl, hg⟩ := oneCell h
      exact ⟨.cons (.cons hg .nil) (.cons (.cons (gas_read hg safe).2 .nil) .nil),
        ⟨g, rfl⟩, rfl, g, rfl, rfl⟩

/-- Discard one value. -/
def erase (t : Ty) : Rule (fun _ => dropValue) :=
  single dropValue [t] [] (fun _ => []) dropValue_det fun _ h => by
    obtain ⟨v, rfl, _⟩ := one h
    exact ⟨.nil, ⟨v, rfl⟩, rfl, ⟨v, rfl⟩, rfl⟩

/-- An immediate of one cell after checking its actual representative. -/
def literal (t : Ty) (k : Int) (h : t.Valid [Felt.ofInt k]) : Rule (fun _ => felt252Const k) :=
  single (felt252Const k) [] [t] (fun _ => [[Felt.ofInt k]]) (felt252Const_det k) fun _ hv => by
    cases hv; exact ⟨.cons h .nil, rfl, rfl, rfl, rfl⟩

/-- An aggregate immediate, checking all cells. -/
def aggregate (t : Ty) (ks : List Int) (h : t.Valid (ks.map Felt.ofInt)) :
    Rule (fun _ => constCells ks) :=
  single (constCells ks) [] [t] (fun _ => [ks.map Felt.ofInt]) (constCells_det ks) fun _ hv => by
    cases hv; exact ⟨.cons h .nil, rfl, rfl, rfl, rfl⟩

/-- A nominal struct assembled from the indicated members. -/
def pack (n : Nat) (ts : List Ty) : Rule (fun _ => structConstruct) :=
  single structConstruct ts [.mk (some n) (ts.flatMap Ty.cells)] (fun vs => [vs.flatten])
    structConstruct_det fun _ h => ⟨.cons h.flatten .nil, trivial, rfl, rfl⟩

/-- Split at exactly the declared member boundaries. This includes empty members. -/
def unpack (n : Nat) (ts : List Ty) (flat : ts.all Ty.flat) :
    Rule (fun _ => structDeconstruct (ts.map (·.cells.length))) :=
  single _ [.mk (some n) (ts.flatMap Ty.cells)] ts
    (fun vs => splitBy (ts.map (·.cells.length)) (vs.headD [])) (structDeconstruct_det _)
    fun _ h => by
      obtain ⟨v, rfl, hv⟩ := one h
      exact ⟨hv.members flat, ⟨v, rfl, by simpa [Ty.cells] using hv.length⟩, rfl, v, rfl, rfl⟩

/-- Project the mathematical result to an executable Sierra step. -/
def fromAnswer (a : Answer) := (a.branch, a.outputs)

/-- Two scalar operands. The exact relation determines the branch, whose
output types must be justified even when they differ between branches. -/
def binaryRule (a b : Cell) (outs : List (List Ty)) (sem : LibfuncSem)
    (f : Felt → Felt → Answer)
    (law : ∀ x y, a.ok x → b.ok y → Exact sem [[x], [y]] (f x y) ∧
      ∃ ts, outs[(f x y).branch]? = some ts ∧ Typed ts (f x y).outputs) :
    Rule (fun _ => sem) where
  inputs := [scalar a, scalar b]
  outputs := outs
  eval vs := fromAnswer (f ((vs[0]?.getD []).headD 0) ((vs[1]?.getD []).headD 0))
  valid := by
    intro _ h
    obtain ⟨x, y, rfl, hx, hy⟩ := twoCells h
    obtain ⟨r, ts, hb, hy⟩ := law x y hx hy
    exact ⟨ts, hb, hy, fun _ => ⟨r.typed, r.det, r.valid⟩⟩

/-- Two operands preceded by a range-check pointer. All branches use the
same result types, but the pointer advance can still depend on the branch. -/
def checkedPair (a b : Cell) (outs : List Ty) (sem : LibfuncSem)
    (f : Felt → Felt → Felt → Answer)
    (law : ∀ p x y, a.ok x → b.ok y → Exact sem [[p], [x], [y]] (f p x y) ∧
      Typed outs (f p x y).outputs) : Rule (fun _ => sem) where
  inputs := [scalar .rc, scalar a, scalar b]
  outputs := List.replicate sem.branches outs
  eval vs := fromAnswer (f ((vs[0]?.getD []).headD 0)
    ((vs[1]?.getD []).headD 0) ((vs[2]?.getD []).headD 0))
  valid := by
    intro _ h
    obtain ⟨p, x, y, rfl, _, hx, hy⟩ := threeCells h
    obtain ⟨r, ht⟩ := law p x y hx hy
    refine ⟨outs, ?_, ht, fun _ => ⟨r.typed, r.det, r.valid⟩⟩
    change (List.replicate sem.branches _)[(f p x y).branch]? = _
    rw [List.getElem?_replicate, ite_eq_left r.declared]

/-- Compute a canonical residue from the mathematical rule and prove it
implements the actual field relation at every pair of operands. -/
def binary (op : Math.Field.Op) : Rule (fun _ => felt252BinOp (MathField.cell op).fn) :=
  binaryRule .field .field [[scalar .field]] _ (MathField.answer op) fun x y _ _ =>
    ⟨MathField.binary_exact op x y, _, rfl, .cons (.cons trivial .nil) .nil⟩

/-- The nonzero domain guarantees a unique, computable quotient for every input. -/
def fieldDivision : Rule (fun _ => felt252Div) :=
  binaryRule .field .nonzero [[scalar .field]] _
    (fun x y => ⟨0, [[MathField.quotient x y]]⟩) fun x y _ nz =>
      ⟨MathField.division_exact x y nz, _, rfl, .cons (.cons trivial .nil) .nil⟩

private def specialize {sem : LibfuncSem} (r : Rule (fun _ => sem)) (t : Ty) (k : Int)
    (sig : r.inputs = [scalar .field, t]) (val : t.Valid [Felt.ofInt k]) :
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
  cases op with
  | div => exact specialize fieldDivision (scalar .nonzero) k rfl (.cons (safe rfl) .nil)
  | add => exact specialize (binary .add) (scalar .field) k rfl (.cons trivial .nil)
  | sub => exact specialize (binary .sub) (scalar .field) k rfl (.cons trivial .nil)
  | mul => exact specialize (binary .mul) (scalar .field) k rfl (.cons trivial .nil)

/-- Zero test with the nonzero refinement preserved on the second arm. -/
def zero (a nz : Cell) (valid : ∀ x, a.ok x → x.val ≠ 0 → nz.ok x) :
    Rule (fun _ => felt252IsZero) where
  inputs := [scalar a]
  outputs := [[], [scalar nz]]
  eval vs := fromAnswer (isZero ((vs.headD []).headD 0))
  valid := by
    intro vs h
    obtain ⟨x, rfl, ha⟩ := oneCell h
    have r := zero_exact (x := x)
    refine ⟨if x.val = 0 then [] else [scalar nz], ?_, ?_,
      fun _ => ⟨r.typed, r.det, r.valid⟩⟩
    · simp [fromAnswer, isZero, equalNat_iff]; split <;> simp_all
    · by_cases hx : x.val = 0
      · simp [fromAnswer, isZero, equalNat_iff, hx]; exact .nil
      · simp [fromAnswer, isZero, equalNat_iff, hx]
        exact .cons (.cons (valid x ha hx) .nil) .nil

/-- Equality of two values in the same domain by injectivity of their encoding. -/
def same (a : Cell) : Rule (fun _ => uintEq) :=
  binaryRule a a [[], []] _ equal fun x y _ _ => by
    refine ⟨eq_exact, [], ?_, .nil⟩
    simp [equal]; split <;> rfl

private def wraps (bits : Nat) (sem : LibfuncSem) (f : Nat → Nat → Math.Unsigned.Result)
    (fits : 2 ^ bits ≤ PRIME)
    (exactResult : ∀ p x y : Felt, x.val < 2 ^ bits → y.val < 2 ^ bits →
      Exact sem [[p], [x], [y]] (wrap p (f x.val y.val)))
    (bounded : ∀ x y, x < 2 ^ bits → y < 2 ^ bits → (f x y).value < 2 ^ bits) :
    Rule (fun _ => sem) :=
  checkedPair (.word bits) (.word bits) [scalar .rc, scalar (.word bits)] _
    (fun p x y => wrap p (f x.val y.val)) fun p x y hx hy => by
      have bound := bounded x.val y.val hx hy
      refine ⟨exactResult p x y hx hy, .cons (.cons trivial .nil) (.cons (.cons ?_ .nil) .nil)⟩
      change (Felt.ofNat' (f x.val y.val).value).val < 2 ^ bits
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
  binaryRule (.word bits) (.word bits) [[scalar (.word (bits + bits))]] _ product
    fun x y hx hy => by
      have bound := Nat.mul_lt_mul_of_lt_of_lt (show x.val < 2 ^ bits from hx)
        (show y.val < 2 ^ bits from hy)
      refine ⟨mul_exact fits hx hy, _, rfl, .cons (.cons ?_ .nil) .nil⟩
      change (Felt.ofNat' (x.val * y.val)).val < 2 ^ (bits + bits)
      rw [read_nat bound fits, Nat.pow_add]
      exact bound

/-- A representation-preserving coercion with a semantic inclusion proof. -/
def coerce (a b : Cell) (incl : ∀ x, a.ok x → b.ok x) : Rule (fun _ => passthrough) :=
  single _ [scalar a] [scalar b] id passthrough_det fun _ h => by
    obtain ⟨x, rfl, hx⟩ := oneCell h
    exact ⟨.cons (.cons (incl x hx) .nil) .nil, trivial, rfl, rfl⟩

private theorem wordOfNat {bits v : Nat} (h : v < 2 ^ bits) :
    Cell.ok (.word bits) (Felt.ofNat' v) :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

private def quotient (bits : Nat) (pos : 0 < bits) (cost : Nat) (sem : LibfuncSem)
    (correct : ∀ p x y : Felt, ∀ q r, x.val < 2 ^ bits → y.val < 2 ^ bits →
      x.val = q * y.val + r ∧ r < y.val →
      Exact sem [[p], [x], [y]] (division cost p q r)) : Rule (fun _ => sem) :=
  checkedPair (.word bits) (.divisor bits pos)
    [scalar .rc, scalar (.word bits), scalar (.word bits)] _
    (fun p x y => division cost p (x.val / y.val) (x.val % y.val)) fun p x y hx hy => by
    change 0 < y.val ∧ y.val < 2 ^ bits at hy
    have hq := Nat.div_le_self x.val y.val
    have hr := Nat.mod_lt x.val hy.1
    have law := correct p x y (x.val / y.val) (x.val % y.val) hx hy.2
      ⟨by rw [Nat.mul_comm, Nat.div_add_mod], hr⟩
    have hbq := wordOfNat (bits := bits) (Nat.lt_of_le_of_lt hq hx)
    have hbr := wordOfNat (bits := bits) (Nat.lt_trans hr hy.2)
    exact ⟨law, .cons (.cons trivial .nil)
      (.cons (.cons hbq .nil) (.cons (.cons hbr .nil) .nil))⟩

/-- Division with a checked nonzero divisor and three range checks. -/
def divide (bits : Nat) (pos : 0 < bits) : Rule (fun _ => uintSafeDivmod (2 ^ bits)) :=
  quotient bits pos 3 _ fun _ _ _ _ _ => div_exact

/-- The 128-bit variant consumes one additional range check. -/
def divide128 : Rule (fun _ => uint128Divmod) :=
  quotient 128 (by decide) 4 _ fun _ _ _ _ _ => div128_exact

/-- A unary operation with a range-check pointer and a mathematical specification. -/
def checkedUnary (a : Cell) (outs : List (List Ty)) (sem : LibfuncSem)
    (f : Felt → Felt → Answer)
    (law : ∀ p x : Felt, a.ok x → Exact sem [[p], [x]] (f p x))
    (pres : ∀ p x : Felt, a.ok x →
      ∃ ts, outs[(f p x).branch]? = some ts ∧ Typed ts (f p x).outputs) :
    Rule (fun _ => sem) :=
  binaryRule .rc a outs sem f fun p x _ hx => ⟨law p x hx, pres p x hx⟩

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

/-- A checked narrowing returns the same integer on success, only a pointer on failure.
The Sierra proof determines both pointer increments. -/
def checkedNarrow (src dst : Cell) (bound success failure : Nat) (sem : LibfuncSem)
    (law : ∀ p x, src.ok x → Exact sem [[p], [x]] (fromField bound p x success failure))
    (fits : ∀ x : Felt, x.val < bound → dst.ok x) : Rule (fun _ => sem) :=
  checkedUnary src [[scalar .rc, scalar dst], [scalar .rc]] _
    (fun p x => fromField bound p x success failure) law fun _ x _ => by
      by_cases h : x.val < bound
      · have e : Felt.ofNat' x.val = x := Felt.ofNat'_val x
        simp only [fromField, narrow, h, ite_true, e]
        exact ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons (fits x h) .nil) .nil)⟩
      · simp only [fromField, narrow, h, ite_false]
        exact ⟨_, rfl, .cons (.cons trivial .nil) .nil⟩

/-- Unsigned word or byte-string conversion at the actual range-check cost. -/
def checkedWord (bits : Nat) (uses : Nat := 2) : Rule (fun _ => intoInterval 0 (2 ^ bits) uses 3) :=
  checkedNarrow .field (.word bits) (2 ^ bits) uses 3 _ (fun _ _ _ => fromField_exact) fun _ h => h

/-- Address domains retain their distinct nominal identities. -/
def checkedAddress (kind : AddressKind) : Rule (fun _ => intoInterval 0 (2^251) 3 3) :=
  checkedNarrow .field (.address kind) (2^251) 3 3 _ (fun _ _ _ => fromField_exact) fun _ h => h

/-- Unsigned narrowing consumes a single range check on either branch. -/
def downcastWord (a b : Nat) : Rule (fun _ => downcast (2^a) (2^b)) :=
  checkedNarrow (.word a) (.word b) (2^b) 1 1 _ (fun _ _ h => downcast_exact h) fun _ h => h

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

-- A guarantee has its own nominal tag. It never enters the ordinary type
-- decoder, so it cannot be copied, dropped or supplied by an external input.
private def token32 (id : Nat) : Ty := .mk (some id) [.word 32]

private def limb (x : Nat) : Felt := ⟨x % 2^32, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

/-- The strong four-limb relation, available only for a paired producer. -/
def produceWords (id : Nat) : Rule (fun _ => guaranteedWords) :=
  single _ [scalar (.word 128)] (List.replicate 4 (token32 id))
    (fun vs =>
      let x := ((vs.headD []).headD 0).val
      [[limb x], [limb (x / 2^32)], [limb (x / 2^64)], [limb (x / 2^96)]])
    guaranteedWords_det fun _ h => by
      obtain ⟨x, rfl, hx⟩ := oneCell h
      have good (v : Nat) : Good (token32 id).cells [limb v] :=
        .cons (Nat.mod_lt _ (by decide : 0 < 2^32)) .nil
      refine ⟨.cons (good _) (.cons (good _) (.cons (good _) (.cons (good _) .nil))),
        ⟨x, rfl, hx⟩, rfl, x, _, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        change x.val < 2^128 at hx
        simp only [limb, List.headD_cons]
        omega

/-- A verifier consumes one token and advances the range-check pointer by two. -/
def consumeWord (id : Nat) : Rule (fun _ => verifyU32) :=
  have det : verifyU32.Deterministic := by
    rintro _ _ _ _ _ _ ⟨rfl, a, x, rfl, rfl, _⟩ ⟨rfl, b, y, e, rfl, _⟩
    cases e; exact ⟨rfl, rfl⟩
  single _ [scalar .rc, token32 id] [scalar .rc]
    (fun vs => [[(vs.headD []).headD 0 + Felt.ofNat' 2]]) det fun _ h => by
      obtain ⟨p, _, rfl, _, ht⟩ := takeCell h
      obtain ⟨_, rfl, hv⟩ := one ht
      cases hv with
      | cons hx he =>
        cases he
        exact ⟨.cons (.cons trivial .nil) .nil, ⟨_, _, rfl⟩, rfl, p, _, rfl, rfl, hx⟩

private def boolean (n : Nat) : Ty := .mk (some n) [.bit]
private def readBool (v : Value) : Bool := v.headD 0 == 1

private theorem readBit (b : Bool) : readBool [bit b] = b := by cases b <;> decide

private theorem goodBit (b : Bool) : Good [.bit] [bit b] := by
  apply Aligned.cons _ .nil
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
