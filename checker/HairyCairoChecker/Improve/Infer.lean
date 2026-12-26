import HairyCairoSpec.Improve.Types
import HairyCairoSpec.Refine.Curve
import HairyCairoChecker.Gas.Pointers
import HairyCairoChecker.Improve.JoinCases

/-! # The types of the results of an operation

`infer` gives the types of the results of a raw operation from the types of its operands, and
`infer_sound` says that every step that raw Sierra allows has such results. `ready` says when the types
of the operands imply the precondition of the operation, and `ready_sound` proves it. Both speak of what
pointers lead to (`Ty.Good`), so an array still leads to values of its type after an append.

An operation without a rule has no answer. Then its results, or its precondition, stay a premise of the
claim that uses this file.
-/

namespace HairyCairoChecker.Improve

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (Heap RunContext ExecSem LibfuncSem SystemCall asInt)
open HairyCairoSpec.Trust (AirFns)

local notation "Value" => HairyCairoSpec.Sierra.Value

namespace Infer

/-! ## Types that occur in results -/

/-- One cell. -/
abbrev cell : Ty := .any 1

/-- A number below `n`. -/
abbrev below (n : Nat) : Ty := .int 0 (n - 1)

/-- A number of 128 bits. -/
abbrev limb : Ty := below (2 ^ 128)

/-- A truth value. -/
abbrev truth : Ty := .enum [.struct [], .struct []]

/-- Two factors and two limbs. -/
abbrev product : Ty := .struct [limb, limb, cell, cell]

/-- The numbers of a type of one number. -/
def range : Ty → Option (Int × Int)
  | .int lo hi => some (lo, hi)
  | .nonzero t => range t
  | _ => none

/-- The value is one number below `n`. -/
def under (t : Ty) (n : Nat) : Bool := match range t with
  | some (lo, hi) => 0 ≤ lo && hi < n && n ≤ PRIME
  | none => false

/-- The numbers are integers for which `asInt` is right. -/
def signed (t : Ty) : Option (Int × Int) := do
  let (lo, hi) ← range t
  if -(2 ^ 128) ≤ lo ∧ hi < 2 ^ 128 then some (lo, hi) else none

/-- The products of numbers in two ranges. -/
def times (a b : Int × Int) : Int × Int :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)),
    max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))

/-- An operation of the field, on numbers in known ranges. -/
def arith (op : Refine.CellOp) (a b : Ty) : Ty := match range a, range b with
  | some x, some y => match op with
    | .add => .int (x.1 + y.1) (x.2 + y.2)
    | .sub => .int (x.1 - y.2) (x.2 - y.1)
    | .mul => .int (times x y).1 (times x y).2
    | .div => cell
  | _, _ => cell

/-- Quotient and remainder. -/
def quotient (a b : Ty) (N D : Nat) : List Ty := match range a, range b with
  | some x, some y =>
    if 0 ≤ x.1 ∧ x.2 < PRIME ∧ 0 ≤ y.1 ∧ y.2 < PRIME then
      [.int (x.1 / max y.2 1) (x.2 / max y.1 1), .int 0 (y.2 - 1)]
    else [below N, below D]
  | _, _ => [below N, below D]

/-- The numbers without one of the ends. -/
def without (t : Ty) (c : Int) : Ty := match range t with
  | some (lo, hi) => .int (if lo = c then lo + 1 else lo) (if hi = c then hi - 1 else hi)
  | none => t

/-- The square root of a number with this bound has at most half of the bits. -/
def root (t : Ty) : Ty :=
  below (2 ^ (([4, 8, 16, 32].find? fun m => under t (2 ^ (2 * m))).getD 64))

/-- The bits that both numbers have at most. -/
def bits (a b : Ty) : Option Nat := [8, 16, 32, 64, 128].find? fun n => under a (2 ^ n) && under b (2 ^ n)

/-- The variants can be told apart. -/
def apart (n : Nat) : Bool := (List.range n).all fun k => Shape.chosen n (Shape.selector n k) == k

/-- The types of the variants, if these are their sizes. -/
def variants (t : Ty) (sizes : List Nat) : Option (List (List Ty)) := match t with
  | .enum ts => if ts.map Ty.size = sizes ∧ apart ts.length then some (ts.map ([·])) else none
  | _ => none

/-- A point of the curve, which is never the pair of zeros. -/
abbrev finite : Ty := .nonzero .point

/-- What a test says about a value that stays the same. It is still not zero if it was not. -/
def kept : Ty → Ty → Ty
  | .nonzero _, t => .nonzero t
  | _, t => t

/-- Each type fits the elements of an array of the first one. -/
def uniform (t : Ty) (ts : List Ty) : Bool := ts.all fun s => s.size == t.size && s.le t

/-- The rules of `infer` for operations that few programs use. They are apart to keep each case split small. -/
def inferRare : Impl → List Ty → Option (List (List Ty))
  | .feltDiv, [_, _] | .u96Verify, [_, _] | .u96All _, [_, _] | .u96Single, [_] => some [[cell]]
  | .u96Peel n, [_] => some [[.any (2 * (n - 1))], [cell]]
  | .byteReverse, [_, _] => some [[cell, limb]]
  | .tupleFromSpan n, [.array t] =>
    if n = n / t.size * t.size ∧ n < 2 ^ 64 then some [[.box (.struct (.replicate (n / t.size) t))], []] else none
  | .circuitModulus, [a] => some [[a], []]
  | .circuitInit _, [_] => some [[cell, .any 2]]
  | .circuitInput, [_, _] => some [[cell], [.any 2]]
  | .circuitDesc _ _, [] => some [[.any 4]]
  | _, _ => none

/-- **The types of the results on each branch**, from the types of the operands. `stored` says that the
element of an append is in memory (`V1.recordedStrict`). -/
def infer (stored : Bool) : Impl → List Ty → Option (List (List Ty))
  | .rename, [a] | .storeTemp, [a] | .storeLocal, [_, a] => some [[a]]
  | .drop, [_] => some [[]]
  | .dup, [a] => some [[a, a]]
  | .jump, [] | .branchAlign _, [] | .finalizeLocals _, [] => some [[]]
  | .passthrough, ss | .revokeAp, ss => some [ss]
  | .structConstruct, ss => some [[.struct ss]]
  | .structDeconstruct sizes, [s] => some [match s with
    | .struct ts => if ts.map Ty.size = sizes then ts else sizes.map .any
    | _ => sizes.map .any]
  | .enumInit c n, [a] => some [[.variant (Felt.ofInt c) n a]]
  | .const c, [] => some [[.exact [Felt.ofInt c]]]
  | .constCells cs, [] => some [[.exact (cs.map Felt.ofInt)]]
  | .allocLocal _ n, [] => some [[.any n]]
  | .redepositGas _, [_] | .pricedRefund false _ _ _, [_] => some [[cell]]
  | .pricedRefund true _ _ _, [a] => some [[a, cell]]
  | .withdrawGas _, [_, _] | .pricedWithdrawal _ _ _, [_, _] | .withdrawGasAll _ _, [_, _, _] =>
    some [[cell, limb], [cell, limb]]
  | .getBuiltinCosts _, [] => some [[.prices]]
  | .arrayNew, [] => some [[.empty]]
  | .arrayAppend, [.array t, s] => if stored ∧ s.size = t.size ∧ s.le t then some [[.array t]] else none
  | .arrayPopFront n consume, [.array t] =>
    if t.size = n then some [[.array t, .box t], if consume then [] else [.array t]] else none
  | .arrayPopBack n, [.array t] => if t.size = n then some [[.array t, .box t], [.array t]] else none
  | .arrayGet n, [_, .array t, _] => if t.size = n ∧ n < 2 ^ 64 then some [[cell, .box t], [cell]] else none
  | .arraySlice n, [_, .array t, _, _] =>
    if t.size = n ∧ n < 2 ^ 64 ∧ 0 < n then some [[cell, .array t], [cell]] else none
  | .arrayLen _, [_] => some [[cell]]
  | .unbox n, [.box t] => if t.size = n then some [[t]] else none
  | .intoBox n, [a] | .localBox _ n, [a] => if a.size = n then some [[.box a]] else none
  | .staticBox _ _ cs, [] => some [[.box (.exact (cs.map Felt.ofInt))]]
  | .feltIsZero, [a] | .doubleIsZero, [a] | .ecIsZero, [a] => some [[], [.nonzero a]]
  | .eq, [_, _] => some [[], []]
  | .feltBinOp op, [a, b] => some [[arith op a b]]
  | .feltOpConst op k, [a] => some [[arith op a (.int k k)]]
  | .trim c, [a] => some [[], [without a c]]
  | .u128Add, [_, _, _] => some [[cell, limb], [cell, limb]]
  | .smallAdd n, [_, _, _] | .sub n, [_, _, _] => some [[cell, below n], [cell, below n]]
  | .wideMul n, [_, _] => some [[.int 0 ((n - 1) * (n - 1))]]
  | .boundedDiv N D, [_, a, b] | .wideDiv N D _ _, [_, a, b] => some [cell :: quotient a b N D]
  | .constantDiv N d, [_, a, b] => some [cell :: quotient a b N (d + 1)]
  | .divmod n, [_, a, b] => some [cell :: quotient a b n n]
  | .uint128Divmod, [_, a, b] => some [cell :: quotient a b (2 ^ 128) (2 ^ 128)]
  | .uintSqrt, [_, a] => some [[cell, root a]]
  | .doubleRoot, [_, _] => some [[cell, limb]]
  | .uint128sFromFelt, [_, _] => some [[cell, limb], [cell, limb, limb]]
  | .wideInterval n, [_, _] => some [[cell, below n], [cell]]
  | .narrowInterval shift n, [_, _] => some [[cell, .int (-shift) (n - shift - 1)], [cell]]
  | .fieldDowncast lo hi, [_, _] | .downcastBoth lo hi, [_, _] => some [[cell, .int lo (hi - 1)], [cell]]
  | .downcast _ n, [_, _] => some [[cell, below n], [cell]]
  | .positiveCast lo _ n, [_, _] => some [[cell, .int lo (n - 1)], [cell]]
  | .downcastNonnegative n, [_, _] => some [[cell, .int 0 (n - 1)], [cell]]
  | .constrainInt c, [_, a] => (signed a).map fun (lo, hi) =>
    [[cell, kept a (.int lo (min hi (c - 1)))], [cell, kept a (.int (max lo c) hi)]]
  | .signedOverflow _ h _, [_, _, _] =>
    some [[cell, .int (-h) (h - 1)], [cell, .int (-h) (h - 1)], [cell, .int (-h) (h - 1)]]
  | .intDiff n, [_, _, _] => some [[cell, below n], [cell, below n]]
  | .intWideMul, [a, b] => do
    let x ← signed a
    let y ← signed b
    some [[.int (times x y).1 (times x y).2]]
  | .storageBase, [_, _] => some [[cell, cell]]
  | .verifyMul, [_, _] | .compactMul, [_, _] | .verifyU32, [_, _] => some [[cell]]
  | .mulWitness, [_, _] => some [[limb, limb, product]]
  | .doubleDiv, [_, _, _] => some [[cell, .struct [limb, limb], .struct [limb, limb], product]]
  | .quadDiv, [_, _, _] => some [[cell, .struct [limb, limb, limb, limb], .struct [limb, limb],
      product, product, product, product, product]]
  | .ecFromX, [_, _] => some [[cell, finite], [cell]]
  | .ecFinalize, [_] => some [[finite], []]
  | .ecTryNew, [_, _] => some [[finite], []]
  | .ecNeg, [.nonzero .point] => some [[finite]]
  | .ecNeg, [.point] => some [[.point]]
  | .ecInit, [] => some [[.curve]]
  | .ecAdd, [.curve, _] => some [[.curve]]
  | .ecAddMul, [_, .curve, _, .nonzero .point] => some [[cell, .curve]]
  | .intRangeTryNew, [_, a, b] => do
    let x ← signed a
    let y ← signed b
    some [[cell, .span x.1 y.2], [cell, .span y.1 y.2]]
  | .intRangePop, [.span lo hi] => some [[], [.span lo hi, .int lo hi]]
  | .spanFromTuple n, [.box (.struct (t :: ts))] =>
    if n = (ts.length + 1) * t.size ∧ uniform t (t :: ts) = true then some [[.array t]] else none
  | .boolNot, [_] | .boolBinary _, [_, _] => some [[truth]]
  | .indexEnum n, [_] => some [[.enum (.replicate n (.struct []))]]
  | .enumV2 false sizes _, [a] => variants a sizes
  | .enumMatchN _ sizes _, [a] => if 2 < sizes.length then variants a sizes else none
  | .enumMatch _ m n, [a] => variants a [m, n]
  | .enumMatchOne n, [a] => variants a [n]
  | .enumMatchZero, [_] => some []
  | .builtin .bitwise, [_, a, b] => some [cell :: match bits a b with
    | some n => [below (2 ^ n), below (2 ^ n), below (2 ^ n)]
    | none => [cell, cell, cell]]
  | .builtin .pedersen, [_, _, _] => some [[cell, cell]]
  | .builtin .poseidon, [_, _, _, _] => some [[cell, cell, cell, cell]]
  | .syscallFrame op, _ => some [cell :: cell :: op.outputs.map .any, [cell, cell, .any 2]]
  | i, ss => inferRare i ss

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

theorem good_cell (x : Felt) : cell.Good R [x] := rfl

theorem good_nat {x : Felt} {n : Nat} (h : x.val < n) : (below n).Good R [x] :=
  ⟨x.val, by omega, by omega, by rw [Felt.ofInt_natCast, ofNat'_val]⟩
where ofNat'_val : Felt.ofNat' x.val = x := Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt x.isLt])

theorem good_between {x : Felt} {lo hi : Int} (a : lo ≤ x.val) (b : x.val ≤ hi) : (Ty.int lo hi).Good R [x] :=
  ⟨x.val, a, b, by rw [Felt.ofInt_natCast, good_nat.ofNat'_val]⟩

theorem range_sound : ∀ {t : Ty} {x : Int × Int} {v : Value}, range t = some x → t.Good R v →
    ∃ z : Int, x.1 ≤ z ∧ z ≤ x.2 ∧ v = [Felt.ofInt z]
  | .int _ _, _, _, h, good => by cases h; exact good
  | .nonzero t, _, _, h, good => range_sound (t := t) h good.1

theorem under_sound {t : Ty} {n : Nat} {x : Felt} (h : under t n = true) (good : t.Good R [x]) : x.val < n := by
  unfold under at h
  split at h
  · rename_i lo hi eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨z, a, b, e⟩ := range_sound eq good
    cases e
    dsimp only at a b
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
    omega
  · cases h

theorem signed_sound {t : Ty} {b : Int × Int} {x : Felt} (h : signed t = some b) (good : t.Good R [x]) :
    b.1 ≤ asInt x ∧ asInt x ≤ b.2 := by
  simp only [signed, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨lo, hi⟩, eq, h⟩ := h
  dsimp only at h
  split at h
  · rename_i lim
    cases h
    obtain ⟨z, a, b, e⟩ := range_sound eq good
    cases e
    dsimp only at a b ⊢
    rw [Sierra.asInt_ofInt (by omega) (by omega)]
    exact ⟨a, b⟩
  · cases h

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

theorem ofNat'_add (m n : Nat) : Felt.ofNat' (m + n) = Felt.ofNat' m + Felt.ofNat' n := by
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofNat', ← Nat.add_mod]

theorem add_sub_same (x y : Felt) : x + y - y = x := by
  apply Fin.ext
  have := x.isLt; have := y.isLt
  simp only [Felt.val_add, Felt.val_sub, PRIME_eq] at *
  omega

private theorem add_sub_left (x y : Felt) : x + y - x = y := by
  apply Fin.ext
  have := x.isLt; have := y.isLt
  simp only [Felt.val_add, Felt.val_sub, PRIME_eq] at *
  omega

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
  | 0 => exact (ne (by rw [Nat.zero_mul, shift_zero])).elim
  | k + 1 =>
    refine ⟨⟨_, k, by rw [shift, Nat.succ_mul, Nat.add_comm], fun j lt => ?_⟩, ?_⟩
    · obtain ⟨w, cells, good⟩ := items (j + 1) (by omega)
      exact ⟨w, by rw [shift]; rw [Nat.succ_mul, Nat.add_comm] at cells; exact cells, good⟩
    · obtain ⟨w, cells, good⟩ := items 0 (by omega)
      rw [Nat.zero_mul, shift_zero] at cells
      exact ⟨a, w, rfl, cells, good⟩

/-- An array without its last element, and the box of that element. -/
theorem back_sound {t : Ty} {a b : Felt} (good : (Ty.array t).Good R [a, b]) (ne : a ≠ b) :
    (Ty.array t).Good R [a, b - Felt.ofNat' t.size] ∧ (Ty.box t).Good R [b - Felt.ofNat' t.size] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  match k with
  | 0 => exact (ne (by rw [Nat.zero_mul, shift_zero])).elim
  | k + 1 =>
    have same : a + Felt.ofNat' ((k + 1) * t.size) - Felt.ofNat' t.size = a + Felt.ofNat' (k * t.size) := by
      rw [Nat.succ_mul, ← shift, add_sub_same]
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
  refine ⟨a, k + 1, by rw [shift, item.length, size, Nat.succ_mul], fun j lt => ?_⟩
  by_cases old : j < k
  · exact items j old
  · cases (show j = k by omega)
    exact ⟨v, At.of_stored whole.field stored, Ty.le_sound whole.total le item⟩

/-- An index that passes the check of `array_get` is smaller than the number of elements. -/
private theorem index_lt {k i n : Nat} {a : Felt} (small : i * n < 2 ^ 127)
    (h : (a + Felt.ofNat' (k * n) - a - (Felt.ofNat' (i * n) + 1)).val < 2 ^ 128) : i < k := by
  refine Nat.lt_of_not_le fun le => ?_
  have := Nat.mul_le_mul_right n le
  rw [add_sub_left] at h
  have one : (1 : Felt).val = 1 := by decide
  simp only [Felt.val_sub, Felt.val_add, Felt.val_ofNat', one, PRIME_eq] at h
  omega

private theorem stop_le {k i n : Nat} {a : Felt} (small : i * n < 2 ^ 127)
    (h : (a + Felt.ofNat' (k * n) - a - Felt.ofNat' (i * n)).val < 2 ^ 128) : i * n ≤ k * n := by
  refine Nat.le_of_not_lt fun lt => ?_
  rw [add_sub_left] at h
  simp only [Felt.val_sub, Felt.val_ofNat', PRIME_eq] at h
  omega

private theorem mul_ofNat' (i : Felt) (n : Nat) : i * Felt.ofNat' n = Felt.ofNat' (i.val * n) := by
  apply Fin.ext
  simp only [Felt.val_mul, Felt.val_ofNat', Nat.mul_mod_mod]

private theorem narrow {i n : Nat} (li : i < 2 ^ 33) (ln : n < 2 ^ 64) : i * n < 2 ^ 127 := by
  have := Nat.mul_le_mul (Nat.le_of_lt li) (Nat.le_of_lt ln)
  omega

theorem get_sound {t : Ty} {a b i : Felt} (good : (Ty.array t).Good R [a, b]) (li : i.val < 2 ^ 32)
    (ln : t.size < 2 ^ 64) (h : (b - a - (i * Felt.ofNat' t.size + 1)).val < 2 ^ 128) :
    (Ty.box t).Good R [a + i * Felt.ofNat' t.size] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  rw [mul_ofNat'] at h ⊢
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
  rw [mul_ofNat', sum] at h
  rw [mul_ofNat', mul_ofNat', sum]
  have le := Nat.le_of_mul_le_mul_right (stop_le (narrow (by omega) ln) h) pos
  refine ⟨_, l.val, by rw [shift, Nat.add_mul], fun j lt => ?_⟩
  obtain ⟨w, cells, good⟩ := items (i.val + j) (by omega)
  exact ⟨w, by rw [shift, ← Nat.add_mul]; exact cells, good⟩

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

theorem finite_sound {x y : Felt} (on : Sierra.Curve.On x y) : finite.Good R [x, y] := by
  refine ⟨.inr ⟨x, y, rfl, on⟩, ?_⟩
  by_cases zero : x = 0
  · refine ⟨y, by simp, fun h => ?_⟩
    subst zero h
    exact absurd on (by unfold Sierra.Curve.On Sierra.Curve.rhs; decide)
  · exact ⟨x, by simp, zero⟩

theorem point_on {v : Value} (good : finite.Good R v) : ∃ x y, v = [x, y] ∧ Sierra.Curve.On x y := by
  obtain ⟨rfl | on, c, mem, ne⟩ := good
  · simp at mem; exact absurd mem ne
  · exact on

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
    | 0 => exact ⟨v, by rw [Nat.zero_mul, shift_zero]; exact here, Ty.le_sound total all.1.2 g⟩
    | j + 1 =>
      obtain ⟨u, c, good⟩ := members_sound total all.2 rest gs j (Nat.lt_of_succ_lt_succ lt)
      exact ⟨u, by rw [Nat.succ_mul, Nat.add_comm, ← shift]; exact c, good⟩

/-- The first elements of an array are a tuple in memory. -/
theorem elements_sound {t : Ty} : ∀ (m : Nat) {a : Felt},
    (∀ j < m, ∃ w, At R.heap (a + Felt.ofNat' (j * t.size)) w ∧ t.Good R w) →
    ∃ w, At R.heap a w ∧ Ty.GoodAll R (.replicate m t) w
  | 0, _, _ => ⟨[], trivial, rfl⟩
  | m + 1, a, items => by
    obtain ⟨v, here, g⟩ := items 0 (by omega)
    rw [Nat.zero_mul, shift_zero] at here
    obtain ⟨w, rest, gs⟩ := elements_sound m (a := a + Felt.ofNat' t.size) fun j lt => by
      obtain ⟨u, cells, good⟩ := items (j + 1) (by omega)
      exact ⟨u, by rw [shift]; rw [Nat.succ_mul, Nat.add_comm] at cells; exact cells, good⟩
    exact ⟨v ++ w, At.append.mpr ⟨here, by rw [g.length]; exact rest⟩, v, w, rfl, g, gs⟩

/-- An array with the length of the tuple has all members of the tuple. A longer array has them too. -/
theorem tuple_sound {t : Ty} {a b : Felt} {n : Nat} (good : (Ty.array t).Good R [a, b]) (whole : n = n / t.size * t.size)
    (small : n < 2 ^ 64) (len : b - a = Felt.ofNat' n) :
    (Ty.box (.struct (.replicate (n / t.size) t))).Good R [a] := by
  obtain ⟨_, k, e, items⟩ := good
  cases e
  rw [add_sub_left] at len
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

private theorem first_good {a : Ty} {as : List Ty} {v : Value} {vs : List Value} (h : Ty.Goods R (a :: as) (v :: vs)) :
    a.Good R v ∧ Ty.Goods R as vs := h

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
  · cases h; obtain ⟨rfl, -, rfl⟩ := rel; exact at_zero trivial
  · cases h; obtain ⟨rfl, -, rfl⟩ := rel; exact at_zero trivial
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
  · cases h
    obtain ⟨_, _, _, e, la, lb⟩ := pre
    obtain ⟨_, _, _, r, rfl, rfl, ⟨rfl, lt, eq⟩ | ⟨rfl, le, eq⟩⟩ := rel <;> cases e
    · exact at_zero ⟨rfl, good_nat (by omega), trivial⟩
    · exact at_one ⟨rfl, good_nat (by omega), trivial⟩
  · cases h
    obtain ⟨_, _, _, e, la, lb⟩ := pre
    obtain ⟨_, _, _, r, rfl, rfl, ⟨rfl, lt, eq⟩ | ⟨rfl, le, eq⟩⟩ := rel <;> cases e
    · exact at_zero ⟨rfl, good_nat (by omega), trivial⟩
    · exact at_one ⟨rfl, good_nat (by omega), trivial⟩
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
  · cases h
    obtain ⟨_, _, _, e, la, lb, pos⟩ := pre
    obtain ⟨rfl, _, _, _, q, r, rfl, rfl, hq, hr⟩ := rel
    cases e
    exact divided good la lb pos hq hr _
  · cases h
    obtain ⟨_, _, _, e, la, lb, pos⟩ := pre
    obtain ⟨rfl, _, _, _, q, r, rfl, rfl, hq, hr⟩ := rel
    cases e
    exact divided good la lb pos hq hr _
  · cases h
    obtain ⟨_, _, _, e, la, lb, pos⟩ := pre
    obtain ⟨rfl, _, _, _, q, r, rfl, rfl, hq, hr⟩ := rel
    cases e
    exact divided good la (by omega) (by omega) hq hr _
  · cases h
    obtain ⟨_, _, _, e, la, lb, pos⟩ := pre
    obtain ⟨rfl, _, _, _, q, r, rfl, rfl, hq, hr⟩ := rel
    cases e
    exact divided good la lb pos hq hr _
  · cases h
    obtain ⟨_, _, _, e, la, lb, pos⟩ := pre
    obtain ⟨rfl, _, _, _, q, r, rfl, rfl, hq, hr⟩ := rel
    cases e
    exact divided good la lb pos hq hr _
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
      rwa [show Felt.ofInt ((0 : Nat) : Int) = Felt.ofNat' 0 from Felt.ofInt_natCast 0, shift_zero] at small
    · exact at_one ⟨rfl, trivial⟩
  · rename_i s n _ _
    cases h
    obtain ⟨_, x, rfl, ⟨rfl, rfl, small⟩ | ⟨rfl, rfl, -⟩⟩ := rel
    · have same : Felt.ofInt ((x + Felt.ofInt s).val - s) = x := by
        rw [TypedFlow.ofInt_sub, Felt.ofInt_natCast, good_nat.ofNat'_val, add_sub_same]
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
      · rw [Felt.ofInt_natCast, good_nat.ofNat'_val]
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

/-! ## Preconditions -/

/-- The value is one number that is not zero. -/
def positive : Ty → Bool
  | .int lo hi => 0 < lo && hi < PRIME
  | .nonzero t => t.size == 1
  | _ => false

/-- The amount of a gas operation stays below `2^128` with every table of prices that the runner may give. -/
def modest (k : Nat) (counts : List Nat) : Bool :=
  counts.length ≤ Sierra.Price.slots.length && k + counts.sum * Sierra.Price.cap < 2 ^ 128

/-- The numbers lie between these two. -/
def inside (t : Ty) (lo hi : Int) : Bool := (signed t).any fun x => lo ≤ x.1 && x.2 ≤ hi

/-- The members are two numbers of 128 bits. -/
def limbs : Ty → Bool
  | .struct ts => ts.length == 2 && ts.all (under · (2 ^ 128))
  | _ => false

/-- The members are four numbers of 128 bits. -/
def quads : Ty → Bool
  | .struct ts => ts.length == 4 && ts.all (under · (2 ^ 128))
  | _ => false

/-- The rules of `ready` for the operations of `inferRare`. -/
def readyRare : Impl → List Ty → Bool
  | .u96Verify, [a, b] => a.size == 1 && b.size == 1
  | .u96Single, [a] | .tupleFromSpan _, [a] => a.size == 2
  | .circuitInit _, [a] => a.size == 1
  | .circuitDesc _ _, [] => true
  | .feltDiv, [a, .nonzero b] => a.size == 1 && b.size == 1
  | .u96Peel n, [a] => a.size == 2 * n
  | .u96All n, [p, a] => p.size == 1 && a.size == 2 * n
  | .byteReverse, [p, a] => p.size == 1 && under a (2 ^ 128)
  | .circuitModulus, [a] => a.size == 4
  | .circuitInput, [a, b] => a.size == 2 && b.size == 4
  | _, _ => false

/-- **The types of the operands imply the precondition of raw Sierra.** -/
def ready : Impl → List Ty → Bool
  | .rename, [_] | .storeTemp, [_] | .dup, [_] | .drop, [_] | .enumInit _ _, [_] | .redepositGas _, [_]
  | .pricedRefund _ _ _ _, [_] => true
  | .passthrough, _ | .revokeAp, _ | .structConstruct, _ => true
  | .jump, [] | .branchAlign _, [] | .finalizeLocals _, [] | .const _, [] | .constCells _, []
  | .allocLocal _ _, [] | .getBuiltinCosts _, [] | .arrayNew, [] | .staticBox _ _ _, [] => true
  | .structDeconstruct sizes, [a] => a.size == sizes.sum
  | .storeLocal, [a, b] => a.size == b.size
  | .withdrawGas _, [p, g] => p.size == 1 && under g (2 ^ 128)
  | .pricedWithdrawal _ k counts, [p, g] => p.size == 1 && under g (2 ^ 128) && modest k counts
  | .withdrawGasAll k counts, [p, g, .prices] => p.size == 1 && under g (2 ^ 128) && modest k counts
  | .arrayAppend, [a, _] => a.size == 2
  | .arrayPopFront _ _, [a] | .arrayPopBack _, [a] | .arrayLen _, [a] | .doubleIsZero, [a] => a.size == 2
  | .arrayGet _, [p, a, i] => p.size == 1 && a.size == 2 && under i (2 ^ 32)
  | .arraySlice _, [p, a, i, l] => p.size == 1 && a.size == 2 && under i (2 ^ 32) && under l (2 ^ 32)
  | .unbox _, [a] | .feltIsZero, [a] | .trim _, [a] => a.size == 1
  | .intoBox n, [a] | .localBox _ n, [a] => a.size == n
  | .feltBinOp _, [a, b] | .eq, [a, b] | .uint128sFromFelt, [a, b] | .wideInterval _, [a, b]
  | .narrowInterval _ _, [a, b] | .fieldDowncast _ _, [a, b] | .storageBase, [a, b] | .intWideMul, [a, b] =>
    a.size == 1 && b.size == 1
  | .u128Add, [p, a, b] => p.size == 1 && under a (2 ^ 128) && under b (2 ^ 128)
  | .smallAdd n, [p, a, b] | .sub n, [p, a, b] => p.size == 1 && under a n && under b n
  | .wideMul n, [a, b] => under a n && under b n
  | .mulWitness, [a, b] => under a (2 ^ 128) && under b (2 ^ 128)
  | .boundedDiv N D, [p, a, b] | .wideDiv N D _ _, [p, a, b] =>
    p.size == 1 && under a N && under b D && positive b
  | .divmod n, [p, a, b] => p.size == 1 && under a n && under b n && positive b
  | .uint128Divmod, [p, a, b] => p.size == 1 && under a (2 ^ 128) && under b (2 ^ 128) && positive b
  | .uintSqrt, [p, a] => p.size == 1 && under a (2 ^ 128)
  | .verifyU32, [_, a] => a.size == 1
  | .doubleRoot, [p, a] => p.size == 1 && limbs a
  | .doubleDiv, [p, a, .nonzero b] => p.size == 1 && limbs a && limbs b
  | .downcast n _, [p, a] => p.size == 1 && under a n
  | .positiveCast lo n _, [p, a] => p.size == 1 && under a n && (range a).any fun x => (lo : Int) ≤ x.1
  | .downcastBoth _ _, [p, a] | .constrainInt _, [p, a] => p.size == 1 && (signed a).isSome
  | .downcastNonnegative n, [p, a] => p.size == 1 && inside a (-(2 ^ 128)) (n - 1)
  | .signedOverflow _ h _, [p, a, b] => p.size == 1 && inside a (-h) (h - 1) && inside b (-h) (h - 1)
  | .intDiff n, [p, a, b] => p.size == 1 && match signed a, signed b with
    | some x, some y => x.2 - y.1 < n && y.2 - x.1 < n
    | _, _ => false
  | .verifyMul, [_, .struct [a, b, c, d]] | .compactMul, [_, .struct [a, b, c, d]] =>
    under a (2 ^ 128) && under b (2 ^ 128) && c.size == 1 && d.size == 1
  | .boolNot, [.enum [.struct [], .struct []]] => true
  | .boolBinary _, [.enum [.struct [], .struct []], .enum [.struct [], .struct []]] => true
  | .indexEnum n, [a] => under a n
  | .enumV2 false sizes _, [.enum ts] => ts.map Ty.size == sizes
  | .enumMatchN n sizes _, [.enum ts] => ts.map Ty.size == sizes && n == Ty.widest ts && 2 < ts.length
  | .enumMatch n _ _, [.enum ts] => ts.length == 2 && n == Ty.widest ts
  | .enumMatchOne n, [.enum ts] => ts.length == 1 && n == Ty.widest ts
  | .enumMatchZero, [.enum []] => true
  | .quadDiv, [p, a, .nonzero b] => p.size == 1 && quads a && limbs b
  | .ecFromX, [a, b] | .ecTryNew, [a, b] => a.size == 1 && b.size == 1
  | .ecNeg, [a] | .intRangePop, [a] => a.size == 2
  | .ecInit, [] => true
  | .ecIsZero, [.point] | .ecFinalize, [.curve] | .ecAdd, [.curve, .nonzero .point] => true
  | .ecAddMul, [r, s, k, a] => r.size == 1 && s.size == 3 && k.size == 1 && a.size == 2
  | .intRangeTryNew, [p, a, b] => p.size == 1 && match signed a, signed b with
    | some x, some y => x.2 - y.1 < 2 ^ 128 && y.2 - x.1 < 2 ^ 128
    | _, _ => false
  | .spanFromTuple _, [a] => a.size == 1
  | .builtin op, p :: as => p.size == 1 && as.length == op.inputs && as.all (·.size == 1)
  | .syscallFrame op, g :: s :: as => g.size == 1 && s.size == 1 && as.map Ty.size == op.inputs
  | i, ss => readyRare i ss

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

open HairyCairoChecker.Gas.Pointers in
/-- Operands that `readyRare` accepts satisfy the precondition. -/
theorem readyRare_sound {i : Impl} {ss : List Ty} {ins : List Value} (h : readyRare i ss = true)
    (good : Ty.Goods R ss ins) : ((strictSem i) R).pre ins := by
  unfold readyRare at h
  split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  all_goals first
    | (match ins, good with | [], _ => exact rfl)
    | (obtain ⟨v, rfl, g⟩ := one good; obtain ⟨x, rfl⟩ := single g h; exact ⟨x, rfl⟩)
    | (obtain ⟨v, rfl, g⟩ := one good; obtain ⟨x, y, rfl⟩ := double g h; exact ⟨x, y, rfl⟩)
    | (obtain ⟨v, rfl, g⟩ := one good; exact ⟨v, rfl, g.length.trans h⟩)
    | (obtain ⟨v, w, rfl, g, g'⟩ := two good
       obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl⟩ := single g' h.2; exact ⟨x, y, rfl⟩)
    | skip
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
    obtain ⟨p, rfl⟩ := single g h.1; obtain ⟨x, rfl, small⟩ := number g' h.2
    exact ⟨p, x, rfl, small⟩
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
    | (match ins, good with | [], _ => exact rfl)
    | (obtain ⟨v, rfl, g⟩ := one good; obtain ⟨x, rfl⟩ := single g h; exact ⟨x, rfl⟩)
    | (obtain ⟨v, rfl, g⟩ := one good; obtain ⟨x, y, rfl⟩ := double g h; exact ⟨x, y, rfl⟩)
    | (obtain ⟨v, rfl, g⟩ := one good; exact ⟨v, rfl, g.length.trans h⟩)
    | (obtain ⟨v, w, rfl, g, g'⟩ := two good
       obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl⟩ := single g' h.2; exact ⟨x, y, rfl⟩)
    | skip
  · obtain ⟨v, w, rfl, g, g'⟩ := two good; exact ⟨v, w, rfl, by rw [g.length, g'.length, h]⟩
  -- gas
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl, small⟩ := number g' h.2
    exact ⟨x, y, rfl, small⟩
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
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl, small⟩ := number g' h.2
    exact ⟨x, y, rfl, small⟩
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
    obtain ⟨x, rfl⟩ := single g h.1; obtain ⟨y, rfl, small⟩ := number g' h.2
    exact ⟨x, y, rfl, small⟩
  · obtain ⟨v, w, rfl, g, g'⟩ := two good
    obtain ⟨x, rfl⟩ := single g h.1.1; obtain ⟨y, rfl, small⟩ := number g' h.1.2
    obtain ⟨s, e, le⟩ := Option.any_eq_true _ _ |>.mp h.2
    simp only [decide_eq_true_eq] at le
    obtain ⟨z, l, -, same⟩ := range_sound e g'
    have u := h.1.2
    unfold under at u
    rw [e] at u
    simp only [Bool.and_eq_true, decide_eq_true_eq] at u
    have r := range_sound e g'
    refine ⟨x, y, rfl, ?_, small⟩
    obtain ⟨z, l, r, same⟩ := r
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
    obtain ⟨one, h⟩ := h
    split at h
    · rename_i s t es et
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨p, rfl⟩ := single g one; obtain ⟨x, rfl, a, b, -⟩ := whole_number g' es
      obtain ⟨y, rfl, c, d, -⟩ := whole_number g'' et
      exact ⟨p, x, y, rfl, by omega, by omega⟩
    · cases h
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
    obtain ⟨one, h⟩ := h
    split at h
    · rename_i s t es et
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨p, rfl⟩ := single g one; obtain ⟨x, rfl, a, b, -⟩ := whole_number g' es
      obtain ⟨y, rfl, c, d, -⟩ := whole_number g'' et
      exact ⟨p, x, y, rfl, by omega, by omega⟩
    · cases h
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
