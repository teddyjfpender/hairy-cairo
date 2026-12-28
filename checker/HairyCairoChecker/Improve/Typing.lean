import HairyCairoSpec.Improve.Types
import HairyCairoSpec.Opt.Embed
import HairyCairoSpec.Refine.Curve
import HairyCairoChecker.Registry

/-! # The two tables about the types of raw operations

`infer` gives the types of the results of an operation from the types of its operands, and `ready` says when the
types of the operands imply its precondition. Both ask which numbers a value of a type can be: `range` gives the
integers, `under` a bound on the felt, and `signed` a range in which the felt is read as an integer. `Infer` and
`Ready` prove the tables. -/

namespace HairyCairoChecker.Improve

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext asInt)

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

/-! ## What a type says about one number -/

variable {R : RunContext}

theorem good_nat {x : Felt} {n : Nat} (h : x.val < n) : (below n).Good R [x] :=
  ⟨x.val, by omega, by omega, by rw [Felt.ofInt_natCast, Felt.ofNat'_val]⟩

theorem good_between {x : Felt} {lo hi : Int} (a : lo ≤ x.val) (b : x.val ≤ hi) : (Ty.int lo hi).Good R [x] :=
  ⟨x.val, a, b, by rw [Felt.ofInt_natCast, Felt.ofNat'_val]⟩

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

end Infer

end HairyCairoChecker.Improve
