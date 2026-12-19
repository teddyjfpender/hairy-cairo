import HairyCairoSpec.Refine.AutomaticWide
import HairyCairoSpec.Sierra.Libfuncs.Index
import HairyCairoSpec.Sierra.Libfuncs.Overflow
import HairyCairoSpec.Refine.MathSigned

/-! # Executable typing rules for signed words

A wrapped difference produces an unsigned distance. A wrapped arithmetic
result stays signed. All branches keep their own range-check advance.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open Sierra MathUnsigned

private def signedPair (bits : Nat) (out : Cell) (sem : LibfuncSem)
    (f : Felt → Felt → Felt → Answer)
    (law : ∀ p x y, (Cell.signed bits).ok x → (Cell.signed bits).ok y →
      Exact sem [[p], [x], [y]] (f p x y) ∧
      ∃ q z, (f p x y).outputs = [[q], [z]] ∧ out.ok z) : Rule (fun _ => sem) :=
  checkedPair (.signed bits) (.signed bits) [scalar .rc, scalar out] sem f fun p x y hx hy => by
    obtain ⟨r, q, z, values, hz⟩ := law p x y hx hy
    refine ⟨r, ?_⟩
    rw [values]
    exact .cons (.cons trivial .nil) (.cons (.cons hz .nil) .nil)

/-- Normal, negative overflow and positive overflow all return a signed word. -/
def signedArith (bits : Nat) (minus : Bool) (fit : signedBound bits ≤ 2 ^ 128) :
    Rule (fun _ => signedOverflow minus (signedBound bits)) :=
  signedPair bits (.signed bits) _ (MathSigned.overflow minus (signedBound bits))
    fun _ _ _ hx hy => ⟨MathSigned.overflow_exact minus hx hy,
      MathSigned.overflow_bounds minus fit hx hy⟩

/-- Comparisons return the nonnegative residue modulo twice the signed bound. -/
def signedDifference (bits : Nat) (twice : ((2 ^ bits : Nat) : Int) = 2 * signedBound bits) :
    Rule (fun _ => intDiff (2 ^ bits)) :=
  signedPair bits (.word bits) _ (MathSigned.diff (2 ^ bits))
    fun _ _ _ hx hy => ⟨MathSigned.diff_exact twice hx hy, MathSigned.diff_bounds twice hx hy⟩

/-- The product fits strictly inside the double-width signed interval. -/
def signedWide (bits : Nat) (fit : signedBound bits * signedBound bits < signedBound (bits + bits) ∧
    signedBound (bits + bits) ≤ 2 ^ 128) : Rule (fun _ => intWideMul) :=
  binaryRule (.signed bits) (.signed bits) [[scalar (.signed (bits + bits))]] _
    MathSigned.wide fun x y hx hy => by
      obtain ⟨z, values, hz⟩ := MathSigned.wide_bounds fit.1 fit.2 hx hy
      refine ⟨MathSigned.wide_exact, _, rfl, ?_⟩
      rw [values]
      exact .cons (.cons hz .nil) .nil

/-- A failed conversion returns the pointer alone, with no fabricated value. -/
def checkedSigned (bits cost : Nat) (bounds : 2 ^ bits = 2 * 2 ^ (bits - 1) ∧ 2 ^ bits ≤ 2 ^ 128) :
    Rule (fun _ => intoInterval (2 ^ (bits - 1)) (2 ^ bits) cost 3) :=
  checkedUnary .field [[scalar .rc, scalar (.signed bits)], [scalar .rc]] _
    (MathSigned.fromField (2 ^ (bits - 1)) cost)
    (fun _ _ _ => MathSigned.fromField_exact bounds.1 bounds.2) fun p x _ => by
      rcases MathSigned.fromField_bounds (shift := 2 ^ (bits - 1)) (cost := cost) (p := p) (x := x)
        with ⟨hb, q, z, hv, hz⟩ | ⟨hb, q, hv⟩
      · rw [hb, hv]
        exact ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons hz .nil) .nil)⟩
      · rw [hb, hv]
        exact ⟨_, rfl, .cons (.cons trivial .nil) .nil⟩

/-- On small nonpositive intervals the negative-residue decoder coincides
with the signed machine interpretation, including the endpoint zero. -/
theorem nonpositiveSigned {x : Felt} (small : -(2^128) ≤ nonpositiveInt x) :
    asInt x = nonpositiveInt x := by
  have prime : 2 * 2^128 < PRIME := by decide
  unfold asInt nonpositiveInt at *
  split at small <;> split <;> omega

private theorem nonpositiveEncoding {n : Int} (lo : -(2^128) ≤ n) (hi : n ≤ 0) :
    nonpositiveInt (Felt.ofInt n) = n := by
  have eq := asInt_ofInt lo (by omega)
  unfold asInt at eq
  unfold nonpositiveInt
  split at eq <;> split <;> omega

private theorem natSigned {x : Felt} (h : x.val < 2^128) : asInt x = x.val := by
  rw [asInt, ite_eq_left h]

/-- The unique integer operand of a bounded negation. -/
def minusOne : Cell := .nonpositive (-1) (-1) false (by decide)

/-- All machine values except the most negative signed integer. -/
def trimmedSigned (bits : Nat) (fit : 2 ≤ signedBound bits ∧ signedBound bits ≤ 2^127) : Cell :=
  .crossing (1 - signedBound bits) (signedBound bits - 1) (by omega) false

/-- A rejected endpoint produces no result. Its complement retains the same cell. -/
def trimSigned (bits : Nat) (fit : 2 ≤ signedBound bits ∧ signedBound bits ≤ 2^127) :
    Rule (fun _ => boundedTrim (-signedBound bits)) where
  inputs := [scalar (.signed bits)]
  outputs := [[],[scalar (trimmedSigned bits fit)]]
  eval vs :=
    if part (vs.headD []) 0 = Felt.ofInt (-signedBound bits) then (0,[]) else (1,vs)
  valid := by
    intro _ h
    obtain ⟨x, _, rfl, hx, he⟩ := takeCell h
    cases he
    by_cases hit : part ([[x]].headD []) 0 = Felt.ofInt (-signedBound bits)
    · rw [ite_eq_left hit]
      exact ⟨[], rfl, .nil, fun _ =>
        ⟨⟨x,rfl⟩,boundedTrim_det _,x,rfl,.inl ⟨rfl,hit,rfl⟩⟩⟩
    · rw [ite_eq_right hit]
      have diff : asInt x ≠ -signedBound bits := by
        intro eq
        exact hit (eq ▸ (ofInt_asInt x).symm)
      have out : (trimmedSigned bits fit).ok x := by
        change -signedBound bits ≤ asInt x ∧ asInt x < signedBound bits at hx
        simp only [trimmedSigned, Cell.ok, Bool.false_eq_true, false_implies, and_true]
        omega
      exact ⟨_, rfl, .cons (.cons out .nil) .nil, fun _ =>
        ⟨⟨x,rfl⟩,boundedTrim_det _,x,rfl,.inr ⟨rfl,hit,rfl⟩⟩⟩

/-- A field product with the singleton −1 is the exact integer negation. -/
theorem minusOneProduct {x y : Felt} (hy : minusOne.ok y) :
    x * y = Felt.ofInt (-(asInt x)) := by
  change -1 ≤ nonpositiveInt y ∧ nonpositiveInt y ≤ -1 ∧ _ at hy
  have eq : asInt y = -1 := by rw [nonpositiveSigned (by omega)]; omega
  rw [asInt_mul, eq, Int.mul_neg_one]

private def multiplyMinusOne (src dst : Cell)
    (law : ∀ x : Felt, src.ok x → dst.ok (Felt.ofInt (-asInt x))) :
    Rule (fun _ => felt252BinOp (· * ·)) :=
  single _ [scalar src,scalar minusOne] [scalar dst]
    (fun vs => [[part (vs.headD []) 0 * part (vs[1]?.getD []) 0]]) (felt252BinOp_det _)
    fun _ hv => by
      obtain ⟨x, _, rfl, hx, h⟩ := takeCell hv
      obtain ⟨y, _, rfl, hy, he⟩ := takeCell h
      cases he
      have prod : dst.ok (x*y) := by rw [minusOneProduct hy]; exact law x hx
      exact ⟨.cons (.cons prod .nil) .nil, ⟨x,y,rfl⟩, rfl,x,y,rfl,rfl⟩

/-- Trimming the lower endpoint makes negation closed in the remaining interval. -/
def negateTrimmed (bits : Nat) (fit : 2 ≤ signedBound bits ∧ signedBound bits ≤ 2^127) :
    Rule (fun _ => felt252BinOp (· * ·)) :=
  multiplyMinusOne (trimmedSigned bits fit) (trimmedSigned bits fit) fun x h => by
    simp only [trimmedSigned, Cell.ok, Bool.false_eq_true, false_implies, and_true] at h ⊢
    rw [asInt_ofInt (by omega) (by omega)]
    omega

/-- Recover the signed word while preserving its field encoding. -/
def restoreTrimmed (bits : Nat) (fit : 2 ≤ signedBound bits ∧ signedBound bits ≤ 2^127) :
    Rule (fun _ => passthrough) :=
  coerce (trimmedSigned bits fit) (.signed bits) fun _ h => by
    simp only [trimmedSigned, Cell.ok] at h ⊢
    omega

/-- A signed machine domain with both a positive and a negative subinterval. -/
abbrev SignedWidth (bits : Nat) := 2 ≤ signedBound bits ∧ signedBound bits ≤ 2^127

/-- The negative half after a split at zero. Its lower endpoint is included. -/
def signedNegative (bits : Nat) (fit : SignedWidth bits) : Cell :=
  .nonpositive (-signedBound bits) (-1) false (by
    have prime : 2^127 < PRIME := by decide
    unfold Nonpositive SignedWidth at *
    omega)

/-- The magnitude of the minimum negative value is one above the signed maximum. -/
def signedMagnitude (bits : Nat) (fit : SignedWidth bits) : Cell :=
  .positive 1 (signedBound bits) (by
    have prime : 2^127 < PRIME := by decide
    unfold SignedWidth at fit
    omega) false

/-- The positive half of a split includes zero. -/
def signedNonnegative (bits : Nat) (fit : SignedWidth bits) : Cell :=
  .carry (signedBound bits - 1).toNat (by unfold SignedWidth at fit; omega)

/-- Both branches preserve the original operand and advance the pointer once. -/
def splitSigned (bits : Nat) (fit : SignedWidth bits) : Rule (fun _ => constrainInt 0) :=
  checkedUnary (.signed bits)
    [[scalar .rc,scalar (signedNegative bits fit)],[scalar .rc,scalar (signedNonnegative bits fit)]] _
    (fun p x => ⟨if asInt x < 0 then 0 else 1, [[p+1],[x]]⟩)
    (fun p x hx => by
      change -signedBound bits ≤ asInt x ∧ asInt x < signedBound bits at hx
      have machine : machineInteger x := by unfold machineInteger; unfold SignedWidth at fit; omega
      split
      next neg => exact ⟨⟨p,x,rfl,machine⟩,Nat.zero_lt_succ 1,⟨p,x,rfl,rfl,.inl ⟨rfl,neg⟩⟩,constrainInt_det 0⟩
      next pos => exact ⟨⟨p,x,rfl,machine⟩,Nat.lt_succ_self 1,⟨p,x,rfl,rfl,.inr ⟨rfl,by omega⟩⟩,constrainInt_det 0⟩)
    fun p x hx => by
      change -signedBound bits ≤ asInt x ∧ asInt x < signedBound bits at hx
      split
      next neg =>
        have eq : nonpositiveInt x = asInt x := by
          unfold nonpositiveInt asInt at *
          split at neg <;> split <;> omega
        have out : (signedNegative bits fit).ok x := by
          simp only [signedNegative, Cell.ok, eq, Bool.false_eq_true, false_implies, and_true]
          omega
        exact ⟨_,rfl,.cons (.cons trivial .nil) (.cons (.cons out .nil) .nil)⟩
      next pos =>
        have out : (signedNonnegative bits fit).ok x := by
          change x.val ≤ (signedBound bits-1).toNat
          have hp := x.isLt
          unfold asInt at *
          split at pos <;> split at hx <;> omega
        exact ⟨_,rfl,.cons (.cons trivial .nil) (.cons (.cons out .nil) .nil)⟩

/-- The divisor path keeps the strictly positive byte magnitude. -/
def magnitude8 := signedMagnitude 8 (by decide)

/-- The divisor path keeps the nonnegative half as a distinct type. -/
def nonnegative8 := signedNonnegative 8 (by decide)

/-- A failed signed narrowing cannot retain the rejected value.
A successful narrowing consumes one more range check than a failure. -/
def narrowSigned8 : Rule (fun _ => downcastBoth (-128) 128) :=
  checkedUnary (.signed 16) [[scalar .rc,scalar (.signed 8)],[scalar .rc]] _
    (fun p x => if -128 ≤ asInt x ∧ asInt x < 128 then
        ⟨0,[[p + Felt.ofNat' 2],[x]]⟩ else ⟨1,[[p+1]]⟩)
    (fun p x hx => by
      change -32768 ≤ asInt x ∧ asInt x < 32768 at hx
      have machine : machineInteger x := by unfold machineInteger; omega
      split
      next h => exact ⟨⟨p,x,rfl,machine⟩,Nat.zero_lt_succ 1,
        ⟨p,x,rfl,.inl ⟨rfl,h.1,h.2,rfl⟩⟩,downcastBoth_det _ _⟩
      next h => exact ⟨⟨p,x,rfl,machine⟩,Nat.lt_succ_self 1,
        ⟨p,x,rfl,.inr ⟨rfl,by omega,rfl⟩⟩,downcastBoth_det _ _⟩)
    fun _ _ _ => by
      split
      next h => exact ⟨_,rfl,.cons (.cons trivial .nil) (.cons (.cons h .nil) .nil)⟩
      next => exact ⟨_,rfl,.cons (.cons trivial .nil) .nil⟩

/-- Negation of the minimum is safe as an unsigned magnitude. -/
def negateNegative (bits : Nat) (fit : SignedWidth bits) : Rule (fun _ => felt252BinOp (· * ·)) :=
  multiplyMinusOne (signedNegative bits fit) (signedMagnitude bits fit) fun x h => by
    change -signedBound bits ≤ nonpositiveInt x ∧ nonpositiveInt x ≤ -1 ∧ _ at h
    have prime : 2^127 < PRIME := by decide
    unfold SignedWidth at fit
    rw [nonpositiveSigned (by omega)]
    simp only [signedMagnitude, Cell.ok, Felt.val_ofInt_of_nonneg (i := -nonpositiveInt x) (by omega) (by omega)]
    omega

/-- A negative quotient, remainder or product magnitude may include zero. -/
def negativeCarry (cap : Nat) (fit : 0 < cap ∧ cap ≤ 2^127) : Cell :=
  .nonpositive (-(cap : Int)) 0 false (by
    have prime : 2^127 < PRIME := by decide
    unfold Nonpositive
    omega)

/-- Negate a carry without losing its zero endpoint. -/
def negateCarry (cap : Nat) (fit : 0 < cap ∧ cap ≤ 2^127) : Rule (fun _ => felt252BinOp (· * ·)) :=
  multiplyMinusOne (.carry cap (by omega)) (negativeCarry cap fit) fun x h => by
    change x.val ≤ cap at h
    rw [natSigned (by omega)]
    simp only [negativeCarry, Cell.ok, nonpositiveEncoding (n := -(x.val : Int)) (by omega) (by omega),
      Bool.false_eq_true, false_implies, and_true]
    omega

/-- The negative endpoint of the target word is included. -/
def restoreNegative (bits cap : Nat)
    (fit : 0 < cap ∧ (cap : Int) ≤ signedBound bits ∧ signedBound bits ≤ 2^127) :
    Rule (fun _ => passthrough) :=
  coerce (negativeCarry cap (by omega)) (.signed bits) fun x h => by
    change -(cap : Int) ≤ nonpositiveInt x ∧ nonpositiveInt x ≤ 0 ∧ _ at h
    change -signedBound bits ≤ asInt x ∧ asInt x < signedBound bits
    rw [nonpositiveSigned (by omega)]
    omega

/-- The positive endpoint of the target word is excluded. -/
def restoreCarry (bits cap : Nat)
    (fit : 0 < cap ∧ (cap : Int) < signedBound bits ∧ signedBound bits ≤ 2^127) :
    Rule (fun _ => passthrough) :=
  coerce (.carry cap (by omega)) (.signed bits) fun x h => by
    change x.val ≤ cap at h
    change -signedBound bits ≤ asInt x ∧ asInt x < signedBound bits
    rw [natSigned (by omega)]
    omega

/-- A checked magnitude bound. Success retains exactly the original word.
The rejected word is consumed. Each branch advances one range check. -/
def narrowCarry (cap : Nat) (fit : 0 < cap ∧ cap < 2^128) :
    Rule (fun _ => downcast (2^128) (cap+1)) :=
  checkedNarrow (.word 128) (.carry cap fit) (cap+1) 1 1 _
    (fun _ _ h => downcast_exact h) fun _ h => Nat.le_of_lt_succ h

/-- NonZero<[0,127]> keeps the original nominal bounds. -/
def divisor8 : Cell := .nonzeroCarry 127 (by decide)

private def divide8 (input : Cell) (q : Nat) (fit : 0 < q ∧ q < 2^128)
    (bound : ∀ x, input.ok x → x.val ≤ q) : Rule (fun _ => rangedDivmod (q+1) 128) :=
  divideIntervals (q+1) 128 input divisor8 q 126 fit (by decide) fun x y hx hy => by
    change 0 < y.val ∧ y.val ≤ 127 at hy
    have left := bound x hx
    have right := Nat.mod_lt x.val hy.1
    exact ⟨by omega, by omega, hy.1, Nat.le_trans (Nat.div_le_self _ _) left, by omega⟩

/-- The strictly positive magnitude gives quotient at most 128. -/
def divideMagnitude8 : Rule (fun _ => rangedDivmod 129 128) :=
  divide8 magnitude8 128 (by decide) fun x h => by
    change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ 128 at h
    omega

/-- Nonnegative signed bytes give quotient at most 127. -/
def divideNonnegative8 : Rule (fun _ => rangedDivmod 128 128) :=
  divide8 nonnegative8 127 (by decide) fun _ h => h

/-- The unsigned target must contain the entire nonnegative half of the
signed source. Both branches consume exactly one range check. The failure
branch consumes the operand and exposes no value. -/
def narrowSignedToWord (src dst : Nat)
    (fit : signedBound src ≤ ((2^dst : Nat) : Int) ∧ ((2^dst : Nat) : Int) ≤ 2^128) :
    Rule (fun _ => downcastNonnegative (2^dst : Nat)) :=
  checkedUnary (.signed src) [[scalar .rc,scalar (.word dst)],[scalar .rc]] _
    (fun p x => if 0 ≤ asInt x then ⟨0, [[p+1],[x]]⟩ else ⟨1, [[p+1]]⟩)
    (fun p x hx => by
      change -signedBound src ≤ asInt x ∧ asInt x < signedBound src at hx
      have machine : machineInteger x := by unfold machineInteger; omega
      have hi : asInt x < ((2^dst : Nat) : Int) := by omega
      split
      next h => exact ⟨⟨p,x,rfl,machine,hi⟩,Nat.zero_lt_succ 1,
        ⟨p,x,rfl,.inl ⟨rfl,h,hi,rfl⟩⟩,downcastNonnegative_det _⟩
      next h => exact ⟨⟨p,x,rfl,machine,hi⟩,Nat.lt_succ_self 1,
        ⟨p,x,rfl,.inr ⟨rfl,by omega,rfl⟩⟩,downcastNonnegative_det _⟩)
    fun _ x hx => by
      split
      next h =>
        have out : x.val < 2^dst := by
          change -signedBound src ≤ asInt x ∧ asInt x < signedBound src at hx
          have prime := x.isLt
          unfold asInt at hx h
          split at h <;> split at hx <;> omega
        exact ⟨_,rfl,.cons (.cons trivial .nil) (.cons (.cons out .nil) .nil)⟩
      next => exact ⟨_,rfl,.cons (.cons trivial .nil) .nil⟩

end HairyCairoSpec.Refine.TypedFlow
