import HairyCairoSpec.Refine.AutomaticRules
import HairyCairoSpec.Sierra.Libfuncs.Bounded
import HairyCairoSpec.Sierra.Libfuncs.Double

/-! # Multi-limb arithmetic with linear product verification

The rules produce canonical high and low halves. Product tokens are
relational, so a verifier receives the actual multiplication equation.
The checker pairs every producer with its mandatory verification chain.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

private def boundedAddition (a b c : Cell)
    (fits : ∀ x y, a.ok x → b.ok y → c.ok (x+y)) : Rule (fun _ => felt252BinOp (· + ·)) :=
  single _ [scalar a, scalar b] [scalar c]
    (fun vs => [[part (vs.headD []) 0 + part (vs[1]?.getD []) 0]]) (felt252BinOp_det _)
    fun _ hv => by
      obtain ⟨x, _, rfl, hx, h⟩ := takeCell hv
      obtain ⟨y, _, rfl, hy, he⟩ := takeCell h
      cases he
      exact ⟨.cons (.cons (fits x y hx hy) .nil) .nil, ⟨x,y,rfl⟩, rfl,x,y,rfl,rfl⟩

/-- Addition of bounded nonnegative carries, before any widening. -/
def addCarries (a b : Nat) (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128)
    (sum : 0 < a + b ∧ a + b < 2^128) : Rule (fun _ => felt252BinOp (· + ·)) :=
  boundedAddition (.carry a ha) (.carry b hb) (.carry (a+b) sum) fun x y hx hy => by
    have bound := Nat.add_le_add (show x.val ≤ a from hx) (show y.val ≤ b from hy)
    change (x + y).val ≤ a+b
    rw [Felt.val_add_of_lt (Nat.lt_of_le_of_lt bound (Nat.lt_trans sum.2 (by decide)))]
    exact bound

/-- The singleton input contributes exactly one, with no reduction in the field. -/
theorem increment_exact {a : Nat} {x y : Felt} (bound : a+1 < 2^128) (hx : x.val ≤ a)
    (hy : (Cell.positive 1 1 (by decide) false).ok y) :
    (x+y).val = x.val+1 ∧ (x+y).val < 2^128 := by
  change 1 ≤ (y.val : Int) ∧ (y.val : Int) ≤ 1 at hy
  have prime : 2^128 < PRIME := by decide
  rw [Felt.val_add_of_lt (a := x) (b := y) (by omega)]
  omega

/-- Adding the singleton [1,1] to a nonnegative carry shifts both endpoints. -/
def incrementCarry (a : Nat) (ha : 0 < a ∧ a < 2^128) (bound : a+1 < 2^128) :
    Rule (fun _ => felt252BinOp (· + ·)) :=
  have prime : 2^128 < PRIME := by decide
  boundedAddition (.carry a ha) (.positive 1 1 (by decide) false)
    (.positive 1 (a+1 : Nat) (by omega) false)
    fun x y hx hy => by
      change x.val ≤ a at hx
      have exactSum := (increment_exact bound hx hy).1
      change 1 ≤ ((x+y).val : Int) ∧ ((x+y).val : Int) ≤ ↑(a+1)
      omega

/-- The trimmed value is the actual maximum. The other branch returns the
same word, with precisely [0,2^128-2] as its narrowed interval. -/
def trimMaximum : Rule (fun _ => boundedTrim (2^128-1)) where
  inputs := [scalar (.word 128)]
  outputs := [[], [scalar (.carry (2^128-2) (by decide))]]
  eval vs := if (part (vs.headD []) 0).val = 2^128-1 then (0,[]) else (1,vs)
  valid := by
    intro _ h
    obtain ⟨x, _, rfl, hx, he⟩ := takeCell h
    cases he
    change x.val < 2^128 at hx
    have atMax : x = Felt.ofInt (2^128-1) ↔ x.val = 2^128-1 := by
      rw [Fin.ext_iff, Felt.val_ofInt_of_nonneg (by decide) (by decide)]
      rfl
    by_cases hit : (part ([[x]].headD []) 0).val = 2^128-1
    · rw [ite_eq_left hit]
      exact ⟨[], rfl, .nil, fun _ => ⟨⟨x,rfl⟩,boundedTrim_det _,x,rfl,.inl ⟨rfl,atMax.mpr hit,rfl⟩⟩⟩
    · rw [ite_eq_right hit]
      change x.val ≠ 2^128-1 at hit
      have narrow : x.val ≤ 2^128-2 := by omega
      exact ⟨_, rfl, .cons (.cons narrow .nil) .nil, fun _ =>
        ⟨⟨x,rfl⟩,boundedTrim_det _,x,rfl,.inr ⟨rfl,mt atMax.mp hit,rfl⟩⟩⟩

/-- A verified product's high half always enters the incrementable branch.
Both branches are still statically checked by the interpreter. -/
theorem trim_product {a b h l : Felt} (ha : a.val < 2^128) (hb : b.val < 2^128)
    (ok : MulOK a b h l) : trimMaximum.eval [[h]] = (1,[[h]]) ∧ h.val+1 < 2^128 := by
  have maxProduct := Nat.mul_le_mul (show a.val ≤ 2^128-1 by omega) (show b.val ≤ 2^128-1 by omega)
  have eq := ok.2.2
  change (if h.val = 2^128-1 then _ else _) = _ ∧ _
  rw [ite_eq_right (by omega)]
  exact ⟨rfl, by omega⟩

/-- The `j`th 128-bit digit of `n`. -/
def digit (n j : Nat) : Felt :=
  ⟨n / (2^128)^j % 2^128, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

theorem fits (n j : Nat) : (digit n j).val < 2^128 :=
  Nat.mod_lt _ (by decide)

/-- Two digits determine a 256-bit number. -/
theorem pair_eq (n : Nat) (h : n < 2^256) :
    wideValue (digit n 0) (digit n 1) = n := by
  simp only [wideValue, digit]
  omega

private theorem quad_eq (n : Nat) (h : n < 2^512) :
    quadValue (digit n 0) (digit n 1) (digit n 2) (digit n 3) = n := by
  simp only [quadValue, digit]
  omega

private def hi (a b : Felt) := digit (a.val * b.val) 1
private def lo (a b : Felt) := digit (a.val * b.val) 0
private def token (a b : Felt) := [a, b, hi a b, lo a b]

private theorem product {a b : Felt} (ha : a.val < 2^128) (hb : b.val < 2^128) :
    MulOK a b (hi a b) (lo a b) := by
  have eq : wideValue (lo a b) (hi a b) = a.val * b.val :=
    pair_eq _ (show a.val * b.val < 2^128 * 2^128 from Nat.mul_lt_mul_of_lt_of_lt ha hb)
  exact ⟨fits _ _, fits _ _, eq.symm.trans (Nat.add_comm _ _)⟩

private theorem token_valid (id : Nat) {a b : Felt} (ha : a.val < 2^128) (hb : b.val < 2^128) :
    (Ty.product id).Valid (token a b) := by
  have m := product ha hb
  exact ⟨.cons ha (.cons hb (.cons m.1 (.cons m.2.1 .nil))), m⟩

/-- Return the high half, low half and the evidence passed to the verifier. -/
def produceProduct (id : Nat) : Rule (fun _ => guaranteedMul) :=
  single _ [scalar (.word 128), scalar (.word 128)]
    [scalar (.word 128), scalar (.word 128), .product id]
    (fun vs =>
      let a := part (vs.headD []) 0
      let b := part (vs[1]?.getD []) 0
      [[hi a b], [lo a b], token a b]) guaranteedMul_det fun _ hv => by
    obtain ⟨a, _, rfl, ha, h⟩ := takeCell hv
    obtain ⟨b, _, rfl, hb, he⟩ := takeCell h
    cases he
    have m := product (a := a) (b := b) ha hb
    exact ⟨.cons (.cons m.1 .nil) (.cons (.cons m.2.1 .nil)
      (.cons (token_valid id (a := a) (b := b) ha hb) .nil)),
      ⟨a, b, rfl, ha, hb⟩, rfl, a, b, hi a b, lo a b, rfl, rfl, m⟩

private theorem verify_det : verifyMul.Deterministic := by
  rintro _ _ _ _ _ _ ⟨rfl, p, a, b, h, l, rfl, rfl, -⟩ ⟨rfl, _, _, _, _, _, same, rfl, -⟩
  cases same
  exact ⟨rfl, rfl⟩

/-- Consume only a verified product in the designated nominal domain. -/
def consumeProduct (id : Nat) : Rule (fun _ => verifyMul) :=
  single _ [scalar .rc, .product id] [scalar .rc]
    (fun vs => [[part (vs.headD []) 0 + Felt.ofNat' 9]]) verify_det fun _ hv => by
    obtain ⟨p, _, rfl, _, h⟩ := takeCell hv
    obtain ⟨v, rfl, shape, law⟩ := oneValid h
    cases shape with | cons ha hs =>
    cases hs with | cons hb hs =>
    cases hs with | cons _ hs =>
    cases hs with | cons _ hs =>
    cases hs
    exact ⟨.cons (.cons trivial .nil) .nil, ⟨[p], _, _, _, _, rfl, ha, hb⟩,
      rfl, p, _, _, _, _, rfl, rfl, law⟩


private def quadAnswer (p d e : Felt) (q r : Nat) : List Value :=
  let a := digit q 0
  let b := digit q 1
  let c := digit q 2
  [[p + Felt.ofNat' 12], [a, b, c, digit q 3], [digit r 0, digit r 1],
    token a d, token a e, token b d, token b e, token c d]

private def quadEval (vs : List Value) :=
  let p := part (vs.headD []) 0
  let v := vs[1]?.getD []
  let w := vs[2]?.getD []
  let d := part w 0
  let e := part w 1
  let n := quadValue (part v 0) (part v 1) (part v 2) (part v 3)
  let m := wideValue d e
  quadAnswer p d e (n / m) (n % m)

/-- A nominal type of `n` 128-bit words. -/
def wideWords (id n : Nat) : Ty := .mk (some id) (List.replicate n (.word 128))

private theorem pair_zero (lo hi : Felt) :
    [[lo,hi]] = [[0,0]] ↔ wideValue lo hi = 0 := by
  constructor
  · intro h
    have eq := (List.cons.inj h).1
    cases eq
    rfl
  · intro h
    unfold wideValue at h
    have low : lo = 0 := Fin.ext (show lo.val = 0 by omega)
    have high : hi = 0 := Fin.ext (show hi.val = 0 by omega)
    rw [low,high]

/-- The zero arm consumes the pair. The other arm preserves both limbs and
proves the additional nonzero condition needed by either wide division. -/
def zeroPair (pair divisor : Nat) : Rule (fun _ => doubleIsZero) where
  inputs := [wideWords pair 2]
  outputs := [[], [.divisor256 divisor]]
  eval vs := if vs = [[0,0]] then (0,[]) else (1, vs)
  valid := by
    intro _ typed
    obtain ⟨_, rfl, limbs⟩ := one typed
    cases limbs with | @cons _ _ lo _ low rest =>
    cases rest with | @cons _ _ hi _ high tail =>
    cases tail
    by_cases zero : [[lo,hi]] = [[0,0]]
    · rw [ite_eq_left zero]
      exact ⟨[],rfl,.nil,fun _ =>
        ⟨⟨lo,hi,rfl⟩,doubleIsZero_det,.inl ⟨rfl,zero,rfl⟩⟩⟩
    · rw [ite_eq_right zero]
      have positive : 0 < wideValue lo hi := Nat.pos_of_ne_zero (mt (pair_zero lo hi).mpr zero)
      exact ⟨[.divisor256 divisor],rfl,.cons ⟨.cons low (.cons high .nil),positive⟩ .nil,
        fun _ => ⟨⟨lo,hi,rfl⟩,doubleIsZero_det,.inr ⟨rfl,zero,rfl⟩⟩⟩

/-- The decision agrees with the mathematical value on the full pair,
including when the low limb alone vanishes. -/
theorem zeroPair_exact (pair divisor : Nat) (lo hi : Felt) :
    (zeroPair pair divisor).eval [[lo,hi]] =
      if wideValue lo hi = 0 then (0,[]) else (1,[[lo,hi]]) := by
  simp only [zeroPair, pair_zero]

/-- Exact floor root of a nominal u256 and the seven-cell pointer advance. -/
def rootPair (pair : Nat) : Rule (fun _ => doubleRoot) :=
  single _ [scalar .rc, wideWords pair 2] [scalar .rc, scalar (.word 128)]
    (fun vs =>
      let v := vs[1]?.getD []
      [[part (vs.headD []) 0 + Felt.ofNat' 7], [Felt.ofNat' (wideValue (part v 0) (part v 1)).sqrt]])
    doubleRoot_det fun _ h => by
      obtain ⟨p, _, rfl, _, hs⟩ := takeCell h
      obtain ⟨_, rfl, limbs⟩ := one hs
      cases limbs with | @cons _ _ x _ hx rest =>
      cases rest with | @cons _ _ y _ hy endCells =>
      cases endCells
      change x.val < 2^128 at hx
      change y.val < 2^128 at hy
      let n := wideValue x y
      have width : n < 2^128 * 2^128 := by unfold n wideValue; omega
      have bound : n.sqrt < 2^128 := Nat.lt_of_not_ge fun h =>
        Nat.not_le_of_gt width (Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le n))
      have repr := MathUnsigned.read_nat bound (by decide)
      have fits : (Felt.ofNat' n.sqrt).val < 2^128 := repr.symm ▸ bound
      refine ⟨.cons (.cons trivial .nil) (.cons (.cons fits .nil) .nil), ⟨p, x, y, rfl, hx, hy⟩,
        rfl, p, x, y, Felt.ofNat' n.sqrt, rfl, rfl, fits, ?_⟩
      rw [repr]
      exact (Math.Unsigned.sqrt_iff ..).mp rfl

private def pairAnswer (p d : Felt) (q r : Nat) : List Value :=
  [[p + Felt.ofNat' 6], [digit q 0, digit q 1], [digit r 0, digit r 1], token (digit q 0) d]

private def pairEval (vs : List Value) :=
  let p := part (vs.headD []) 0
  let x := vs[1]?.getD []
  let y := vs[2]?.getD []
  let numerator := wideValue (part x 0) (part x 1)
  let denominator := wideValue (part y 0) (part y 1)
  pairAnswer p (part y 0) (numerator / denominator) (numerator % denominator)

private theorem pairLaw (p x y d e : Felt) (hx : x.val < 2^128) (hy : y.val < 2^128)
    (hd : d.val < 2^128) (he : e.val < 2^128) (pos : 0 < wideValue d e) :
    let ins := [[p], [x,y], [d,e]]
    guaranteedDoubleDiv.pre ins ∧ guaranteedDoubleDiv.rel 0 ins (pairEval ins) := by
  let n := wideValue x y
  let m := wideValue d e
  let q := n / m
  let r := n % m
  have dividend : n < 2^256 := by unfold n wideValue; omega
  have divisor : m < 2^256 := by unfold m wideValue; omega
  have quotient := pair_eq q (Nat.lt_of_le_of_lt (Nat.div_le_self n m) dividend)
  have remainder := pair_eq r (Nat.lt_trans (Nat.mod_lt n pos) divisor)
  exact ⟨⟨p, x, y, d, e, rfl, hx, hy, hd, he, pos⟩, rfl, p, x, y, d, e,
    digit q 0, digit q 1, digit r 0, digit r 1, _, _, rfl, rfl, product (fits q 0) hd,
    fits q 0, fits q 1, fits r 0, fits r 1, quotient, remainder⟩

/-- Unsigned division on two limbs. The last output is a linear token
for the low quotient limb multiplied by the low divisor limb. -/
def dividePair (pair divisor id : Nat) : Rule (fun _ => guaranteedDoubleDiv) :=
  single _ [scalar .rc, wideWords pair 2, .divisor256 divisor]
    [scalar .rc, wideWords pair 2, wideWords pair 2, .product id] pairEval guaranteedDoubleDiv_det
    fun _ hv => by
      obtain ⟨p, _, rfl, _, h⟩ := takeCell hv
      cases h with | cons limbs rest =>
      cases limbs with | @cons _ _ x _ hx hs =>
      cases hs with | @cons _ _ y _ hy hs =>
      cases hs
      obtain ⟨_, rfl, shape, pos⟩ := oneValid rest
      cases shape with | @cons _ _ d _ hd hs =>
      cases hs with | @cons _ _ e _ he hs =>
      cases hs
      let q := wideValue x y / wideValue d e
      let r := wideValue x y % wideValue d e
      exact ⟨.cons (.cons trivial .nil)
        (.cons (.cons (fits q 0) (.cons (fits q 1) .nil))
          (.cons (.cons (fits r 0) (.cons (fits r 1) .nil))
            (.cons (token_valid id (fits q 0) (b := d) hd) .nil))),
        pairLaw p x y d e hx hy hd he pos⟩

/-- For a ranged division the output type follows both actual operands.
This proof works for a strict singleton divisor as well as an interval. -/
def divideIntervals (n d : Nat) (input denominator : Cell) (q r : Nat)
    (quotient : 0 < q ∧ q < 2^128) (remainder : 0 < r ∧ r < 2^128)
    (bounds : ∀ x y, input.ok x → denominator.ok y →
      x.val < n ∧ y.val < d ∧ 0 < y.val ∧ x.val / y.val ≤ q ∧ x.val % y.val ≤ r) :
    Rule (fun _ => rangedDivmod n d) :=
  single _ [scalar .rc, scalar input, scalar denominator]
    [scalar .rc, scalar (.carry q quotient), scalar (.carry r remainder)]
    (fun vs =>
      let x := (part (vs[1]?.getD []) 0).val
      let y := (part (vs[2]?.getD []) 0).val
      [[part (vs.headD []) 0 + 3],[Felt.ofNat' (x / y)],[Felt.ofNat' (x % y)]])
    (rangedDivmod_det _ _) fun _ ht => by
      obtain ⟨p,_,rfl,_,ht⟩ := takeCell ht
      obtain ⟨x,_,rfl,hx,ht⟩ := takeCell ht
      obtain ⟨y,_,rfl,hy,done⟩ := takeCell ht
      cases done
      obtain ⟨left,right,pos,hq,hr⟩ := bounds x y hx hy
      have qread := MathUnsigned.read_nat (Nat.lt_of_le_of_lt (Nat.div_le_self x.val y.val) x.isLt)
        (Nat.le_refl _)
      have rread := MathUnsigned.read_nat (Nat.mod_lt x.val pos) (Nat.le_of_lt y.isLt)
      exact ⟨.cons (.cons trivial .nil)
        (.cons (.cons (Nat.le_trans (Nat.le_of_eq qread) hq) .nil) (.cons (.cons (Nat.le_trans (Nat.le_of_eq rread) hr) .nil) .nil)),
        ⟨p,x,y,rfl,left,right,pos⟩,rfl,p,x,y,_,_,rfl,rfl,qread,rread⟩

/-- A u16 divided by the wrapped singleton 256 yields two bounded bytes. -/
def divideBytes : Rule (fun _ => rangedDivmod 65536 257) :=
  divideIntervals 65536 257 (.word 16) (.positive 256 256 (by decide) true)
    255 255 (by decide) (by decide) fun x y hx hy => by
      change x.val < 2^16 at hx
      change 256 ≤ (y.val : Int) ∧ (y.val : Int) ≤ 256 at hy
      have exactDivisor : y.val = 256 := by omega
      rw [exactDivisor]
      omega

/-- Only the unwrapped [0,255] result can be viewed as a byte here. -/
def carryToByte : Rule (fun _ => passthrough) :=
  coerce (.carry 255 (by decide)) (.word 8) fun x hx => by
    change x.val ≤ 255 at hx
    change x.val < 2^8
    omega

private def quadTypes (pair quad id : Nat) :=
  [scalar .rc, wideWords quad 4, wideWords pair 2] ++ List.replicate 5 (Ty.product id)

private theorem quadTyped (pair quad id : Nat) {d e : Felt}
    (hd : d.val < 2^128) (he : e.val < 2^128) (p : Felt) (q r : Nat) :
    Typed (quadTypes pair quad id) (quadAnswer p d e q r) :=
  .cons (.cons trivial .nil)
    (.cons (.cons (fits q 0) (.cons (fits q 1) (.cons (fits q 2) (.cons (fits q 3) .nil))))
      (.cons (.cons (fits r 0) (.cons (fits r 1) .nil))
        (.cons (token_valid id (fits q 0) hd) (.cons (token_valid id (fits q 0) he)
          (.cons (token_valid id (fits q 1) hd) (.cons (token_valid id (fits q 1) he)
            (.cons (token_valid id (fits q 2) hd) .nil)))))))

private theorem quadLaw (p x y z w d e : Felt) (hx : x.val < 2^128) (hy : y.val < 2^128)
    (hz : z.val < 2^128) (hw : w.val < 2^128) (hd : d.val < 2^128) (he : e.val < 2^128)
    (pos : 0 < wideValue d e) :
    let ins := [[p], [x,y,z,w], [d,e]]
    guaranteedQuadDiv.pre ins ∧ guaranteedQuadDiv.rel 0 ins (quadEval ins) := by
  let n := quadValue x y z w
  let m := wideValue d e
  let q := n / m
  let r := n % m
  have dividend : n < 2^512 := by simp only [n, quadValue]; omega
  have divisor : m < 2^256 := by unfold m wideValue; omega
  have quotient := quad_eq q (Nat.lt_of_le_of_lt (Nat.div_le_self n m) dividend)
  have remainder := pair_eq r (Nat.lt_trans (Nat.mod_lt n pos) divisor)
  have ha := fits q 0
  have hb := fits q 1
  have hc := fits q 2
  refine ⟨⟨p, x, y, z, w, d, e, rfl, hx, hy, hz, hw, hd, he, pos⟩, rfl, p, x, y, z, w, d, e,
    digit q 0, digit q 1, digit q 2, digit q 3, digit r 0, digit r 1, _, _, _, _, _, _, _, _, _, _,
    rfl, ?_, ⟨product ha hd, product hb hd, product ha he, product hb he, product hc hd⟩,
    ha, hb, hc, fits q 3, fits r 0, fits r 1, quotient, remainder⟩
  rfl

/-- Exact little-endian division, including all five products in the
consumer order prescribed by the Sierra relation. -/
def divideQuad (pair quad divisor id : Nat) : Rule (fun _ => guaranteedQuadDiv) :=
  single _ [scalar .rc, wideWords quad 4, .divisor256 divisor] (quadTypes pair quad id)
    quadEval guaranteedQuadDiv_det fun _ hv => by
    obtain ⟨p, _, rfl, _, h⟩ := takeCell hv
    cases h with | cons limbs rest =>
    cases limbs with | @cons _ _ x _ hx hs =>
    cases hs with | @cons _ _ y _ hy hs =>
    cases hs with | @cons _ _ z _ hz hs =>
    cases hs with | @cons _ _ w _ hw hs =>
    cases hs
    obtain ⟨_, rfl, shape, pos⟩ := oneValid rest
    cases shape with | @cons _ _ d _ hd hs =>
    cases hs with | @cons _ _ e _ he hs =>
    cases hs
    exact ⟨quadTyped pair quad id (d := d) (e := e) hd he p _ _,
      quadLaw p x y z w d e hx hy hz hw hd he pos⟩

end HairyCairoSpec.Refine.TypedFlow
