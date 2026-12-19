import HairyCairoSpec.Refine.AutomaticRules

/-! # Multi-limb arithmetic with linear product verification

The rules produce canonical high and low halves. Product tokens are
relational, so a verifier receives the actual multiplication equation.
The checker pairs every producer with its mandatory verification chain.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- Addition of bounded nonnegative carries, before any widening. -/
def addCarries (a b : Nat) (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128)
    (sum : 0 < a + b ∧ a + b < 2^128) : Rule (fun _ => felt252BinOp (· + ·)) :=
  single _ [scalar (.carry a ha), scalar (.carry b hb)] [scalar (.carry (a+b) sum)]
    (fun vs => [[part (vs.headD []) 0 + part (vs[1]?.getD []) 0]]) (felt252BinOp_det _)
    fun _ hv => by
      obtain ⟨x, _, rfl, hx, h⟩ := takeCell hv
      obtain ⟨y, _, rfl, hy, he⟩ := takeCell h
      cases he
      have bound := Nat.add_le_add (show x.val ≤ a from hx) (show y.val ≤ b from hy)
      have fits : (x + y).val ≤ a + b := by
        rw [Felt.val_add_of_lt (Nat.lt_of_le_of_lt bound (Nat.lt_trans sum.2 (by decide)))]
        exact bound
      exact ⟨.cons (.cons fits .nil) .nil, ⟨x, y, rfl⟩, rfl, x, y, rfl, rfl⟩

private def digit (n j : Nat) : Felt :=
  ⟨n / (2^128)^j % 2^128, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

private theorem fits (n j : Nat) : (digit n j).val < 2^128 :=
  Nat.mod_lt _ (by decide)

private theorem pair_eq (n : Nat) (h : n < 2^256) :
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

private def words (id n : Nat) : Ty := .mk (some id) (List.replicate n (.word 128))

/-- Exact floor root of a nominal u256 and the seven-cell pointer advance. -/
def rootPair (pair : Nat) : Rule (fun _ => doubleRoot) :=
  single _ [scalar .rc, words pair 2] [scalar .rc, scalar (.word 128)]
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

private def quadTypes (pair quad id : Nat) :=
  [scalar .rc, words quad 4, words pair 2] ++ List.replicate 5 (Ty.product id)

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
  single _ [scalar .rc, words quad 4, .divisor256 divisor] (quadTypes pair quad id)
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
