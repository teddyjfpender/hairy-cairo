import HairyCairoSpec.Math.Inverse
import HairyCairoSpec.Refine.AutomaticWide
import HairyCairoSpec.Sierra.Libfuncs.ModInverse

/-! # Modular inversion with free multiplication tokens

`u256_guarantee_inv_mod_n` returns the unique inverse below the modulus, or
nothing. It also returns eight or two verified product tokens. The final
relation says that each token is a correct product but does not say of which
factors, so the libfunc is not deterministic. The tokens are unreadable, and
`u128_mul_guarantee_verify` only advances the range-check pointer, so every
continuation gives one return for all choices.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

theorem limbs_unique {x y u v : Felt} (hx : x.val < 2^128) (hu : u.val < 2^128)
    (eq : wideValue x y = wideValue u v) : x = u ∧ y = v := by
  unfold wideValue at eq
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private def zeroToken : Value := [0, 0, 0, 0]

private theorem zero_ready : ModInverse.Ready zeroToken ∧ ModInverse.Valid zeroToken :=
  ⟨⟨0, 0, 0, 0, rfl, by decide, by decide⟩, ⟨0, 0, 0, 0, rfl, by unfold MulOK; decide⟩⟩

private theorem token_type {id : Nat} {t : Value} (r : ModInverse.Ready t) (v : ModInverse.Valid t) :
    (Ty.product id).Valid t := by
  obtain ⟨a, b, hi, lo, rfl, ha, hb⟩ := r
  obtain ⟨_, _, _, _, eq, ok⟩ := v
  cases eq
  exact ⟨.cons ha (.cons hb (.cons ok.1 (.cons ok.2.1 .nil))), ok⟩

private theorem tokens_typed {id : Nat} : ∀ {ts : List Value},
    (∀ t ∈ ts, ModInverse.Ready t ∧ ModInverse.Valid t) →
    Typed (List.replicate ts.length (.product id)) ts
  | [], _ => .nil
  | _ :: _, h => .cons (token_type (h _ (List.mem_cons_self ..)).1 (h _ (List.mem_cons_self ..)).2)
      (tokens_typed fun t m => h t (List.mem_cons_of_mem _ m))

private theorem hidden_tokens {id n : Nat} {us vs : List Value} :
    Same (List.replicate n (Ty.product id)) us vs :=
  .hidden fun t m => by rw [List.eq_of_mem_replicate m]; rfl

theorem Same.cons {t : Ty} {ts : List Ty} {v w : Value} {vs ws : List Value} (eq : v = w)
    (h : Same ts vs ws) : Same (t :: ts) (v :: vs) (w :: ws)
  | 0, _, _, _ => by rw [eq]; rfl
  | i+1, u, hu, r => h i u hu r

/-- Advance the range-check pointer past the checks of the selected branch. -/
def inverseOut (p : Felt) : Option Nat → Nat × List Value
  | some r => (0, [p + Felt.ofNat' 9] :: [digit r 0, digit r 1] :: List.replicate 8 zeroToken)
  | none => (1, [p + Felt.ofNat' 7] :: List.replicate 2 zeroToken)

/-- Search for the inverse of the second operand modulo the third. -/
def inverseEval (vs : List Value) : Nat × List Value :=
  let x := vs[1]?.getD []
  let n := vs[2]?.getD []
  inverseOut (part (vs[0]?.getD []) 0)
    (modInverse (wideValue (part x 0) (part x 1)) (wideValue (part n 0) (part n 1)))

/-- The unique inverse and its tokens, or the tokens of a failed search. -/
def invertPair (pair divisor id : Nat) : Step (fun _ => guaranteedInverse) where
  inputs := [scalar .rc, wideWords pair 2, .divisor256 divisor]
  outputs := [scalar .rc :: .divisor256 divisor :: List.replicate 8 (.product id),
    scalar .rc :: List.replicate 2 (.product id)]
  eval := inverseEval
  valid := by
    intro _ hv
    obtain ⟨p, _, rfl, _, h⟩ := takeCell hv
    cases h with | cons limbs rest =>
    cases limbs with | @cons _ _ x _ hx hs =>
    cases hs with | @cons _ _ y _ hy hs =>
    cases hs
    obtain ⟨_, rfl, shape, pos⟩ := oneValid rest
    cases shape with | @cons _ _ d _ hd hs =>
    cases hs with | @cons _ _ e _ he hs =>
    cases hs
    change 0 < wideValue d e at pos
    have bound : wideValue d e < 2^256 := by
      have hd : d.val < 2^128 := hd
      have he : e.val < 2^128 := he
      unfold wideValue; omega
    have pre : guaranteedInverse.pre [[p], [x, y], [d, e]] := ⟨p, x, y, d, e, rfl, hx, hy, hd, he, pos⟩
    have zeros {n : Nat} : ∀ t ∈ List.replicate n zeroToken, ModInverse.Ready t ∧ ModInverse.Valid t :=
      fun t m => List.eq_of_mem_replicate m ▸ zero_ready
    have eval : inverseEval [[p], [x, y], [d, e]] =
        inverseOut p (modInverse (wideValue x y) (wideValue d e)) := rfl
    rw [eval]
    cases found : modInverse (wideValue x y) (wideValue d e) with
    | some r =>
      obtain ⟨r0, r1, inv⟩ := modInverse_some found
      have value : wideValue (digit r 0) (digit r 1) = r := pair_eq _ (Nat.lt_trans r1 bound)
      have good : ModInverse.Success x y d e (digit r 0) (digit r 1) := by
        rw [ModInverse.Success, value]
        exact ⟨fits r 0, fits r 1, r0, r1, inv⟩
      have typed : ∀ {u v : Felt}, ModInverse.Success x y d e u v →
          (Ty.divisor256 divisor).Valid [u, v] := fun s =>
        ⟨.cons s.1 (.cons s.2.1 .nil), s.2.2.1⟩
      refine ⟨_, rfl, .cons (.cons trivial .nil) (.cons (typed good) ?_), fun _ => ⟨pre, ⟨?_, rfl, zeros⟩, ?_⟩⟩
      · simpa using tokens_typed (id := id) (ts := List.replicate 8 zeroToken) zeros
      · exact ⟨p, x, y, d, e, _, rfl, .inl ⟨rfl, _, _, rfl, good⟩⟩
      · rintro b ys ⟨⟨_, _, _, _, _, ts, eq, out⟩, count, tokens⟩
        cases eq
        rcases out with ⟨rfl, u, v, rfl, other⟩ | ⟨rfl, rfl, fail⟩
        · have same := inverse_unique other.2.2.2.1 (value ▸ r1) other.2.2.2.2 (value.symm ▸ inv)
          obtain ⟨rfl, rfl⟩ := limbs_unique other.1 (fits r 0) same
          have len : ts.length = 8 := by simpa [ModInverse.offset, ModInverse.count] using count
          refine ⟨rfl, .cons (.cons trivial .nil) (.cons (typed good) (len ▸ tokens_typed tokens)), ?_⟩
          exact .cons rfl (.cons rfl hidden_tokens)
        · exact absurd inv (fail.no_inverse r)
    | none =>
      have fail : ModInverse.Failure x y d e := modInverse_none pos found
      refine ⟨_, rfl, .cons (.cons trivial .nil) ?_, fun _ => ⟨pre, ⟨?_, rfl, zeros⟩, ?_⟩⟩
      · simpa using tokens_typed (id := id) (ts := List.replicate 2 zeroToken) zeros
      · exact ⟨p, x, y, d, e, _, rfl, .inr ⟨rfl, rfl, fail⟩⟩
      · rintro b ys ⟨⟨_, _, _, _, _, ts, eq, out⟩, count, tokens⟩
        cases eq
        rcases out with ⟨rfl, u, v, rfl, other⟩ | ⟨rfl, rfl, _⟩
        · exact absurd other.2.2.2.2 (fail.no_inverse _)
        · have len : ts.length = 2 := by simpa [ModInverse.offset, ModInverse.count] using count
          exact ⟨rfl, .cons (.cons trivial .nil) (len ▸ tokens_typed tokens), .cons rfl hidden_tokens⟩
  blind vs ws _ _ same := by
    unfold inverseEval
    rw [same 0 _ rfl rfl, same 1 _ rfl rfl, same 2 _ rfl rfl]

/-- Verify any product. Only the range-check pointer changes. -/
def verifyProduct (id : Nat) : Step (fun _ => verifyMul) where
  inputs := (consumeProduct id).inputs
  outputs := (consumeProduct id).outputs
  eval := (consumeProduct id).eval
  valid vs hv := by
    obtain ⟨ts, br, typed, h⟩ := (consumeProduct id).valid vs hv
    refine ⟨ts, br, typed, fun H => ⟨(h H).1, (h H).2.2, fun b ys rel => ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := (h H).2.1 _ _ _ _ _ (h H).1 (h H).2.2 rel
    exact ⟨rfl, typed, .refl⟩
  blind vs ws _ _ same := by
    have eq := same 0 _ rfl rfl
    simp only [consumeProduct, single, List.headD_eq_head?_getD, List.head?_eq_getElem?, eq]

/-- Forget that a u256 is nonzero. The limbs are unchanged. -/
def unwrapPair (pair divisor : Nat) : Rule (fun _ => passthrough) :=
  single _ [.divisor256 divisor] [wideWords pair 2] id passthrough_det fun _ h => by
    obtain ⟨_, rfl, hv⟩ := oneValid h
    exact ⟨.cons hv.1 .nil, trivial, rfl, rfl⟩

end HairyCairoSpec.Refine.TypedFlow
