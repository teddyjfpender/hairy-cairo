import HairyCairoSpec.Math.SignedMix
import HairyCairoSpec.Refine.OutcomeSteps
import HairyCairoSpec.Refine.MathSigned
import HairyCairoSpec.Sierra.Libfuncs.Bounded
import HairyCairoSpec.Sierra.Libfuncs.Index
import HairyCairoSpec.Sierra.Libfuncs.Divmod

/-! # The signed-byte integer result against actual Sierra execution

The statement relations specify the entire body. Successful paths yield one
value. Each failure wraps the very same one-cell array returned by the helper.
The proof quantifies over the starting range pointer and execution context.
-/

namespace HairyCairoSpec.Refine.TypedFlow.SignedMix

open Sierra Math.SignedMix OutcomeSteps

/-- Encode the numerical answer, preserving the free panic address. -/
def result (rc : Felt) (a b : Int) : Outcome :=
  let (steps,value) := answer a b
  let q := rc + Felt.ofNat' steps
  match value with
  | some z => .success [[q],[0,0,Felt.ofInt z]]
  | none => .failure (some q) 0

/-- Four distinct panic constants in the signed-byte program. -/
inductive Fault where
  /-- A nonnegative difference at least 64. -/
  | multiplication
  /-- The smallest representable difference. -/
  | negation
  /-- A difference below the signed minimum. -/
  | underflow
  /-- A difference above the signed maximum. -/
  | overflow

/-- Constant-bearing helper for the selected failure. -/
def Fault.entry : Fault → Nat
  | .multiplication => 135 | .negation => 139 | .underflow => 143 | .overflow => 147

/-- The immediate passed to array append. The abstract Sierra return contains
the pointers alone. No assertion about the heap follows from this immediate. -/
def Fault.code : Fault → Int
  | .multiplication => 546334545635221252674874450413121399 -- i8_mul Overflow
  | .negation => 139861643756886998522896310626597760887 -- i8_neg Underflow
  | .underflow => 139861644157973526622261446548040478583 -- i8_sub Underflow
  | .overflow => 546334547492084087938116166309670775 -- i8_sub Overflow

/-- A nullary call producing a panic tuple and its range-preserving wrapper. -/
def Panic (P : Nat → Option PStmt) (i r x y : Nat) (fault : Fault) : Prop :=
  P i = some (.call fault.entry [] [] [x]) ∧ Payload P fault.entry 159 fault.code ∧ Wrap P (i+1) x y 0 (some r)

/-- Successful one-cell tuple, selector, padding and range pointer. -/
def Finish (P : Nat → Option PStmt) (i r v x y : Nat) : Prop :=
  r ≠ v ∧ r ≠ x ∧ r ≠ y ∧
  Next P i structConstruct [v] [x] ∧ Next P (i+1) (enumInit 0 1) [x] [y] ∧
  Next P (i+2) identity [r] [r] ∧ Next P (i+3) identity [y] [y] ∧
  P (i+4) = some (.ret [r,y])

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat}

theorem Panic.family {r x y : Nat} {fault : Fault} {q : Felt} (h : Panic P i r x y fault) :
    Family P H i [(r,[q])] (.failure (some q) 0) := by
  exact terminal h.1 h.2.1 h.2.2

theorem Finish.family {r v x y : Nat} {q z : Felt} (h : Finish P i r v x y) :
    Family P H i [(v,[z]),(r,[q])] (.success [[q],[0,0,z]]) := by
  obtain ⟨rv,rx,ry,pack,init,sr,sy,ret⟩ := h
  refine step (ins := [[z]]) (ys := [[z]]) pack (by simp [Env.get,Env.find?]) trivial
    structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine step (ins := [[z]]) (ys := [[0,0,z]]) init (by simp [Env.get, Env.setAll, Env.find?_set])
    ⟨_,rfl⟩ (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine keep (v := [q]) sr ?_ ?_
  · simp [Env.get, Env.setAll, Env.find?_set, Env.find?_drop, rv,rx,ry, Env.find?]
  refine keep (v := [0,0,z]) sy ?_ ?_
  · simp [Env.get, Env.setAll, Env.find?_set, Env.find?_drop, Ne.symm ry]
  exact finish ret (by simp [Env.get, Env.find?_set, Env.find?_drop,ry])

/-- The nonnegative difference goes through wide multiplication and narrowing. -/
def Double (P : Nat → Option PStmt) : Prop :=
  Next P 6 nothing [] [] ∧ Next P 7 dropValue [12] [] ∧
  Next P 8 (felt252Const 2) [] [15] ∧ Next P 9 intWideMul [4,15] [16] ∧
  Next P 10 identity [16] [16] ∧
  P 11 = some (.invoke (fun _ => downcastBoth (-128) 128) [11,16] [(12,[17,18]),(18,[19])]) ∧
  Next P 12 nothing [] [] ∧ Finish P 13 17 18 20 21 ∧
  Next P 18 nothing [] [] ∧ Panic P 19 19 22 23 .multiplication

theorem Double.family {q w : Felt} {d : Int} (body : Double P) (lo : 0 ≤ d) (hi : d < 128) :
    Family P H 6 [(12,[w]),(11,[q]),(4,[Felt.ofInt d])]
      (if 2*d < 128 then .success [[q+2],[0,0,Felt.ofInt (2*d)]] else .failure (some (q+1)) 0) := by
  obtain ⟨entry,forget,two,mul,save,narrow,ok,ret,bad,err⟩ := body
  refine align entry (discardStep (v := [w]) forget rfl (immediateStep two ?_))
  have m := MathSigned.wide_exact (x := Felt.ofInt d) (y := Felt.ofInt 2)
  refine step (ys := [[Felt.ofInt (2*d)]]) mul rfl m.typed m.det ⟨rfl,_,_,rfl,?_⟩ rfl ?_
  · rw [asInt_ofInt (by omega) (by omega), asInt_ofInt (by decide) (by decide), Int.mul_comm]
  refine keep (v := [Felt.ofInt (2*d)]) save rfl ?_
  have twice : asInt (Felt.ofInt (2*d)) = 2*d := asInt_ofInt (by omega) (by omega)
  have pre : (downcastBoth (-128) 128).pre [[q],[Felt.ofInt (2*d)]] :=
    ⟨q,_,rfl,by unfold machineInteger; omega⟩
  split
  · refine Family.invoke (b := 0) (ys := [[q+2],[Felt.ofInt (2*d)]]) narrow rfl pre
      (downcastBoth_det _ _) ⟨q,_,rfl,.inl ⟨rfl,by omega,by omega,rfl⟩⟩ rfl rfl ?_
    exact align ok (ret.family (q := q+2) (z := Felt.ofInt (2*d)))
  · refine Family.invoke (b := 1) (ys := [[q+1]]) narrow rfl pre
      (downcastBoth_det _ _) ⟨q,_,rfl,.inr ⟨rfl,.inr (by omega),rfl⟩⟩ rfl rfl ?_
    exact align bad (err.family (q := q+1))

/-- Division operates on a nonnegative numerator. Both outputs and their casts
are checked, even though the remainder is dropped before returning. -/
def Halve (P : Nat → Option PStmt) : Prop :=
  Next P 58 nothing [] [] ∧ Next P 59 dropValue [27] [] ∧
  Next P 60 (felt252Const 2) [] [48] ∧ Next P 61 identity [48] [48] ∧
  Next P 62 (rangedDivmod 128 128) [33,34,48] [49,50,51] ∧
  Next P 63 passthrough [50] [52] ∧ Next P 64 passthrough [51] [53] ∧
  Next P 65 dropValue [53] [] ∧ Finish P 66 49 52 54 55

private theorem small {x : Int} (lo : 0 ≤ x) (hi : x < 128) :
    (Felt.ofInt x).val = x.toNat :=
  Felt.val_ofInt_of_nonneg lo (by rw [PRIME_eq]; omega)

theorem Halve.family {q : Felt} {x : Int} (body : Halve P) (lo : 0 ≤ x) (hi : x < 128) :
    Family P H 58 [(34,[Felt.ofInt x]),(33,[q]),(27,[Felt.ofInt (-1)])]
      (.success [[q+3],[0,0,Felt.ofInt (x/2)]]) := by
  obtain ⟨entry,forget,two,save,div,cq,cr,drop,ret⟩ := body
  refine align entry (discardStep (v := [Felt.ofInt (-1)]) forget rfl (immediateStep two ?_))
  refine keep (v := [Felt.ofInt 2]) save rfl ?_
  have hx := small lo hi
  have h2 : (Felt.ofInt 2).val = 2 := rfl
  have hq : (Felt.ofInt (x/2)).val = (Felt.ofInt x).val / (Felt.ofInt 2).val := by
    rw [small (by omega) (by omega),hx,h2]
    omega
  have hr : (Felt.ofInt (x%2)).val = (Felt.ofInt x).val % (Felt.ofInt 2).val := by
    rw [small (by omega) (by omega),hx,h2]
    omega
  refine step (ins := [[q],[Felt.ofInt x],[Felt.ofInt 2]])
    (ys := [[q+3],[Felt.ofInt (x/2)],[Felt.ofInt (x%2)]]) div rfl
    ⟨_,_,_,rfl,by omega,by decide,by decide⟩ (rangedDivmod_det _ _)
    ⟨rfl,_,_,_,_,_,rfl,rfl,hq,hr⟩ rfl ?_
  refine castStep (v := [Felt.ofInt (x/2)]) cq rfl ?_
  refine castStep (v := [Felt.ofInt (x%2)]) cr rfl ?_
  refine discardStep (v := [Felt.ofInt (x%2)]) drop rfl ?_
  exact ret.family (q := q+3) (z := Felt.ofInt (x/2))

/-- The minimum fails before the negation. All other negative differences
multiply by minus one in the field, yielding positive integers below 128.
The negative branch at 39 cannot run on any input in the admitted domain. -/
def Negate (P : Nat → Option PStmt) : Prop :=
  Next P 24 nothing [] [] ∧ Next P 25 dropValue [14] [] ∧
  P 26 = some (.invoke (fun _ => boundedTrim (-128)) [4] [(27,[]),(33,[24])]) ∧
  Next P 27 nothing [] [] ∧ Panic P 28 13 25 26 .negation ∧ Next P 33 nothing [] [] ∧
  Next P 34 (felt252Const (-1)) [] [27] ∧ Next P 35 duplicate [27] [27,28] ∧
  Next P 36 (felt252BinOp (· * ·)) [24,28] [29] ∧ Next P 37 passthrough [29] [30] ∧
  Next P 38 identity [30] [30] ∧
  P 39 = some (.invoke (fun _ => constrainInt 0) [13,30] [(40,[31,32]),(58,[33,34])]) ∧
  Halve P

theorem Negate.family {q w : Felt} {d : Int} (body : Negate P) (lo : -128 ≤ d) (hi : d < 0) :
    Family P H 24 [(14,[w]),(13,[q]),(4,[Felt.ofInt d])]
      (if d = -128 then .failure (some q) 0 else .success [[q+4],[0,0,Felt.ofInt ((-d)/2)]]) := by
  obtain ⟨entry,forget,trim,bad,err,ok,minusOne,dup,mul,coerce,save,sign,halve⟩ := body
  refine align entry (discardStep (v := [w]) forget rfl ?_)
  have pre : (boundedTrim (-128)).pre [[Felt.ofInt d]] := ⟨_,rfl⟩
  split
  · rename_i h
    refine Family.invoke (b := 0) (ys := []) trim rfl pre (boundedTrim_det _)
      ⟨_,rfl,.inl ⟨rfl,congrArg _ h,rfl⟩⟩ rfl rfl ?_
    exact align bad (err.family (q := q))
  rename_i h
  have hd : asInt (Felt.ofInt d) = d := asInt_ofInt (by omega) (by omega)
  have ne : Felt.ofInt d ≠ Felt.ofInt (-128) := by
    intro eq
    rw [eq,asInt_ofInt (by decide) (by decide)] at hd
    exact h hd.symm
  refine Family.invoke (b := 1) (ys := [[Felt.ofInt d]]) trim rfl pre (boundedTrim_det _)
    ⟨_,rfl,.inr ⟨rfl,ne,rfl⟩⟩ rfl rfl ?_
  refine align ok (immediateStep minusOne (copyStep (v := [Felt.ofInt (-1)]) dup rfl ?_))
  refine step (ins := [[Felt.ofInt d],[Felt.ofInt (-1)]]) (ys := [[Felt.ofInt (-d)]])
    mul rfl ⟨_,_,rfl⟩ (felt252BinOp_det _) ⟨rfl,_,_,rfl,?_⟩ rfl ?_
  · dsimp only
    rw [asInt_mul,hd,asInt_ofInt (by decide) (by decide),Int.mul_neg_one]
  refine castStep (v := [Felt.ofInt (-d)]) coerce rfl ?_
  refine keep (v := [Felt.ofInt (-d)]) save rfl ?_
  have hn : asInt (Felt.ofInt (-d)) = -d := asInt_ofInt (by omega) (by omega)
  have pos : 0 < asInt (Felt.ofInt (-d)) := by omega
  refine Family.invoke (b := 1) (vals := [[q],[Felt.ofInt (-d)]]) (ys := [[q+1],[Felt.ofInt (-d)]])
    sign rfl ⟨_,_,rfl,by unfold machineInteger; omega⟩ (constrainInt_det _)
    ⟨_,_,rfl,rfl,.inr ⟨rfl,Int.le_of_lt pos⟩⟩ rfl rfl ?_
  have done := halve.family (H := H) (q := q+1) (x := -d) (by omega) (by omega)
  rw [Felt.add_assoc'] at done
  exact done

/-- The signed comparison is a subtraction with an unsigned output which
the program discards. The branch alone determines the remaining calculation. -/
def Compare (P : Nat → Option PStmt) : Prop :=
  Next P 1 nothing [] [] ∧ Next P 2 (felt252Const 0) [] [9] ∧
  Next P 3 duplicate [4] [4,10] ∧ Next P 4 identity [9] [9] ∧
  P 5 = some (.invoke (fun _ => intDiff 256) [3,10,9] [(6,[11,12]),(24,[13,14])]) ∧
  Double P ∧ Negate P

theorem Compare.family {rc : Felt} {a b : Int} (body : Compare P) (ok : Byte (a-b)) :
    Family P H 1 [(4,[Felt.ofInt (a-b)]),(3,[rc+2])] (result rc a b) := by
  obtain ⟨entry,zero,dup,save,cmp,dbl,neg⟩ := body
  obtain ⟨lo,hi⟩ := ok
  refine align entry (immediateStep zero (copyStep (v := [Felt.ofInt (a-b)]) dup rfl ?_))
  refine keep (v := [Felt.ofInt 0]) save rfl ?_
  have hd : asInt (Felt.ofInt (a-b)) = a-b := asInt_ofInt (by omega) (by omega)
  have hz : asInt (Felt.ofInt 0) = 0 := rfl
  have pre : (intDiff 256).pre [[rc+2],[Felt.ofInt (a-b)],[Felt.ofInt 0]] :=
    ⟨_,_,_,rfl,by unfold Near; omega⟩
  have within : ¬ (a-b < -128 ∨ 128 ≤ a-b) := by omega
  by_cases lt : a-b < 0
  · refine Family.invoke (b := 1) (ys := [[rc+2+1],[Felt.ofInt (a-b+256)]])
      cmp rfl pre (intDiff_det _) ⟨_,_,_,rfl,.inr ⟨rfl,by omega,?_⟩⟩ rfl rfl ?_
    · rw [hd,hz,Int.sub_zero]; rfl
    have done := neg.family (H := H) (q := rc+2+1) (w := Felt.ofInt (a-b+256)) lo lt
    simp only [result,answer,within,lt,↓reduceIte,Felt.add_assoc']
    by_cases e : a-b = -128 <;> simp only [e,↓reduceIte,Felt.add_assoc'] at done ⊢ <;> exact done
  · refine Family.invoke (b := 0) (ys := [[rc+2+1],[Felt.ofInt (a-b)]])
      cmp rfl pre (intDiff_det _) ⟨_,_,_,rfl,.inl ⟨rfl,by omega,?_⟩⟩ rfl rfl ?_
    · rw [hd,hz,Int.sub_zero]
    have done := dbl.family (H := H) (q := rc+2+1) (w := Felt.ofInt (a-b)) (by omega) hi
    simp only [result,answer,within,lt,↓reduceIte,Felt.add_assoc']
    by_cases e : 2*(a-b) < 128 <;> simp only [e,↓reduceIte,Felt.add_assoc'] at done ⊢ <;> exact done

/-- This path is unreachable after the necessarily positive negation. Retain
its exact statements as well as the generic all-branches typing obligation. -/
def NegativeQuotient (P : Nat → Option PStmt) : Prop :=
  Next P 40 nothing [] [] ∧ Next P 41 duplicate [27] [27,35] ∧
  Next P 42 (felt252BinOp (· * ·)) [32,35] [36] ∧
  Next P 43 (felt252Const 2) [] [37] ∧ Next P 44 identity [36] [36] ∧
  Next P 45 identity [37] [37] ∧ Next P 46 (rangedDivmod 129 128) [31,36,37] [38,39,40] ∧
  Next P 47 duplicate [27] [27,41] ∧ Next P 48 (felt252BinOp (· * ·)) [39,41] [42] ∧
  Next P 49 passthrough [42] [43] ∧ Next P 50 (felt252BinOp (· * ·)) [40,27] [44] ∧
  Next P 51 passthrough [44] [45] ∧ Next P 52 dropValue [45] [] ∧ Finish P 53 38 43 46 47

/-- All 85 statements of the arithmetic function and every called helper. -/
def Body (P : Nat → Option PStmt) : Prop :=
  P 0 = some (.invoke (fun _ => signedOverflow true 128) [0,1,2]
    [(1,[3,4]),(71,[5,6]),(78,[7,8])]) ∧
  Compare P ∧ NegativeQuotient P ∧
  Next P 71 nothing [] [] ∧ Next P 72 dropValue [6] [] ∧ Panic P 73 5 56 57 .underflow ∧
  Next P 78 nothing [] [] ∧ Next P 79 dropValue [8] [] ∧ Panic P 80 7 58 59 .overflow

/-- Flatten neither the typed inputs nor their exact arity. -/
def inputs (rc : Felt) (a b : Int) : List Value := [[rc],[Felt.ofInt a],[Felt.ofInt b]]

/-- Integer arithmetic determines all Sierra returns, for every pair and range
base. Every rendering is attainable and no execution encounters a bad input. -/
theorem Body.family {rc : Felt} {a b : Int} (body : Body P) (ha : Byte a) (hb : Byte b) :
    Family P H 0 (Env.ofList [0,1,2] (inputs rc a b)) (result rc a b) := by
  obtain ⟨subtract,cmp,_,low,forgetLow,under,high,forgetHigh,over⟩ := body
  have ea : asInt (Felt.ofInt a) = a := asInt_ofInt (by omega) (by omega)
  have eb : asInt (Felt.ofInt b) = b := asInt_ofInt (by omega) (by omega)
  have pre : (signedOverflow true 128).pre (inputs rc a b) :=
    ⟨rc,_,_,rfl,by rw [ea]; exact ha.1,by rw [ea]; exact ha.2,by rw [eb]; exact hb⟩
  have det := signedOverflow_det true 128 (by decide)
  have sub : signedOp true (Felt.ofInt a) (Felt.ofInt b) = a-b := by
    simp [signedOp,ea,eb]
  by_cases outside : a-b < -128 ∨ 128 ≤ a-b
  · simp only [result,answer,outside,↓reduceIte]
    rcases outside with lt | ge
    · refine Family.invoke (b := 1) (ys := [[rc+1],[Felt.ofInt (a-b+256)]])
        subtract rfl pre det ⟨_,_,_,rfl,.inr (.inl ⟨rfl,by rw [sub]; exact lt,?_⟩)⟩ rfl rfl ?_
      · rw [sub]; rfl
      exact align low (discardStep (v := [Felt.ofInt (a-b+256)]) forgetLow rfl (under.family (q := rc+1)))
    · refine Family.invoke (b := 2) (ys := [[rc+1],[Felt.ofInt (a-b-256)]])
        subtract rfl pre det ⟨_,_,_,rfl,.inr (.inr ⟨rfl,by rw [sub]; exact ge,?_⟩)⟩ rfl rfl ?_
      · rw [sub]; rfl
      exact align high (discardStep (v := [Felt.ofInt (a-b-256)]) forgetHigh rfl (over.family (q := rc+1)))
  have inside : Byte (a-b) := by omega
  refine Family.invoke (b := 0) (ys := [[rc+2],[Felt.ofInt (a-b)]]) subtract rfl pre det
    ⟨_,_,_,rfl,.inl ⟨rfl,by rw [sub]; exact inside.1,by rw [sub]; exact inside.2,?_⟩⟩ rfl rfl ?_
  · rw [sub]; rfl
  exact cmp.family inside

/-- The input signature contains two signed bytes and an unrestricted range base. -/
def domain : List Ty := [scalar .rc,scalar (.signed 8),scalar (.signed 8)]

/-- The postcondition retains the nominal enum and tuple identifiers. -/
def goal (id tuple : Nat) := Post.result id (.mk (some tuple) [.signed 8]) true

private theorem byte_ok {x : Int} (h : Byte x) : (Cell.signed 8).ok (Felt.ofInt x) :=
  (signed_iff (by decide) _).mpr ⟨x,h.1,h.2,rfl⟩

theorem domain_exact {vs : List Value} :
    Typed domain vs ↔ ∃ rc a b, Byte a ∧ Byte b ∧ vs = inputs rc a b := by
  constructor
  · intro h
    obtain ⟨q,_,rfl,_,h⟩ := takeCell h
    obtain ⟨x,_,rfl,hx,h⟩ := takeCell h
    obtain ⟨y,_,rfl,hy,h⟩ := takeCell h
    cases h
    obtain ⟨a,lo,hi,rfl⟩ := (signed_iff (by decide) _).mp hx
    obtain ⟨b,lo',hi',rfl⟩ := (signed_iff (by decide) _).mp hy
    exact ⟨q,a,b,⟨lo,hi⟩,⟨lo',hi'⟩,rfl⟩
  · rintro ⟨q,a,b,ha,hb,rfl⟩
    exact .cons (.cons trivial .nil)
      (.cons (.cons (byte_ok ha) .nil) (.cons (.cons (byte_ok hb) .nil) .nil))

theorem result_admitted (id tuple : Nat) (rc : Felt) (a b : Int) :
    (goal id tuple).Admit (result rc a b) := by
  unfold result
  cases eq : answer a b with
  | mk steps value =>
    cases value with
    | none => exact ⟨rfl,rfl⟩
    | some z =>
      have hz := success_bounds (a := a) (b := b) (z := z) (by rw [eq])
      have valid : Byte z := by omega
      exact .cons (.cons trivial .nil)
        (.cons (.cons rfl (.cons rfl (.cons (byte_ok valid) .nil))) .nil)

theorem rendered_size (rc ptr : Felt) (a b : Int) :
    ((result rc a b).render ptr).flatten.length = 4 := by
  simp only [result]
  split <;> rfl

/-- Exhaustion by two indices with 256 possible values each. -/
theorem domain_enumeration {vs : List Value} :
    Typed domain vs ↔ ∃ rc i j, vs = inputs rc (operand i) (operand j) := by
  rw [domain_exact]
  constructor
  · rintro ⟨q,a,b,ha,hb,rfl⟩
    obtain ⟨i,rfl,_⟩ := (operand_exact a).mp ha
    obtain ⟨j,rfl,_⟩ := (operand_exact b).mp hb
    exact ⟨q,i,j,rfl⟩
  · rintro ⟨q,i,j,rfl⟩
    exact ⟨q,_,_,operand_range i,operand_range j,rfl⟩

/-- Distinct integer pairs cannot collapse under field encoding. -/
theorem inputs_injective {r s : Felt} {i j k l : Fin 256}
    (h : inputs r (operand i) (operand j) = inputs s (operand k) (operand l)) :
    r = s ∧ i = k ∧ j = l := by
  simp only [inputs,List.cons.injEq,and_true] at h
  have round (x : Fin 256) : asInt (Felt.ofInt (operand x)) = operand x :=
    signed_roundtrip (bits := 8) (by decide) (operand_range x).1 (operand_range x).2
  refine ⟨h.1,operand_injective ?_,operand_injective ?_⟩
  · simpa only [round] using congrArg asInt h.2.1
  · simpa only [round] using congrArg asInt h.2.2

end HairyCairoSpec.Refine.TypedFlow.SignedMix
