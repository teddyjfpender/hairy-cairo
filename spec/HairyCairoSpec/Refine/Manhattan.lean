import HairyCairoSpec.Math.Manhattan
import HairyCairoSpec.Refine.OutcomeSteps
import HairyCairoSpec.Sierra.Libfuncs.Bounded
import HairyCairoSpec.Sierra.Libfuncs.Index
import HairyCairoSpec.Sierra.Libfuncs.Uint

/-! # An exact unsigned Manhattan distance or a signed negation panic

Read the original signed coordinates as mathematical integers. Each signed
comparison, trim, negation and downcast below determines its only possible
continuation. Successful operands make the final overflow unreachable.
-/

namespace HairyCairoSpec.Refine.TypedFlow.Manhattan

open Sierra Math.Manhattan OutcomeSteps

/-- A range pointer and one Point containing both coordinates in order. -/
def inputs (rc : Felt) (x y : Int) : List Value := [[rc],[Felt.ofInt x,Felt.ofInt y]]

/-- Zero selects both the outer success and the inner Some. Failure retains
only the two pointers of an arbitrary one-cell panic array. -/
def result (rc : Felt) (x y : Int) : Outcome :=
  let (steps,value) := answer x y
  let q := rc + Felt.ofNat' steps
  match value with
  | some n => .success [[q],[0,0,Felt.ofNat' n]]
  | none => .failure (some q) 0

/-- Named point, carrying exactly two signed 64-bit coordinates. -/
def domain (point : Nat) : List Ty :=
  [scalar .rc,.mk (some point) [.signed 64,.signed 64]]

/-- Named outer result and one tuple containing an option of an unsigned word. -/
def goal (id tuple : Nat) := Post.result id (.mk (some tuple) [.bit,.word 64]) true

private theorem coordinate_ok {x : Int} (h : Coordinate x) : (Cell.signed 64).ok (Felt.ofInt x) :=
  (signed_iff (by decide) _).mpr ⟨x,h.1,h.2,rfl⟩

theorem domain_exact {point : Nat} {vs : List Value} :
    Typed (domain point) vs ↔ ∃ q x y, Coordinate x ∧ Coordinate y ∧ vs = inputs q x y := by
  constructor
  · intro h
    obtain ⟨q,_,rfl,_,pt⟩ := takeCell h
    obtain ⟨_,rfl,coords⟩ := one pt
    cases coords with | cons a tail =>
    cases tail with | cons b last =>
    cases last
    obtain ⟨x,lo,hi,rfl⟩ := (signed_iff (by decide) _).mp a
    obtain ⟨y,l,r,rfl⟩ := (signed_iff (by decide) _).mp b
    exact ⟨q,x,y,⟨lo,hi⟩,⟨l,r⟩,rfl⟩
  · rintro ⟨q,x,y,hx,hy,rfl⟩
    exact .cons (.cons trivial .nil)
      (.cons (.cons (coordinate_ok hx) (.cons (coordinate_ok hy) .nil)) .nil)

private theorem word {n : Nat} (h : n < 2^64) : (Felt.ofNat' n).val = n := by
  rw [Felt.val_ofNat',Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]

theorem result_admitted {x y : Int} (id tuple : Nat) (q : Felt)
    (hx : Coordinate x) (hy : Coordinate y) : (goal id tuple).Admit (result q x y) := by
  unfold result
  cases eq : answer x y with
  | mk steps value =>
    cases value with
    | none => exact ⟨rfl,rfl⟩
    | some z =>
      obtain ⟨a,b,_,rfl⟩ := (Math.Manhattan.success_iff _ _ _ _).mp eq
      have bound : x.natAbs + y.natAbs < 2^64 := by
        have := distance_bound hx hy a b
        omega
      have valid : (Cell.word 64).ok (Felt.ofNat' (x.natAbs+y.natAbs)) := by
        change (Felt.ofNat' _).val < _
        rwa [word bound]
      exact .cons (.cons trivial .nil)
        (.cons (.cons rfl (.cons (.inl rfl) (.cons valid .nil))) .nil)

theorem rendered_size (q ptr : Felt) (x y : Int) :
    ((result q x y).render ptr).flatten.length = 4 := by
  simp only [result]
  split <;> rfl

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
  {q : Felt} {x y : Int} {out : Outcome}

/-- Both coordinates fail at the same checked negation helper. -/
def Minimum (P : Nat → Option PStmt) :=
  P 55 = some (.call 157 [] [] [36]) ∧ Payload P 157 165 35801698773482960813348621808902645510007 ∧
  Wrap P 56 36 37 0 (some 18)

theorem Minimum.family (h : Minimum P) :
    Family P H 55 [(18,[q])] (.failure (some q) 0) :=
  terminal h.1 h.2.1 h.2.2

/-- Unsigned addition and both success constructors. -/
def Sum (P : Nat → Option PStmt) :=
  P 69 = some (.invoke (fun _ => uintOverflowingAdd (2^64)) [33,15,34] [(70,[44,45]),(77,[46,47])]) ∧
  Next P 70 nothing [] [] ∧ Next P 71 (enumInit 0 0) [45] [48] ∧
  Next P 72 structConstruct [48] [49] ∧ Next P 73 (enumInit 0 0) [49] [50] ∧
  Next P 74 identity [44] [44] ∧ Next P 75 identity [50] [50] ∧ P 76 = some (.ret [44,50])

theorem Sum.family {a b : Nat} (body : Sum P) (ha : a < 2^63) (hb : b < 2^63) :
    Family P H 69 [(34,[Felt.ofNat' b]),(33,[q]),(15,[Felt.ofNat' a])]
      (.success [[q+1],[0,0,Felt.ofNat' (a+b)]]) := by
  obtain ⟨add,entry,inner,pack,outer,sr,sv,ret⟩ := body
  have ea := word (n := a) (by omega)
  have eb := word (n := b) (by omega)
  have ez := word (n := a+b) (by omega)
  refine Family.invoke (b := 0) (vals := [[q],[Felt.ofNat' a],[Felt.ofNat' b]])
    (ys := [[q+1],[Felt.ofNat' (a+b)]]) add rfl ⟨_,_,_,rfl,by omega,by omega⟩
    (uintOverflowingAdd_det _) ⟨_,_,_,_,rfl,rfl,.inl ⟨rfl,by omega,by omega⟩⟩ rfl rfl ?_
  refine align entry ?_
  let z := Felt.ofNat' (a+b)
  refine step (ins := [[z]]) (ys := [[0,z]]) inner rfl ⟨_,rfl⟩
    (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine step (ins := [[0,z]]) (ys := [[0,z]]) pack rfl trivial structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine step (ins := [[0,z]]) (ys := [[0,0,z]]) outer rfl ⟨_,rfl⟩
    (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  exact keep (v := [q+1]) sr rfl (keep (v := [0,0,z]) sv rfl (finish ret rfl))

/-- Signed comparison with zero. The wrapped difference is discarded on
both paths, so each continuation must handle its actual output. -/
private theorem signStep {args : List Nat} {r v j s w : Nat}
    (src : P i = some (.invoke (fun _ => intDiff (2^64)) args [(i+1,[r,v]),(j,[s,w])]))
    (hv : V.get args = some [[q],[Felt.ofInt x],[Felt.ofInt 0]]) (hx : Coordinate x)
    (nonnegative : 0 ≤ x → ∀ z, Family P H (i+1) ((V.drop args).setAll [r,v] [[q+1],[z]]) out)
    (negative : x < 0 → ∀ z, Family P H j ((V.drop args).setAll [s,w] [[q+1],[z]]) out) :
    Family P H i V out := by
  have e : asInt (Felt.ofInt x) = x := asInt_ofInt (by omega) (by omega)
  have z : asInt (Felt.ofInt 0) = 0 := rfl
  have pre : (intDiff (2^64)).pre [[q],[Felt.ofInt x],[Felt.ofInt 0]] :=
    ⟨_,_,_,rfl,by unfold Near; omega⟩
  by_cases lt : x < 0
  · exact Family.invoke (b := 1) src hv pre (intDiff_det _)
      ⟨_,_,_,rfl,.inr ⟨rfl,by omega,rfl⟩⟩ rfl rfl (negative lt _)
  · exact Family.invoke (b := 0) src hv pre (intDiff_det _)
      ⟨_,_,_,rfl,.inl ⟨rfl,by omega,rfl⟩⟩ rfl rfl (nonnegative (by omega) _)

/-- Exactly one value must fail before multiplication by minus one. -/
private theorem trimStep {a j b : Nat}
    (src : P i = some (.invoke (fun _ => boundedTrim (-(2^63))) [a] [(i+1,[]),(j,[b])]))
    (hv : V.get [a] = some [[Felt.ofInt x]]) (hx : Coordinate x)
    (minimum : x = -(2^63) → Family P H (i+1) (V.drop [a]) out)
    (rest : x ≠ -(2^63) → Family P H j ((V.drop [a]).set b [Felt.ofInt x]) out) :
    Family P H i V out := by
  have pre : (boundedTrim (-(2^63))).pre [[Felt.ofInt x]] := ⟨_,rfl⟩
  by_cases eq : x = -(2^63)
  · exact Family.invoke (b := 0) (ys := []) src hv pre (boundedTrim_det _)
      ⟨_,rfl,.inl ⟨rfl,congrArg _ eq,rfl⟩⟩ rfl rfl (minimum eq)
  · have ne : Felt.ofInt x ≠ Felt.ofInt (-(2^63)) := by
      intro same
      have ex : asInt (Felt.ofInt x) = x := asInt_ofInt (by omega) (by omega)
      rw [same,asInt_ofInt (by decide) (by decide)] at ex
      exact eq ex.symm
    exact Family.invoke (b := 1) (ys := [[Felt.ofInt x]]) src hv pre (boundedTrim_det _)
      ⟨_,rfl,.inr ⟨rfl,ne,rfl⟩⟩ rfl rfl (rest eq)

/-- The bounded product is ordinary integer negation under the field embedding. -/
private theorem negateStep {a b c : Nat}
    (src : Next P i (felt252BinOp (· * ·)) [a,b] [c])
    (hv : V.get [a,b] = some [[Felt.ofInt x],[Felt.ofInt (-1)]]) (hx : Coordinate x)
    (tail : Family P H (i+1) ((V.drop [a,b]).set c [Felt.ofInt (-x)]) out) :
    Family P H i V out := by
  refine step (ys := [[Felt.ofInt (-x)]]) src hv ⟨_,_,rfl⟩
    (felt252BinOp_det _) ⟨rfl,_,_,rfl,?_⟩ rfl tail
  dsimp only
  rw [asInt_mul,asInt_ofInt (by omega) (by omega),asInt_ofInt (by decide) (by decide),Int.mul_neg_one]

/-- A successfully computed magnitude cannot take the None branch. -/
private theorem wordStep {args : List Nat} {r v j s n : Nat}
    (src : P i = some (.invoke (fun _ => downcastNonnegative (2^64)) args [(i+1,[r,v]),(j,[s])]))
    (hv : V.get args = some [[q],[Felt.ofInt x]]) (eq : x = n) (small : n < 2^63)
    (tail : Family P H (i+1) ((V.drop args).setAll [r,v] [[q+1],[Felt.ofNat' n]]) out) :
    Family P H i V out := by
  have e : asInt (Felt.ofInt x) = x := asInt_ofInt (by omega) (by omega)
  refine Family.invoke (b := 0) src hv ⟨_,_,rfl,by unfold machineInteger; omega,by omega⟩
    (downcastNonnegative_det _) ⟨_,_,rfl,.inl ⟨rfl,by omega,by omega,?_⟩⟩ rfl rfl tail
  rw [eq,Felt.ofInt_natCast]

/-- Calculate the second absolute value while retaining the first one. -/
def Second (P : Nat → Option PStmt) : Prop :=
  Next P 35 duplicate [3] [3,25] ∧ Next P 36 identity [4] [4] ∧
  P 37 = some (.invoke (fun _ => intDiff (2^64)) [14,25,4] [(38,[26,27]),(49,[28,29])]) ∧
  Next P 38 nothing [] [] ∧ Next P 39 dropValue [27] [] ∧
  P 40 = some (.invoke (fun _ => downcastNonnegative (2^64)) [26,3] [(41,[30,31]),(45,[32])]) ∧
  Next P 41 nothing [] [] ∧ Next P 42 identity [30] [33] ∧ Next P 43 identity [31] [34] ∧
  P 44 = some (.invoke (fun _ => nothing) [] [(69,[])]) ∧
  Next P 49 nothing [] [] ∧ Next P 50 dropValue [29] [] ∧
  P 51 = some (.invoke (fun _ => boundedTrim (-(2^63))) [3] [(52,[]),(60,[35])]) ∧
  Next P 52 nothing [] [] ∧ Next P 53 dropValue [15] [] ∧ Next P 54 identity [28] [18] ∧
  Next P 60 nothing [] [] ∧ Next P 61 (felt252Const (-1)) [] [38] ∧
  Next P 62 (felt252BinOp (· * ·)) [35,38] [39] ∧ Next P 63 passthrough [39] [40] ∧
  Next P 64 identity [40] [40] ∧
  P 65 = some (.invoke (fun _ => downcastNonnegative (2^64)) [28,40] [(66,[41,42]),(84,[43])]) ∧
  Next P 66 nothing [] [] ∧ Next P 67 identity [41] [33] ∧ Next P 68 identity [42] [34] ∧ Sum P

theorem Second.family {a : Nat} (body : Second P) (panic : Minimum P) (ha : a < 2^63) (hy : Coordinate y) :
    Family P H 35 [(15,[Felt.ofNat' a]),(14,[q]),(4,[Felt.ofInt 0]),(3,[Felt.ofInt y])]
      (if y = -(2^63) then .failure (some (q+1)) 0
       else .success [[q+3],[0,0,Felt.ofNat' (a+y.natAbs)]]) := by
  obtain ⟨dup,store,cmp,pos,dp,up,pass,rp,wp,go,neg,dn,trim,bad,drop,save,ok,
    one,mul,cast,st,un,good,rn,wn,sum⟩ := body
  have last (ne : y ≠ -(2^63)) : Family P H 69
      [(34,[Felt.ofNat' y.natAbs]),(33,[q+1+1]),(15,[Felt.ofNat' a])]
      (if y = -(2^63) then .failure (some (q+1)) 0
       else .success [[q+3],[0,0,Felt.ofNat' (a+y.natAbs)]]) := by
    have done := sum.family (H := H) (q := q+1+1) ha (magnitude_bound hy ne)
    rw [ite_eq_right ne]
    simp only [Felt.add_assoc'] at done ⊢
    exact done
  refine copyStep (v := [Felt.ofInt y]) dup rfl (keep (v := [Felt.ofInt 0]) store rfl ?_)
  refine signStep (q := q) cmp rfl hy ?_ ?_
  · intro ge w
    have ne : y ≠ -(2^63) := by omega
    change Family P H 38 [(27,[w]),(26,[q+1]),(3,[Felt.ofInt y]),(15,[Felt.ofNat' a])] _
    refine align pos (discardStep (v := [w]) dp rfl ?_)
    refine wordStep (q := q+1) (x := y) up rfl (by omega) (magnitude_bound hy ne) ?_
    exact align pass (keep (v := [q+1+1]) rp rfl
      (keep (v := [Felt.ofNat' y.natAbs]) wp rfl (jump go (last ne))))
  · intro lt w
    change Family P H 49 [(29,[w]),(28,[q+1]),(3,[Felt.ofInt y]),(15,[Felt.ofNat' a])] _
    refine align neg (discardStep (v := [w]) dn rfl ?_)
    refine trimStep trim rfl hy ?_ ?_
    · intro eq
      rw [ite_eq_left eq]
      exact align bad (discardStep (v := [Felt.ofNat' a]) drop rfl
        (keep (v := [q+1]) save rfl (panic.family (q := q+1))))
    · intro ne
      change Family P H 60 [(35,[Felt.ofInt y]),(28,[q+1]),(15,[Felt.ofNat' a])] _
      refine align ok (immediateStep one (negateStep mul rfl hy ?_))
      refine castStep (v := [Felt.ofInt (-y)]) cast rfl (keep (v := [Felt.ofInt (-y)]) st rfl ?_)
      refine wordStep (q := q+1) (x := -y) un rfl (by omega) (magnitude_bound hy ne) ?_
      exact align good (keep (v := [q+1+1]) rn rfl (keep (v := [Felt.ofNat' y.natAbs]) wn rfl (last ne)))

/-- Unpack Point in declaration order and calculate the first magnitude. -/
def First (P : Nat → Option PStmt) : Prop :=
  Next P 0 (structDeconstruct [1,1]) [1] [2,3] ∧ Next P 1 (felt252Const 0) [] [4] ∧
  Next P 2 duplicate [2] [2,5] ∧ Next P 3 duplicate [4] [4,6] ∧ Next P 4 identity [6] [6] ∧
  P 5 = some (.invoke (fun _ => intDiff (2^64)) [0,5,6] [(6,[7,8]),(18,[9,10])]) ∧
  Next P 6 nothing [] [] ∧ Next P 7 dropValue [8] [] ∧
  P 8 = some (.invoke (fun _ => downcastNonnegative (2^64)) [7,2] [(9,[11,12]),(13,[13])]) ∧
  Next P 9 nothing [] [] ∧ Next P 10 identity [11] [14] ∧ Next P 11 identity [12] [15] ∧
  P 12 = some (.invoke (fun _ => nothing) [] [(35,[])]) ∧
  Next P 18 nothing [] [] ∧ Next P 19 dropValue [10] [] ∧
  P 20 = some (.invoke (fun _ => boundedTrim (-(2^63))) [2] [(21,[]),(26,[17])]) ∧
  Next P 21 nothing [] [] ∧ Next P 22 dropValue [4] [] ∧ Next P 23 dropValue [3] [] ∧
  Next P 24 identity [9] [18] ∧ P 25 = some (.invoke (fun _ => nothing) [] [(55,[])]) ∧
  Next P 26 nothing [] [] ∧ Next P 27 (felt252Const (-1)) [] [19] ∧
  Next P 28 (felt252BinOp (· * ·)) [17,19] [20] ∧ Next P 29 passthrough [20] [21] ∧
  Next P 30 identity [21] [21] ∧
  P 31 = some (.invoke (fun _ => downcastNonnegative (2^64)) [9,21] [(32,[22,23]),(88,[24])]) ∧
  Next P 32 nothing [] [] ∧ Next P 33 identity [22] [14] ∧ Next P 34 identity [23] [15]

private theorem afterFirst (second : Second P) (panic : Minimum P) (hx : Coordinate x) (hy : Coordinate y)
    (ne : x ≠ -(2^63)) :
    Family P H 35 [(15,[Felt.ofNat' x.natAbs]),(14,[q+1+1]),(4,[Felt.ofInt 0]),(3,[Felt.ofInt y])]
      (result q x y) := by
  have done := second.family (H := H) (q := q+1+1) panic (magnitude_bound hx ne) hy
  simp only [result,answer,ne,↓reduceIte,Felt.add_assoc']
  by_cases ey : y = -(2^63) <;>
    simp only [ey,↓reduceIte,Felt.add_assoc'] at done ⊢ <;> exact done

theorem First.family (first : First P) (second : Second P) (panic : Minimum P)
    (hx : Coordinate x) (hy : Coordinate y) :
    Family P H 0 (Env.ofList [0,1] (inputs q x y)) (result q x y) := by
  obtain ⟨unpack,zero,dup,copy,store,cmp,pos,dp,up,pass,rp,wp,go,neg,dn,trim,bad,
    dz,dy,save,fail,ok,one,mul,cast,st,un,good,rn,wn⟩ := first
  refine step (ins := [[Felt.ofInt x,Felt.ofInt y]]) (ys := [[Felt.ofInt x],[Felt.ofInt y]])
    unpack rfl ⟨_,rfl,rfl⟩ (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine immediateStep zero (copyStep (v := [Felt.ofInt x]) dup rfl ?_)
  refine copyStep (v := [Felt.ofInt 0]) copy rfl (keep (v := [Felt.ofInt 0]) store rfl ?_)
  refine signStep (q := q) cmp rfl hx ?_ ?_
  · intro ge w
    change Family P H 6 [(8,[w]),(7,[q+1]),(4,[Felt.ofInt 0]),(2,[Felt.ofInt x]),(3,[Felt.ofInt y])] _
    have ne : x ≠ -(2^63) := by omega
    refine align pos (discardStep (v := [w]) dp rfl ?_)
    refine wordStep (q := q+1) (x := x) up rfl (by omega) (magnitude_bound hx ne) ?_
    exact align pass (keep (v := [q+1+1]) rp rfl
      (keep (v := [Felt.ofNat' x.natAbs]) wp rfl (jump go (afterFirst second panic hx hy ne))))
  · intro lt w
    change Family P H 18 [(10,[w]),(9,[q+1]),(4,[Felt.ofInt 0]),(2,[Felt.ofInt x]),(3,[Felt.ofInt y])] _
    refine align neg (discardStep (v := [w]) dn rfl ?_)
    refine trimStep trim rfl hx ?_ ?_
    · intro eq
      simp only [result,answer,eq,↓reduceIte]
      refine align bad (discardStep (v := [Felt.ofInt 0]) dz rfl ?_)
      exact discardStep (v := [Felt.ofInt y]) dy rfl
        (keep (v := [q+1]) save rfl (jump fail (panic.family (q := q+1))))
    · intro ne
      change Family P H 26 [(17,[Felt.ofInt x]),(9,[q+1]),(4,[Felt.ofInt 0]),(3,[Felt.ofInt y])] _
      refine align ok (immediateStep one (negateStep mul rfl hx ?_))
      refine castStep (v := [Felt.ofInt (-x)]) cast rfl (keep (v := [Felt.ofInt (-x)]) st rfl ?_)
      refine wordStep (q := q+1) (x := -x) un rfl (by omega) (magnitude_bound hx ne) ?_
      exact align good (keep (v := [q+1+1]) rn rfl
        (keep (v := [Felt.ofNat' x.natAbs]) wn rfl (afterFirst second panic hx hy ne)))

/-- Conversion failure would return None, and overflow would panic. Keep
these branches in the source evidence even though no valid point takes them. -/
def Unreachable (P : Nat → Option PStmt) : Prop :=
  Next P 13 nothing [] [] ∧ Next P 14 dropValue [4] [] ∧ Next P 15 dropValue [3] [] ∧
  Next P 16 identity [13] [16] ∧ P 17 = some (.invoke (fun _ => nothing) [] [(92,[])]) ∧
  Next P 45 nothing [] [] ∧ Next P 46 dropValue [15] [] ∧ Next P 47 identity [32] [16] ∧
  P 48 = some (.invoke (fun _ => nothing) [] [(92,[])]) ∧
  Next P 77 nothing [] [] ∧ Next P 78 dropValue [47] [] ∧
  P 79 = some (.call 161 [] [] [51]) ∧ Payload P 161 165 155801121779312277930962096923588980599 ∧
  Wrap P 80 51 52 0 (some 46) ∧
  Next P 84 nothing [] [] ∧ Next P 85 dropValue [15] [] ∧ Next P 86 identity [43] [16] ∧
  P 87 = some (.invoke (fun _ => nothing) [] [(92,[])]) ∧
  Next P 88 nothing [] [] ∧ Next P 89 dropValue [4] [] ∧ Next P 90 dropValue [3] [] ∧
  Next P 91 identity [24] [16] ∧ Next P 92 structConstruct [] [53] ∧
  Next P 93 (enumInit 1 1) [53] [54] ∧ Next P 94 structConstruct [54] [55] ∧
  Next P 95 (enumInit 0 0) [55] [56] ∧ Next P 96 identity [56] [56] ∧ P 97 = some (.ret [16,56])

/-- All 98 original statements and the two selected helpers with their allocator. -/
def Body (P : Nat → Option PStmt) : Prop :=
  First P ∧ Second P ∧ Minimum P ∧ Unreachable P

/-- Exact total outcomes for every signed Point and every range base. -/
theorem Body.family (body : Body P) (hx : Coordinate x) (hy : Coordinate y) :
    Family P H 0 (Env.ofList [0,1] (inputs q x y)) (result q x y) :=
  body.1.family body.2.1 body.2.2.1 hx hy

/-- The option cannot be None at any successful return. No value, including
zero, may be used for the last cell to hide that selector. -/
theorem no_empty (h : Family P H i V (result q x y)) (r z : Felt) :
    ¬ Returns P H i V [[r],[0,1,z]] := by
  intro ret
  obtain ⟨ptr,eq⟩ := (h.exact _).mp ret
  simp only [result] at eq
  split at eq <;> simp [Outcome.render, show (0 : Felt) ≠ 1 by decide,
    show (1 : Felt) ≠ 0 by decide] at eq

/-- The answer cannot include a post-addition panic. -/
theorem panic_pointer {r : Felt} : result q x y = .failure (some r) 0 ↔
    (x = -(2^63) ∧ r = q+1) ∨ (x ≠ -(2^63) ∧ y = -(2^63) ∧ r = q+3) := by
  by_cases a : x = -(2^63)
  · simp only [result,answer,a,↓reduceIte]
    simp [eq_comm,show Felt.ofNat' 1 = 1 by rfl]
  by_cases b : y = -(2^63)
  · simp only [result,answer,a,b,↓reduceIte]
    simp [eq_comm,show Felt.ofNat' 3 = 3 by rfl]
    exact fun _ => a
  · simp only [result,answer,a,b,↓reduceIte]
    simp

private theorem different_advances {a b : Felt} (ne : a ≠ b) : q+a ≠ q+b := by
  intro h
  apply ne
  apply Fin.ext
  have e := congrArg Fin.val h
  have := a.isLt
  have := b.isLt
  simp only [Felt.val_add, PRIME_eq] at *
  omega

theorem no_overflow (q : Felt) (x y : Int) :
    result q x y ≠ .failure (some (q+5)) 0 := by
  intro h
  rcases panic_pointer.mp h with ⟨_,eq⟩ | ⟨_,_,eq⟩ <;> exact different_advances (by decide) eq

theorem inputs_injective {r : Felt} {a b : Int}
    (hx : Coordinate x) (hy : Coordinate y) (ha : Coordinate a) (hb : Coordinate b)
    (h : inputs q x y = inputs r a b) : q = r ∧ x = a ∧ y = b := by
  simp only [inputs,List.cons.injEq,and_true] at h
  have round (z : Int) (ok : Coordinate z) : asInt (Felt.ofInt z) = z :=
    signed_roundtrip (bits := 64) (by decide) ok.1 ok.2
  refine ⟨h.1,?_,?_⟩
  · simpa only [round x hx,round a ha] using congrArg asInt h.2.1
  · simpa only [round y hy,round b hb] using congrArg asInt h.2.2

end HairyCairoSpec.Refine.TypedFlow.Manhattan
