import HairyCairoSpec.Math.Area
import HairyCairoSpec.Refine.AutomaticVariant
import HairyCairoSpec.Refine.OutcomeSteps
import HairyCairoSpec.Sierra.Libfuncs.Arith

/-! # Area as an exact strict Sierra return family

Recognize all three ordered branches. Establish the product in the
wider domain before distinguishing successful narrowing from overflow.
The empty variant advances no range pointer.
-/

namespace HairyCairoSpec.Refine.TypedFlow.Area

open Sierra Math.Area OutcomeSteps

/-- Encode one unsigned coordinate without reduction. -/
def side (x : Side) : Felt := ⟨x.val, by have := x.isLt; rw [PRIME_eq]; omega⟩

/-- Long selectors, zero padding, and right-aligned payloads. -/
def encode : Shape → Value
  | .square x => [5,0,side x]
  | .rect x y => [3,side x,side y]
  | .empty => [1,0,0]

/-- Exact open function arguments. -/
def inputs (q : Felt) (s : Shape) : List Value := [[q],encode s]

/-- The result selector is independent of the long input selector.
The error address remains free in the strict Sierra relation. -/
def result (q : Felt) (s : Shape) : Outcome :=
  let r := if checks s = 0 then q else q+1
  match answer s with
  | some n => .success [[r],[0,0,Felt.ofNat' n]]
  | none => .failure (some r) 0

/-- The named relational input, independent of a successful execution. -/
def domain (shape : Nat) : List Ty := [scalar .rc,.variant shape 32]

/-- One nominal tuple carrying the unsigned answer. -/
def goal (id tuple : Nat) := Post.result id (.mk (some tuple) [.word 32]) true

theorem domain_exact {id : Nat} {vs : List Value} :
    Typed (domain id) vs ↔ ∃ q s, vs = inputs q s := by
  constructor
  · intro h
    obtain ⟨q,_,rfl,_,tail⟩ := takeCell h
    obtain ⟨_,rfl,hv⟩ := oneValid tail
    rcases variant_iff.mp hv with ⟨x,hx,rfl⟩ | ⟨x,y,hx,hy,rfl⟩ | rfl
    · exact ⟨q,.square ⟨x.val,hx⟩,rfl⟩
    · exact ⟨q,.rect ⟨x.val,hx⟩ ⟨y.val,hy⟩,rfl⟩
    · exact ⟨q,.empty,rfl⟩
  · rintro ⟨q,s,rfl⟩
    refine .cons (.cons trivial .nil) (.cons (variant_iff.mpr ?_) .nil)
    cases s with
    | square x => exact .inl ⟨_,x.isLt,rfl⟩
    | rect x y => exact .inr (.inl ⟨_,_,x.isLt,y.isLt,rfl⟩)
    | empty => exact .inr (.inr rfl)

theorem inputs_injective {q r : Felt} {s t : Shape} (e : inputs q s = inputs r t) :
    q = r ∧ s = t := by
  have same : ∀ x y, side x = side y ↔ x = y := fun x y =>
    ⟨fun h => Fin.ext (congrArg (fun a : Felt => a.val) h), fun h => congrArg side h⟩
  cases s <;> cases t <;> simp [inputs,encode,same,show (5:Felt) ≠ 3 by decide,
    show (5:Felt) ≠ 1 by decide,show (3:Felt) ≠ 5 by decide,show (3:Felt) ≠ 1 by decide,
    show (1:Felt) ≠ 3 by decide,show (1:Felt) ≠ 5 by decide] at e ⊢ <;> exact e

private theorem exactWord {n : Nat} (h : n < 2^64) : (Felt.ofNat' n).val = n := by
  rw [Felt.val_ofNat',Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]

theorem result_admitted (id tuple : Nat) (q : Felt) (s : Shape) :
    (goal id tuple).Admit (result q s) := by
  unfold result
  cases h : answer s with
  | none => exact ⟨rfl,rfl⟩
  | some n =>
    have bound : n < 2^32 := by obtain ⟨hn,rfl⟩ := Math.Area.success_iff.mp h; exact hn
    have ok : (Cell.word 32).ok (Felt.ofNat' n) := by
      change (Felt.ofNat' n).val < _
      rwa [exactWord (n := n) (by omega)]
    exact .cons (.cons trivial .nil) (.cons (.cons rfl (.cons rfl (.cons ok .nil))) .nil)

theorem rendered_size (q ptr : Felt) (s : Shape) :
    ((result q s).render ptr).flatten.length = 4 := by
  unfold result
  cases answer s <;> rfl

theorem panic_iff {q r : Felt} {s : Shape} :
    result q s = .failure (some r) 0 ↔ 2^32 ≤ measure s ∧ r = q+1 := by
  unfold result
  cases h : answer s with
  | none =>
    obtain ⟨high,one⟩ := overflow_iff.mp h
    simp [one,high,eq_comm]
  | some n =>
    have low := (Math.Area.success_iff.mp h).1
    simp [Nat.not_le.mpr low]

variable {P : Nat → Option PStmt} {H : RunContext} {V : Env Value} {q : Felt}
  {i r a b c x y z t : Nat}

/-- Common success tuple, zero selector, padding, stores and return. -/
def Success (P : Nat → Option PStmt) (i r x y z : Nat) :=
  Next P i structConstruct [x] [y] ∧ Next P (i+1) (enumInit 0 1) [y] [z] ∧
  Next P (i+2) identity [r] [r] ∧ Next P (i+3) identity [z] [z] ∧
  P (i+4) = some (.ret [r,z])

theorem Success.family {v : Felt} (ok : Success P i r x y z)
    (names : r ≠ x ∧ r ≠ y ∧ r ≠ z) :
    Family P H i [(x,[v]),(r,[q])] (.success [[q],[0,0,v]]) := by
  obtain ⟨pack,init,sr,sv,ret⟩ := ok
  obtain ⟨rx,ry,rz⟩ := names
  refine step (ins := [[v]]) (ys := [[v]]) pack (by simp [Env.get,Env.find?])
    trivial structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine step (ins := [[v]]) (ys := [[0,0,v]]) init (by simp [Env.get,Env.setAll,Env.find?_set])
    ⟨_,rfl⟩ (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine keep (v := [q]) sr ?_ ?_
  · simp [Env.get,Env.setAll,Env.find?_set,Env.find?_drop,Env.find?,rx,ry,rz]
  refine keep (v := [0,0,v]) sv ?_ ?_
  · simp [Env.get,Env.setAll,Env.find?_set,Env.find?_drop,Ne.symm rz]
  exact finish ret (by simp [Env.get,Env.find?_set,Env.find?_drop,rz])

/-- The common checked product has two exits. The caller supplies the
overflow continuation, which may include an additional jump. -/
def Product (P : Nat → Option PStmt) (i a b c r x t y z : Nat) :=
  Next P i (uintWideMul (2^32)) [a,b] [c] ∧ Next P (i+1) identity [c] [c] ∧
  P (i+2) = some (.invoke (fun _ => downcast (2^64) (2^32)) [0,c]
    [(i+3,[r,x]),(i+9,[t])]) ∧ Next P (i+3) nothing [] [] ∧ Success P (i+4) r x y z ∧
  Next P (i+9) nothing [] [] ∧ Next P (i+10) identity [t] [12]

theorem Product.family (u v : Side) (body : Product P i a b c r x t y z)
    (names : 0 ≠ c ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z)
    (values : V.get [a,b] = some [[side u],[side v]]) (live : V.drop [a,b] = [(0,[q])])
    (fail : Family P H (i+11) [(12,[q+1])] (.failure (some (q+1)) 0)) :
    Family P H i V (result q (.rect u v)) := by
  obtain ⟨mul,store,cast,ok,done,bad,move⟩ := body
  let n := u.val * v.val
  let w := Felt.ofNat' n
  have wide : n < 2^64 := product_bound u v
  have exact : w.val = n := exactWord wide
  refine step (ys := [[w]]) mul values ⟨_,_,rfl,u.isLt,v.isLt⟩
    (uintWideMul_det _) ⟨rfl,_,_,_,rfl,rfl,exact⟩ rfl ?_
  rw [live]
  refine keep (v := [w]) store (by simp [Env.get,Env.setAll,Env.find?_set]) ?_
  have zero := names.1
  have look : Env.get [(c,[w]),(0,[q])] [0,c] = some [[q],[w]] := by
    simp [Env.get,Env.find?,zero]
  have drop : Env.drop [(c,[w]),(0,[q])] [0,c] = [] := by simp [Env.drop]
  have unchanged : Env.set (Env.drop (Env.setAll [(0,[q])] [c] [[w]]) [c]) c [w] =
      [(c,[w]),(0,[q])] := by simp [Env.setAll,Env.set,Env.drop,zero]
  rw [unchanged]
  have pre : (downcast (2^64) (2^32)).pre [[q],[w]] := ⟨_,_,rfl,by omega⟩
  by_cases small : n < 2^32
  · have success : answer (.rect u v) = some n := Math.Area.success_iff.mpr ⟨small,rfl⟩
    simp only [result,success]
    refine Family.invoke (b := 0) (ys := [[q+1],[w]]) cast look pre (downcast_det _ _)
      ⟨_,_,rfl,.inl ⟨rfl,by omega,rfl⟩⟩ rfl rfl ?_
    rw [drop]
    exact align ok (done.family names.2)
  · have overflow : answer (.rect u v) = none := overflow_iff.mpr ⟨Nat.le_of_not_gt small,rfl⟩
    simp only [result,overflow]
    refine Family.invoke (b := 1) (ys := [[q+1]]) cast look pre (downcast_det _ _)
      ⟨_,_,rfl,.inr ⟨rfl,by omega,rfl⟩⟩ rfl rfl ?_
    rw [drop]
    refine align bad (keep (v := [q+1]) move ?_ ?_)
    · simp [Env.get,Env.setAll,Env.find?_set,Env.find?_drop]
    · simpa [Env.setAll,Env.set,Env.drop,checks] using fail

/-- The two failing narrowings converge on the actual multiplication
panic helper. The allocation address is unrestricted. -/
def Overflow (P : Nat → Option PStmt) :=
  P 28 = some (.call 105 [] [] [21]) ∧
  Payload P 105 113 155785504327651875780457110017927835511 ∧
  Wrap P 29 21 22 0 (some 12)

/-- The unboxed three-way operation shared by both releases. -/
def Dispatch (P : Nat → Option PStmt) :=
  P 0 = some (.invoke (fun _ => enumMatchN 2 [1,2,0]) [1] [(1,[2]),(15,[3]),(33,[4])])

/-- All 41 statements, including the overflow and no-payload arms. -/
def Body (P : Nat → Option PStmt) :=
  Dispatch P ∧ Next P 1 nothing [] [] ∧ Next P 2 duplicate [2] [2,5] ∧
  Product P 3 5 2 6 7 8 9 10 11 ∧ P 14 = some (.invoke (fun _ => nothing) [] [(28,[])]) ∧
  Next P 15 nothing [] [] ∧ Next P 16 (structDeconstruct [1,1]) [3] [13,14] ∧
  Product P 17 13 14 15 16 17 18 19 20 ∧ Overflow P ∧
  Next P 33 nothing [] [] ∧ Next P 34 dropValue [4] [] ∧ Next P 35 (felt252Const 0) [] [23] ∧
  Success P 36 0 23 24 25

/-- Every valid input chooses exactly one source branch and a unique
outcome family for every heap and every starting range pointer. -/
theorem Body.family (body : Body P) (s : Shape) :
    Family P H 0 (Env.ofList [0,1] (inputs q s)) (result q s) := by
  obtain ⟨dispatch,square,dup,sq,go,rect,unpack,product,⟨call,panic,wrap⟩,empty,drop,zero,ok⟩ := body
  have error : Family P H 28 [(12,[q+1])] (.failure (some (q+1)) 0) := terminal call panic wrap
  cases s with
  | square u =>
    refine Family.invoke (b := 0) (vals := [[5,0,side u]]) (ys := [[side u]]) dispatch rfl
      ⟨_,_,rfl,rfl,0,by decide,rfl⟩ (enumMatchN_det _ _ (by decide))
      ⟨_,_,rfl,by decide,rfl,rfl⟩ rfl rfl ?_
    refine align square (copyStep (v := [side u]) dup rfl ?_)
    exact sq.family u u (by decide) rfl rfl (jump go error)
  | rect u v =>
    refine Family.invoke (b := 1) (vals := [[3,side u,side v]]) (ys := [[side u,side v]]) dispatch rfl
      ⟨_,_,rfl,rfl,1,by decide,rfl⟩ (enumMatchN_det _ _ (by decide))
      ⟨_,_,rfl,by decide,rfl,rfl⟩ rfl rfl ?_
    refine align rect ?_
    refine step (ins := [[side u,side v]]) (ys := [[side u],[side v]]) unpack rfl
      ⟨_,rfl,rfl⟩ (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
    exact product.family u v (by decide) rfl rfl error
  | empty =>
    refine Family.invoke (b := 2) (vals := [[1,0,0]]) (ys := [[]]) dispatch rfl
      ⟨_,_,rfl,rfl,2,by decide,rfl⟩ (enumMatchN_det _ _ (by decide))
      ⟨_,_,rfl,by decide,rfl,rfl⟩ rfl rfl ?_
    refine align empty (discardStep (v := []) drop rfl (immediateStep zero ?_))
    exact ok.family (q := q) (v := 0) (by decide)

end HairyCairoSpec.Refine.TypedFlow.Area
