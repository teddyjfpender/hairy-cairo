import HairyCairoSpec.Refine.ChargedNetworkSteps

/-! # Complete charged call continuations -/

namespace HairyCairoSpec.Refine.Charged.Network

open Sierra TypedFlow Math.Charged OutcomeSteps

variable {P : Nat → Option PStmt} {s child : Signature} {book : List Signature}
  {i r g x y j pad : Nat} {d : Int} {T : Env Ty} {args xs : List Nat}

/-- The callee has a smaller prepaid rank, even across mutual recursion.
The entire answer is returned unchanged. -/
def Flow.forward (hp : P i = some (.call child.entry child.ps (r::g::args) xs))
    (hr : P (i+1) = some (.ret xs)) (names : xs.Nodup) (arity : xs.length = 3)
    (types : T.get (r::g::args) = some child.ins) (token : T.find? g = some (scalar .gas))
    (read : child.ins.all readable) (member : child ∈ book) (same : child.id = s.id ∧ child.data = s.data)
    (strict : d + child.room < s.room) : Flow P book s i T g d where
  run call V := call child ((V.get (r::g::args)).getD [])
  blind := by intro call V W sameValues; rw [sameValues.get types read]
  valid := by
    intro n call prev start V state cap
    obtain ⟨vs,hv,ok,live⟩ := state.call (child := child) types token
    simp only [hv,Option.getD_some]
    obtain ⟨⟨a,fact⟩,budget⟩ := reduce state cap ok live strict member prev
    have h := a.1
    rw [same.1,same.2] at h
    exact ⟨⟨h,a.2.1,budget.returned (Int.le_of_lt strict)⟩,
      tailCall (child := child) hp hr names arity hv a fact⟩

/-- A known terminal payload helper uses no charge. -/
def Flow.panic {entry maker : Nat} {word : Int}
    (hp : P i = some (.call entry [] [] [x])) (payload : Payload P entry maker word)
    (wrap : Wrap P (i+1) r g x y (s.data.cells.length-2))
    (hr : T.find? r = some (scalar .rc)) (hg : T.find? g = some (scalar .gas))
    (budget : d ≤ s.room) : Flow P book s i T g d where
  run _ V := ⟨part ((V.find? r).getD []) 0,part ((V.find? g).getD []) 0,
    .failure none (s.data.cells.length-2)⟩
  blind := by
    intro call V W same
    rw [same hr rfl,same hg rfl]
  valid := by
    intro _ _ _ _ _ state _
    exact (Charged.Flow.panic hp payload wrap hr hg budget).valid state

/-- The failure continuation preserves exactly the callee's two resources
and the pointer chosen by its actual panic. -/
def Failure (P : Nat → Option PStmt) (i : Nat) (T : Env Ty) (r g x pad : Nat) : Prop :=
  ∀ (V : Env Value) (q w p : Felt), Fits T V → V.find? r = some [q] → V.find? g = some [w] →
    ∀ H, Total P H i (V.set x [p,p+1]) ((Answer.mk q w (.failure none pad)).render p)

theorem Failure.wrap (wrap : Wrap P i r g x y pad) : Failure P i T r g x pad :=
  fun _ _ _ p _ rc gas _ => wrap.total rc gas p

theorem Failure.drop {z : Nat} {t : Ty}
    (hp : Next P i dropValue [z] []) (saved : T.find? z = some t)
    (safe : r ≠ z ∧ g ≠ z ∧ x ≠ z)
    (tail : Failure P (i+1) (T.drop [z]) r g x pad) : Failure P i T r g x pad := by
  intro V q w p fit read gas H
  obtain ⟨v,hv,_⟩ := fit z t saved
  refine Total.invoke (vals := [v]) (b := 0) (outs := []) hp
    (by simp [Env.get,Env.find?_set,Ne.symm safe.2.2,hv])
    ⟨v,rfl⟩ dropValue_det ⟨rfl,⟨v,rfl⟩,rfl⟩ rfl rfl ?_
  have same : ((V.set x [p,p+1]).drop [z]) = (V.drop [z]).set x [p,p+1] := by
    simp [Env.set,Env.drop,safe.2.2]
  rw [same]
  exact tail _ q w p (fit.drop [z]) (by simp [Env.find?_drop,safe.1,read])
    (by simp [Env.find?_drop,safe.2.1,gas]) H

theorem Failure.align (hp : Next P i nothing [] []) (tail : Failure P (i+1) T r g x pad) :
    Failure P i T r g x pad := by
  intro V q w p fit read gas H
  refine Total.invoke (vals := []) (b := 0) (outs := []) hp rfl rfl nothing_det
    ⟨rfl,rfl,rfl⟩ rfl rfl ?_
  have same : (V.set x [p,p+1]).drop [] = V.set x [p,p+1] :=
    List.filter_eq_self.mpr (by simp)
  rw [same]
  exact tail V q w p fit read gas H

/-- In a non-tail call, the callee's potential refund becomes a cumulative
offset for every later instruction and call. Every failure drops exactly
its saved values and rewraps the same error. -/
def Flow.project {a b good bad : Nat}
    (hp : P i = some (.call child.entry child.ps (r::g::args) [a,b,x]))
    (types : T.get (r::g::args) = some child.ins) (token : T.find? g = some (scalar .gas))
    (read : child.ins.all readable) (member : child ∈ book) (strict : d + child.room < s.room)
    (flat : child.data.flat) (names : a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ b ≠ good)
    (test : ResultMatch P (i+1) x good j bad child.data.cells.length)
    (failure : Failure P j (after T (r::g::args) a b x (scalar .rc) (scalar .gas)) a b bad
      (s.data.cells.length-2))
    (success : Flow P book s (i+2)
      ((after T (r::g::args) a b x (scalar .rc) (scalar .gas)).set good child.data)
      b (d + child.room)) :
    Flow P book s i T g d where
  run call V :=
    let o := call child ((V.get (r::g::args)).getD [])
    match o.result with
    | .success [raw] =>
      success.run call ((after V (r::g::args) a b x [o.rc] [o.gas]).set good
        (raw.tail.drop (2-child.data.cells.length)))
    | _ => ⟨o.rc,o.gas,.failure none (s.data.cells.length-2)⟩
  blind := by
    intro call V W same
    rw [same.get types read]
    dsimp only
    split
    · exact success.blind call (Agree.set (Agree.drop (Agree.set (Agree.set
        (same.drop _) _ _ _) _ _ _) _) _ _ _)
    · rfl
  valid := by
    intro n call prev start V state cap
    obtain ⟨vs,hv,ok,live⟩ := state.call (child := child) types token
    simp only [hv,Option.getD_some]
    obtain ⟨⟨allowed,fact⟩,budget⟩ := reduce state cap ok live strict member prev
    generalize answer : call child vs = result at *
    obtain ⟨q,w,o⟩ := result
    obtain ⟨post,small,_⟩ := allowed
    change w.val < 2^64 at small
    change (Post.result child.id child.data false).Admit o at post
    change Within start (d + child.room) w.val at budget
    let W := after V (r::g::args) a b x [q] [w]
    obtain ⟨ab,ax,bx,bg⟩ := names
    have gas : W.find? b = some [w] := by simp [W,after,Env.find?_set,Env.find?_drop,bx]
    have both : Typed [scalar .rc,scalar .gas] [[q],[w]] :=
      .cons (.cons trivial .nil) (.cons (.cons small .nil) .nil)
    have fit := ((state.fit.drop (r::g::args)).setAll [a,b] both).drop [x]
    cases o with
    | payload | panic | emptySpan => contradiction
    | success values =>
      obtain ⟨rc,cells,present,shape,raw⟩ := post.success
      cases rc with
      | some => contradiction
      | none =>
        subst values
        have data : Typed [child.data] [cells] := .cons (Ty.ofFlat flat shape) .nil
        have step := success.valid prev (start := start) (V := W.set good cells)
          ⟨fit.setAll [good] data,state.funded,⟨w,by simp [Env.find?_set,bg,gas],budget⟩⟩ cap
        simp
        apply step.before
        intro dest tail
        refine continueSuccess (vs := [[q],[w],0::(List.replicate (2-child.data.cells.length) 0 ++ cells)])
          hp hv fact rfl ?_
        exact matchSuccess test shape.length tail
    | failure rc pad =>
      obtain ⟨present,padding⟩ := (show rc.isSome = false ∧ pad = child.data.cells.length-2 from post)
      cases rc with
      | some => contradiction
      | none =>
        subst pad
        refine ⟨⟨⟨rfl,rfl⟩,small,budget.returned (Int.le_of_lt strict)⟩,Exact.call hp hv fact (fun _ => rfl) ?_⟩
        intro H ptr
        have read : W.find? a = some [q] := by simp [W,after,Env.find?_set,Env.find?_drop,ab,ax]
        apply test.failure
        exact failure W q w ptr fit read gas H

end HairyCairoSpec.Refine.Charged.Network
