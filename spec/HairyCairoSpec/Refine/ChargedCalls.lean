import HairyCairoSpec.Refine.ChargedSteps
import HairyCairoSpec.Refine.AutomaticOutcomeMatch

/-! # Checked charged calls and exact failure propagation -/

namespace HairyCairoSpec.Refine.Charged

open Sierra TypedFlow Math.Charged OutcomeSteps

variable {P : Nat → Option PStmt} {s child : Signature} {i r g x y j : Nat} {d : Int}
  {T : Env Ty} {V : Env Value} {args xs : List Nat} {start : Nat} {H : RunContext}

/-- The same gas token is the second argument of the called function. -/
theorem State.call (state : State s start T g d V)
    (types : T.get (r::g::args) = some child.ins)
    (token : T.find? g = some (scalar .gas)) :
    ∃ vs, V.get (r::g::args) = some vs ∧ Typed child.ins vs ∧ Within start d (counter vs) := by
  obtain ⟨x,hx,_,bound⟩ := state.owner token
  obtain ⟨vs,read,ok⟩ := state.fit.get types
  refine ⟨vs,read,ok,?_⟩
  simp only [Env.get,List.mapM_cons,hx,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨_,_,_,⟨_,rfl,_,_,rfl⟩,rfl⟩ := read
  exact bound

private theorem Allowed.length {o : Answer} (a : Allowed s start o) (ptr : Felt) :
    (o.render ptr).length = 3 := by
  have h : (o.result.render ptr).length = 1 := a.1.length _
  simp [Answer.render,h]

private theorem triple {α : Type} {l : List α} (size : l.length = 3) : ∃ a b c, l = [a,b,c] := by
  match l with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at size

private theorem readBack {vs : List Value} (V : Env Value)
    (names : xs.Nodup) (arity : xs.length = 3) (len : vs.length = 3) :
    (V.setAll xs vs).get xs = some vs := by
  obtain ⟨a,b,c,rfl⟩ := triple arity
  obtain ⟨p,q,v,rfl⟩ := triple len
  simp at names
  simp [Env.get,Env.setAll,Env.find?_set,names.1.1,names.1.2,names.2]

theorem tailCall {o : Answer} {vs : List Value}
    (hp : P i = some (.call child.entry child.ps args xs))
    (hr : P (i+1) = some (.ret xs)) (names : xs.Nodup) (arity : xs.length = 3)
    (hv : V.get args = some vs) (allowed : Allowed child (counter vs) o)
    (fact : Exact P child.entry (Env.ofList child.ps vs) o.render) :
    Exact P i V o.render :=
  .call hp hv fact (fun ptr => (allowed.length ptr).trans arity.symm)
    (fun _ ptr => .ret hr (readBack _ names arity (allowed.length ptr)))

/-- Only a full tail call to the same signature can use the induction
hypothesis. Its actual argument counter must strictly decrease. -/
def Flow.recur (hp : P i = some (.call s.entry s.ps (r::g::args) xs))
    (hr : P (i+1) = some (.ret xs)) (names : xs.Nodup) (arity : xs.length = 3)
    (types : T.get (r::g::args) = some s.ins) (token : T.find? g = some (scalar .gas))
    (strict : d < 0) : Flow P s i T g d where
  run V := .again ((V.get (r::g::args)).getD [])
  valid := by
    intro start V state
    obtain ⟨vs,hv,ok,live⟩ := state.call (child := s) types token
    rw [hv]
    obtain ⟨less,legal⟩ := live.decreases state.funded strict
    exact ⟨⟨ok,legal⟩,less,fun _ => tailCall (child := s) hp hr names arity hv⟩

/-- A nonrecursive tail call must preserve the exact nominal result. -/
def Flow.forward (hp : P i = some (.call child.entry child.ps (r::g::args) xs))
    (hr : P (i+1) = some (.ret xs)) (names : xs.Nodup) (arity : xs.length = 3)
    (types : T.get (r::g::args) = some child.ins) (token : T.find? g = some (scalar .gas))
    (callee : Program P child) (same : child.id = s.id ∧ child.data = s.data)
    (budget : d ≤ 0 ∧ child.room ≤ s.room) : Flow P s i T g d where
  run V := .done (callee.run ((V.get (r::g::args)).getD []))
  valid := by
    intro start V state
    obtain ⟨vs,hv,ok,live⟩ := state.call (child := child) types token
    simp only [hv,Option.getD_some]
    have enough := state.funded
    unfold Within at live
    have legal : Legal child vs := ⟨ok,by unfold Admits at *; omega⟩
    obtain ⟨a,fact⟩ := callee.valid legal
    have h := a.1
    rw [same.1,same.2] at h
    have bound := a.2.2
    exact ⟨⟨h,a.2.1,by omega⟩,tailCall (child := child) hp hr names arity hv a fact⟩

/-- Constructor, both resource stores, enum store and return.
The payload must not alias either resource. -/
structure Wrap (P : Nat → Option PStmt) (i r g x y pad : Nat) : Prop where
  /-- Distinct live resource and payload bindings. -/
  names : r ≠ g ∧ r ≠ x ∧ r ≠ y ∧ g ≠ x ∧ g ≠ y
  /-- Use the original payload. -/
  init : Next P i (enumInit 1 pad) [x] [y]
  /-- First resource. -/
  rc : Next P (i+1) identity [r] [r]
  /-- Second resource. -/
  gas : Next P (i+2) identity [g] [g]
  /-- The wrapped panic. -/
  store : Next P (i+3) identity [y] [y]
  /-- All three result groups in declaration order. -/
  ret : P (i+4) = some (.ret [r,g,y])

private theorem move {v : Value} {vs : List Value} (hp : Next P i identity [x] [x])
    (read : V.find? x = some v)
    (tail : Total P H (i+1) ((V.drop [x]).set x v) vs) : Total P H i V vs :=
  .invoke (vals := [v]) (outs := [v]) (b := 0) hp (by simp [Env.get,read])
    ⟨_,rfl⟩ identity_det ⟨rfl,_,rfl,rfl⟩ rfl rfl tail

theorem Wrap.total {pad : Nat} {q w : Felt}
    (wrap : Wrap P i r g x y pad) (read : V.find? r = some [q]) (gas : V.find? g = some [w])
    (p : Felt) : Total P H i (V.set x [p,p+1]) ((Answer.mk q w (.failure none pad)).render p) := by
  let v := (1:Felt) :: (List.replicate pad 0 ++ [p,p+1])
  obtain ⟨⟨rg,rx,ry,gx,gy⟩,init,sr,sg,sv,ret⟩ := wrap
  refine Total.invoke (vals := [[p,p+1]]) (outs := [v]) (b := 0) init
    (by simp [Env.get,Env.find?_set]) ⟨_,rfl⟩ (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl rfl ?_
  refine move (v := [q]) sr ?_ (move (v := [w]) sg ?_ (move (v := v) sv ?_ (.ret ret ?_)))
  · simp [Env.setAll,Env.find?_set,Env.find?_drop,rx,ry,read]
  · simp [Env.setAll,Env.find?_set,Env.find?_drop,gx,gy,Ne.symm rg,gas]
  · simp [Env.setAll,Env.find?_set,Env.find?_drop,Ne.symm ry,Ne.symm gy]
  · simp [Env.get,Env.find?_set,Env.find?_drop,rg,ry,gy,Answer.render,Outcome.render,v]

/-- A direct, verified panic payload must be wrapped exactly once. -/
def Flow.panic {entry maker : Nat} {word : Int}
    (hp : P i = some (.call entry [] [] [x])) (payload : Payload P entry maker word)
    (wrap : Wrap P (i+1) r g x y (s.data.cells.length-2))
    (hr : T.find? r = some (scalar .rc)) (hg : T.find? g = some (scalar .gas))
    (budget : d ≤ s.room) : Flow P s i T g d where
  run V := .done ⟨part ((V.find? r).getD []) 0,part ((V.find? g).getD []) 0,
    .failure none (s.data.cells.length-2)⟩
  valid := by
    intro start V state
    obtain ⟨gas,read,small,live⟩ := state.owner hg
    obtain ⟨_,rc,shape⟩ := state.fit r _ hr
    cases shape with | @cons _ _ q _ _ last =>
    cases last
    rw [rc,read]
    refine ⟨⟨⟨rfl,rfl⟩,small,live.returned budget⟩,?_⟩
    exact .call (vals := []) hp rfl (.ofFamily (o := .payload) fun _ => payload.family)
      (fun _ => rfl) fun _ p => wrap.total (V := V.drop [])
        (by simpa [Env.find?_drop,part] using rc) (by simpa [Env.find?_drop,part] using read) p

/-- A successful nested computation has a unique raw result. The caller
may then choose its own address on a later panic. -/
theorem continueSuccess {entry : Nat} {ps : List Nat} {vals vs : List Value}
    {out : Felt → List Value} (hp : P i = some (.call entry ps args xs))
    (hv : V.get args = some vals) (callee : Exact P entry (Env.ofList ps vals) (fun _ => vs))
    (len : vs.length = xs.length)
    (next : Exact P (i+1) ((V.drop args).setAll xs vs) out) : Exact P i V out := by
  constructor
  · intro H bad
    cases bad with
    | callIn step get bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact callee.safe H bad
    | callRet step get done _ bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      obtain ⟨_,rfl⟩ := (callee.exact H _).mp done
      exact next.safe H bad
    | _ => simp [hp] at *
  · intro H ys
    rw [← next.exact H]
    constructor
    · intro done
      cases done with
      | call step get ret _ result =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (get.symm.trans hv)
        obtain ⟨_,rfl⟩ := (callee.exact H _).mp ret
        exact result
      | _ => simp [hp] at *
    · exact .call hp hv ((callee.exact H _).mpr ⟨0,rfl⟩) len

theorem matchSuccess {w good bad : Nat} {v : Value} {out : Felt → List Value}
    (test : ResultMatch P i x good j bad w)
    (length : v.length = w) (next : Exact P (i+1) ((V.drop [x]).set good v) out) :
    Exact P i (V.set x (0 :: (List.replicate (2-w) 0 ++ v))) out := by
  let tail := List.replicate (2-w) (0 : Felt) ++ v
  refine Exact.invoke (vals := [0 :: tail]) (b := 0) (ys := [v]) test
    (by simp [Env.get,Env.find?_set,tail]) (fun _ => ⟨⟨0,tail,rfl,?_,.inl rfl⟩,
      enumMatch2_det _ _ _,0,tail,rfl,.inl ⟨rfl,rfl,?_⟩⟩) rfl rfl ?_
  · simp only [tail,List.length_append,List.length_replicate]
    omega
  · have eq : max w 2 - w = 2 - w := by omega
    simp [tail,eq]
  · have drop : ((V.set x (0::tail)).drop [x]) = V.drop [x] := by simp [Env.drop,Env.set]
    rw [drop]
    exact next

/-- Live bindings after removing the matched enum. -/
def after {α : Type} (E : Env α) (args : List Nat) (a b x : Nat) (q w : α) : Env α :=
  (((E.drop args).set a q).set b w).drop [x]

/-- A charged call followed by an actual match and propagation of the
same panic pointers. The gas upper bound includes the callee's refund. -/
def Flow.project {a b good bad : Nat}
    (hp : P i = some (.call child.entry child.ps (r::g::args) [a,b,x]))
    (types : T.get (r::g::args) = some child.ins) (token : T.find? g = some (scalar .gas))
    (callee : Program P child) (budget : d ≤ 0 ∧ child.room ≤ s.room)
    (flat : child.data.flat) (names : a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ b ≠ good)
    (test : ResultMatch P (i+1) x good j bad child.data.cells.length)
    (align : Next P j nothing [] [])
    (wrap : Wrap P (j+1) a b bad y (s.data.cells.length-2))
    (success : Flow P s (i+2)
      ((after T (r::g::args) a b x (scalar .rc) (scalar .gas)).set good child.data) b s.room) :
    Flow P s i T g d where
  run V :=
    let o := callee.run ((V.get (r::g::args)).getD [])
    match o.result with
    | .success [raw] =>
      success.run ((after V (r::g::args) a b x [o.rc] [o.gas]).set good
        (raw.tail.drop (2-child.data.cells.length)))
    | _ => .done ⟨o.rc,o.gas,.failure none (s.data.cells.length-2)⟩
  valid := by
    intro start V state
    obtain ⟨vs,hv,ok,live⟩ := state.call (child := child) types token
    simp only [hv,Option.getD_some]
    have enough := state.funded
    unfold Within at live
    have legal : Legal child vs := ⟨ok,by unfold Admits at *; omega⟩
    obtain ⟨admitted,fact⟩ := callee.valid legal
    generalize answer : callee.run vs = result at *
    obtain ⟨q,w,o⟩ := result
    obtain ⟨post,small,bound⟩ := admitted
    change w.val < 2^64 at small
    change w.val ≤ counter vs + child.room at bound
    change (Post.result child.id child.data false).Admit o at post
    have high : w.val ≤ start + s.room := by omega
    let W := after V (r::g::args) a b x [q] [w]
    obtain ⟨ab,ax,bx,bg⟩ := names
    have gas : W.find? b = some [w] := by simp [W,after,Env.find?_set,Env.find?_drop,bx]
    cases o with
    | payload => contradiction
    | success values =>
      obtain ⟨rc,cells,present,shape,raw⟩ := post.success
      cases rc with
      | some => contradiction
      | none =>
        subst values
        have both : Typed [scalar .rc,scalar .gas] [[q],[w]] :=
          .cons (.cons trivial .nil) (.cons (.cons small .nil) .nil)
        have data : Typed [child.data] [cells] := .cons (Ty.ofFlat flat shape) .nil
        have fit := (((state.fit.drop (r::g::args)).setAll [a,b] both).drop [x]).setAll [good] data
        have step := success.valid (start := start) (V := W.set good cells)
          ⟨fit,enough,⟨w,by simp [Env.find?_set,bg,gas],by unfold Within; omega⟩⟩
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
        refine ⟨⟨⟨rfl,rfl⟩,small,high⟩,Exact.call hp hv fact (fun _ => rfl) ?_⟩
        intro H ptr
        have read : W.find? a = some [q] := by simp [W,after,Env.find?_set,Env.find?_drop,ab,ax]
        apply test.failure
        refine Total.invoke (b := 0) (vals := []) (outs := []) align rfl rfl nothing_det
          ⟨rfl,rfl,rfl⟩ rfl rfl ?_
        have none : (W.set bad [ptr,ptr+1]).drop [] = W.set bad [ptr,ptr+1] := by simp [Env.drop]
        change Total P H (j+1) ((W.set bad [ptr,ptr+1]).drop [])
          ((Answer.mk q w (.failure Option.none (s.data.cells.length-2))).render ptr)
        rw [none]
        exact wrap.total read gas ptr

end HairyCairoSpec.Refine.Charged
