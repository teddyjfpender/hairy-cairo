import HairyCairoSpec.Refine.ChargedNetwork

/-! # Linear charged transfers with a common smaller-call hypothesis -/

namespace HairyCairoSpec.Refine.Charged.Network

open Sierra TypedFlow Math.Charged

variable {book : List Signature}
variable {P : Nat → Option PStmt} {s : Signature} {i g k : Nat} {d : Int}
  {T : Env Ty} {V : Env Value} {args xs : List Nat} {ts : List Ty}
  {brs : List (Nat × List Nat)} {sigs : List (List Ty)} {start : Nat}

/-- Every declared successor has a checked round, not merely the
successor reached by any particular sampled input. -/
structure Arms (P : Nat → Option PStmt) (book : List Signature) (s : Signature) (T : Env Ty) (g : Nat) (d : Int)
    (brs : List (Nat × List Nat)) (sigs : List (List Ty)) where
  /-- Choose the next action. -/
  run : Dispatch → Nat → Env Value → List Value → Answer
  /-- The dispatch cannot depend on uninitialized contents. -/
  blind : ∀ call b {V W} ys, Agree T V W → run call b V ys = run call b W ys
  /-- Full typing and exact control flow at each branch. -/
  valid : ∀ {n call}, Verified P book n call → ∀ {b ts start V ys}, sigs[b]? = some ts → State s start T g d V → Typed ts ys → start + s.room ≤ n →
    ∃ t xs, brs[b]? = some (t,xs) ∧ ys.length = xs.length ∧
      Correct P s start t (V.setAll xs ys) (run call b V ys)

/-- Exact empty suffix. -/
def Arms.nil : Arms P book s T g d [] [] where
  run _ _ _ _ := ⟨0,0,.payload⟩
  blind := by intros; rfl
  valid := by intro _ _ _ b _ _ _ _ h; cases b <;> cases h

/-- Each successor may bind only fresh non-gas results. -/
def Arms.cons {t : Nat} (len : ts.length = xs.length) (fresh : g ∉ xs)
    (first : Flow P book s t (T.setAll xs ts) g d) (tail : Arms P book s T g d brs sigs) :
    Arms P book s T g d ((t,xs)::brs) (ts::sigs) where
  run call b V ys := match b with
    | 0 => if ys.length = ts.length then first.run call (V.setAll xs ys) else ⟨0,0,.payload⟩
    | n+1 => tail.run call n V ys
  blind := by
    rintro call (_ | b) V W ys same
    · dsimp only
      split
      · rename_i h
        exact first.blind call (same.setAll h)
      · rfl
    · exact tail.blind call b ys same
  valid := by
    rintro _ _ prev (_ | b) _ start V ys hb state typed cap
    · cases hb
      simp only [typed.length,ite_true]
      exact ⟨_,_,rfl,len,first.valid prev (state.ordinary fresh typed) cap⟩
    · exact tail.valid prev hb state typed cap

/-- Ordinary instructions reuse their existing dependent rules. They may
neither consume nor shadow the current gas binding. -/
def Flow.invoke {sem : ExecSem} (hp : P i = some (.invoke sem args brs)) (r : Rule sem)
    (types : T.get args = some r.inputs) (free : g ∉ args) (read : r.inputs.all readable)
    (arms : Arms P book s (T.drop args) g d brs r.outputs) : Flow P book s i T g d where
  run call V :=
    let o := r.eval ((V.get args).getD [])
    arms.run call o.1 (V.drop args) o.2
  blind := by
    intro call V W same
    rw [same.get types read]
    exact arms.blind call _ _ (same.drop args)
  valid := by
    intro n call prev start V state cap
    obtain ⟨vs,hv,ok⟩ := state.fit.get types
    rw [hv]
    obtain ⟨_,hb,hy,step⟩ := r.valid vs ok
    obtain ⟨_,_,br,len,next⟩ := arms.valid prev hb (state.drop free) hy cap
    exact next.before fun _ tail => .invoke hp hv step br len tail

/-- A store moves the same gas, with no change to the credit bound. -/
def Flow.store {y : Nat} (hp : OutcomeSteps.Next P i identity [g] [y])
    (ht : T.find? g = some (scalar .gas))
    (tail : Flow P book s (i+1) ((T.drop [g]).set y (scalar .gas)) y d) : Flow P book s i T g d where
  run call V := tail.run call ((V.drop [g]).set y ((V.find? g).getD []))
  blind := by
    intro call V W same
    rw [same ht rfl]
    exact tail.blind call (Agree.set (same.drop [g]) _ _ _)
  valid := by
    intro n call prev start V state cap
    obtain ⟨x,read,small,live⟩ := state.owner ht
    rw [read]
    have typed : Typed [scalar .gas] [[x]] := .cons (.cons small .nil) .nil
    have next := tail.valid prev (start := start) (V := (V.drop [g]).set y [x])
      ⟨(state.fit.drop [g]).setAll [y] typed,state.funded,⟨x,by simp [Env.find?_set],live⟩⟩ cap
    exact next.before fun _ after => .invoke (b := 0) (vals := [[x]]) (ys := [[x]])
      hp (by simp [Env.get,read]) (fun _ => ⟨⟨_,rfl⟩,identity_det,rfl,_,rfl,rfl⟩) rfl rfl after

/-- Even an apparently harmless positive refund requires the proved
headroom. The new gas value is exact in the integers. -/
def Flow.credit {y : Nat} (hp : OutcomeSteps.Next P i (redepositGas k) [g] [y])
    (ht : T.find? g = some (scalar .gas)) (fund : d + k ≤ s.room)
    (tail : Flow P book s (i+1) ((T.drop [g]).set y (scalar .gas)) y (d+k)) : Flow P book s i T g d where
  run call V :=
    let x := part ((V.find? g).getD []) 0
    tail.run call ((V.drop [g]).set y [x + Felt.ofNat' k])
  blind := by
    intro call V W same
    rw [same ht rfl]
    exact tail.blind call (Agree.set (same.drop [g]) _ _ _)
  valid := by
    intro n call prev start V state cap
    obtain ⟨x,read,_,live⟩ := state.owner ht
    obtain ⟨room,bound⟩ := live.credit state.funded fund
    have eq : (x + Felt.ofNat' k).val = x.val + k := (MathRedeposit.no_wrap room).1
    have typed : Typed [scalar .gas] [[x + Felt.ofNat' k]] :=
      .cons (.cons (show (x + Felt.ofNat' k).val < 2^64 by omega) .nil) .nil
    rw [read]
    have next := tail.valid prev (start := start) (V := (V.drop [g]).set y [x + Felt.ofNat' k])
      ⟨(state.fit.drop [g]).setAll [y] typed,state.funded,
        ⟨x + Felt.ofNat' k,by simp [Env.find?_set],by rw [eq]; exact bound⟩⟩ cap
    exact next.before fun _ after => .invoke (b := 0) (vals := [[x]]) (ys := [[x + Felt.ofNat' k]])
      hp (by simp [Env.get,read]) (fun _ => ⟨⟨_,rfl⟩,redepositGas_det k,rfl,_,rfl,rfl⟩) rfl rfl after

/-- Withdraw the solved constant. Success decreases the available budget,
failure preserves the full counter, and both consume one range check. -/
def Flow.debit {r a b j u v : Nat}
    (hp : P i = some (.invoke (fun _ => withdrawGas k) [r,g] [(i+1,[a,b]),(j,[u,v])]))
    (hr : T.find? r = some (scalar .rc)) (hg : T.find? g = some (scalar .gas))
    (paid : Flow P book s (i+1) ((T.drop [r,g]).setAll [a,b] [scalar .rc,scalar .gas]) b (d-k))
    (low : Flow P book s j ((T.drop [r,g]).setAll [u,v] [scalar .rc,scalar .gas]) v d) :
    Flow P book s i T g d where
  run call V :=
    let q := part ((V.find? r).getD []) 0
    let x := part ((V.find? g).getD []) 0
    let rest := V.drop [r,g]
    if k ≤ x.val then paid.run call (rest.setAll [a,b] [[q+1],[Felt.ofNat' (x.val-k)]])
    else low.run call (rest.setAll [u,v] [[q+1],[x]])
  blind := by
    intro call V W same
    rw [same hr rfl,same hg rfl]
    dsimp only
    split
    · exact paid.blind call (Agree.setAll (same.drop [r,g]) (by rfl))
    · exact low.blind call (Agree.setAll (same.drop [r,g]) (by rfl))
  valid := by
    intro n call prev start V state cap
    obtain ⟨x,read,small,live⟩ := state.owner hg
    obtain ⟨_,rc,shape⟩ := state.fit r _ hr
    cases shape with | @cons _ _ q _ _ last =>
    cases last
    rw [rc,read]
    have pre : (withdrawGas k).pre [[q],[x]] := ⟨_,_,rfl,by omega⟩
    have get : V.get [r,g] = some [[q],[x]] := by simp [Env.get,rc,read]
    change Correct _ _ _ _ _ (if k ≤ x.val then _ else _)
    split
    · rename_i enough
      let y := Felt.ofNat' (x.val-k)
      have eq : y.val = x.val - k := by
        rw [show y = Felt.ofNat' _ from rfl,Felt.val_ofNat',Nat.mod_eq_of_lt (Nat.lt_trans
          (Nat.lt_of_le_of_lt (Nat.sub_le ..) small) (by decide))]
      let ys := [[q+1],[y]]
      have ok : Typed [scalar .rc,scalar .gas] ys :=
        .cons (.cons trivial .nil) (.cons (.cons (show y.val < 2^64 by omega) .nil) .nil)
      have next := paid.valid prev (start := start) (V := (V.drop [r,g]).setAll [a,b] ys)
        ⟨(state.fit.drop [r,g]).setAll [a,b] ok,state.funded,⟨y,by simp [ys,Env.setAll,Env.find?_set],
          by rw [eq]; exact live.debit enough⟩⟩ cap
      exact next.before fun _ tail => .invoke (b := 0) (ys := ys) hp get
        (fun _ => ⟨pre,withdrawGas_det _,q,x,y,rfl,rfl,.inl ⟨rfl,enough,eq⟩⟩) rfl rfl tail
    · rename_i short
      let ys := [[q+1],[x]]
      have ok : Typed [scalar .rc,scalar .gas] ys :=
        .cons (.cons trivial .nil) (.cons (.cons small .nil) .nil)
      have next := low.valid prev (start := start) (V := (V.drop [r,g]).setAll [u,v] ys)
        ⟨(state.fit.drop [r,g]).setAll [u,v] ok,state.funded,⟨x,by simp [ys,Env.setAll,Env.find?_set],live⟩⟩ cap
      exact next.before fun _ tail => .invoke (b := 1) (ys := ys) hp get
        (fun _ => ⟨pre,withdrawGas_det _,q,x,x,rfl,rfl,.inr ⟨rfl,by omega,rfl⟩⟩) rfl rfl tail

/-- An actual successful return owns precisely the range pointer,
gas token and named success enum. -/
def Flow.ret {r x : Nat}
    (hp : P i = some (.ret [r,g,x])) (hr : T.find? r = some (scalar .rc))
    (hg : T.find? g = some (scalar .gas)) (hx : T.find? x = some (successTy s.id s.data))
    (budget : d ≤ s.room) : Flow P book s i T g d where
  run _ V := ⟨part ((V.find? r).getD []) 0,part ((V.find? g).getD []) 0,
    .success [(V.find? x).getD []]⟩
  blind := by
    intro call V W same
    rw [same hr rfl,same hg rfl,same hx rfl]
  valid := by
    intro _ _ _ _ _ state _
    exact (Charged.Flow.ret hp hr hg hx budget).valid state

end HairyCairoSpec.Refine.Charged.Network
