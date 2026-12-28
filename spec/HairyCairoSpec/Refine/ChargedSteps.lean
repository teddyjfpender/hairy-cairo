import HairyCairoSpec.Refine.Charged
import HairyCairoSpec.Refine.MathRedeposit

/-! # Linear gas transfer and ordinary typed steps inside a charged round -/

namespace HairyCairoSpec.Refine.Charged

open Sierra TypedFlow Math.Charged

variable {P : Nat → Option PStmt} {s : Signature} {i g k : Nat} {d : Int}
  {T : Env Ty} {V : Env Value} {args xs : List Nat} {ts : List Ty}
  {brs : List (Nat × List Nat)} {sigs : List (List Ty)} {start : Nat}

private theorem find_after {xs : List Nat} {vs : List Value}
    (h : g ∉ xs) : (V.setAll xs vs).find? g = V.find? g := by
  induction xs generalizing V vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons a vs =>
      simp only [List.mem_cons,not_or] at h
      rw [Env.setAll,ih h.2,Env.find?_set,ite_eq_right h.1]

/-- The second actual parameter is the unique declared gas binding. -/
theorem initial {r : Nat} {ps : List Nat} {ins : List Ty} (tail : g ∉ ps)
    (params : s.ps = r :: g :: ps) (types : s.ins = scalar .rc :: scalar .gas :: ins)
    (vs : List Value) (legal : Legal s vs) :
    ∃ x, (Env.ofList s.ps vs).find? g = some [x] ∧ x.val = counter vs := by
  have ok := legal.1
  rw [types] at ok
  obtain ⟨q,_,rfl,_,h⟩ := takeCell ok
  obtain ⟨x,rest,rfl,_,_⟩ := takeCell h
  refine ⟨x,?_,rfl⟩
  rw [params,Env.ofList,Env.setAll,Env.setAll,find_after tail]
  simp [Env.find?_set]

theorem State.ordinary (st : State s start T g d V) {vs : List Value}
    (fresh : g ∉ xs) (ok : Typed ts vs) :
    State s start (T.setAll xs ts) g d (V.setAll xs vs) :=
  ⟨st.fit.setAll xs ok,st.funded,by rw [find_after fresh]; exact st.live⟩

theorem State.drop (st : State s start T g d V) (h : g ∉ args) :
    State s start (T.drop args) g d (V.drop args) :=
  ⟨st.fit.drop _,st.funded,by simpa [Env.find?_drop,h] using st.live⟩

/-- Every declared successor has a checked round, not merely the
successor reached by any particular sampled input. -/
structure Arms (P : Nat → Option PStmt) (s : Signature) (T : Env Ty) (g : Nat) (d : Int)
    (brs : List (Nat × List Nat)) (sigs : List (List Ty)) where
  /-- Choose the next action. -/
  run : Nat → Env Value → List Value → Exit
  /-- Full typing and exact control flow at each branch. -/
  valid : ∀ {b ts start V ys}, sigs[b]? = some ts → State s start T g d V → Typed ts ys →
    ∃ t xs, brs[b]? = some (t,xs) ∧ ys.length = xs.length ∧
      Exit.Sound P s start t (V.setAll xs ys) (run b V ys)

/-- Exact empty suffix. -/
def Arms.nil : Arms P s T g d [] [] where
  run _ _ _ := .again []
  valid := by intro b _ _ _ _ h; cases b <;> cases h

/-- Each successor may bind only fresh non-gas results. -/
def Arms.cons {t : Nat} (len : ts.length = xs.length) (fresh : g ∉ xs)
    (first : Flow P s t (T.setAll xs ts) g d) (tail : Arms P s T g d brs sigs) :
    Arms P s T g d ((t,xs)::brs) (ts::sigs) where
  run b V ys := match b with
    | 0 => first.run (V.setAll xs ys)
    | n+1 => tail.run n V ys
  valid := by
    rintro (_ | b) _ start V ys hb state typed
    · cases hb
      exact ⟨_,_,rfl,typed.length.trans len,first.valid (state.ordinary fresh typed)⟩
    · exact tail.valid hb state typed

/-- Ordinary instructions reuse their existing dependent rules. They may
neither consume nor shadow the current gas binding. -/
def Flow.invoke {sem : ExecSem} (hp : P i = some (.invoke sem args brs)) (r : Rule sem)
    (types : T.get args = some r.inputs) (free : g ∉ args)
    (arms : Arms P s (T.drop args) g d brs r.outputs) : Flow P s i T g d where
  run V :=
    let o := r.eval ((V.get args).getD [])
    arms.run o.1 (V.drop args) o.2
  valid := by
    intro start V state
    obtain ⟨vs,hv,ok⟩ := state.fit.get types
    rw [hv]
    obtain ⟨_,hb,hy,step⟩ := r.valid vs ok
    obtain ⟨_,_,br,len,next⟩ := arms.valid hb (state.drop free) hy
    exact next.before fun _ tail => .invoke hp hv step br len tail

theorem State.owner (state : State s start T g d V)
    (ht : T.find? g = some (scalar .gas)) :
    ∃ x, V.find? g = some [x] ∧ x.val < 2^64 ∧ Within start d x.val := by
  obtain ⟨x,read,live⟩ := state.live
  obtain ⟨v,got,ok⟩ := state.fit g _ ht
  rw [read] at got
  cases got
  cases ok with | cons h _ => exact ⟨x,read,h,live⟩

/-- The range pointer and the owned gas, as an operation on both reads them. -/
theorem State.tokens {r : Nat} (state : State s start T g d V) (hr : T.find? r = some (scalar .rc))
    (hg : T.find? g = some (scalar .gas)) : ∃ q x, V.find? r = some [q] ∧ V.find? g = some [x] ∧
      x.val < 2^64 ∧ Within start d x.val := by
  obtain ⟨x,read,small,live⟩ := state.owner hg
  obtain ⟨_,rc,shape⟩ := state.fit r _ hr
  cases shape with | @cons _ _ q _ _ last =>
  cases last
  exact ⟨q,x,rc,read,small,live⟩

/-- A withdrawal that succeeds, and the owner that it leaves. -/
theorem State.debited {r a b k : Nat} {q x : Felt} (state : State s start T g d V) (small : x.val < 2^64)
    (live : Within start d x.val) (enough : k ≤ x.val) :
    let left := Felt.ofNat' (x.val-k)
    State s start ((T.drop [r,g]).setAll [a,b] [scalar .rc,scalar .gas]) b (d-k)
      ((V.drop [r,g]).setAll [a,b] [[q+1],[left]]) ∧
    (withdrawGas k).rel 0 [[q],[x]] [[q+1],[left]] := by
  intro left
  have eq : left.val = x.val - k := by
    rw [Felt.val_ofNat',Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le ..) small) (by decide))]
  have ok : Typed [scalar .rc,scalar .gas] [[q+1],[left]] :=
    .cons (.cons trivial .nil) (.cons (.cons (show left.val < 2^64 by omega) .nil) .nil)
  exact ⟨⟨(state.fit.drop [r,g]).setAll [a,b] ok,state.funded,left,by simp [Env.setAll,Env.find?_set],
    by rw [eq]; exact live.debit enough⟩,q,x,_,rfl,rfl,.inl ⟨rfl,enough,eq⟩⟩

/-- A withdrawal that fails keeps the gas. -/
theorem State.refused {r a b k : Nat} {q x : Felt} (state : State s start T g d V) (small : x.val < 2^64)
    (live : Within start d x.val) (short : ¬ k ≤ x.val) :
    State s start ((T.drop [r,g]).setAll [a,b] [scalar .rc,scalar .gas]) b d
      ((V.drop [r,g]).setAll [a,b] [[q+1],[x]]) ∧
    (withdrawGas k).rel 1 [[q],[x]] [[q+1],[x]] :=
  ⟨⟨(state.fit.drop [r,g]).setAll [a,b] (.cons (.cons trivial .nil) (.cons (.cons small .nil) .nil)),
    state.funded,x,by simp [Env.setAll,Env.find?_set],live⟩,q,x,x,rfl,rfl,.inr ⟨rfl,by omega,rfl⟩⟩

/-- A store moves the same gas, with no change to the credit bound. -/
def Flow.store {y : Nat} (hp : OutcomeSteps.Next P i identity [g] [y])
    (ht : T.find? g = some (scalar .gas))
    (tail : Flow P s (i+1) ((T.drop [g]).set y (scalar .gas)) y d) : Flow P s i T g d where
  run V := tail.run ((V.drop [g]).set y ((V.find? g).getD []))
  valid := by
    intro start V state
    obtain ⟨x,read,small,live⟩ := state.owner ht
    rw [read]
    have typed : Typed [scalar .gas] [[x]] := .cons (.cons small .nil) .nil
    have next := tail.valid (start := start) (V := (V.drop [g]).set y [x])
      ⟨(state.fit.drop [g]).setAll [y] typed,state.funded,⟨x,by simp [Env.find?_set],live⟩⟩
    exact next.before fun _ after => .invoke (b := 0) (vals := [[x]]) (ys := [[x]])
      hp (by simp [Env.get,read]) (fun _ => ⟨⟨_,rfl⟩,identity_det,rfl,_,rfl,rfl⟩) rfl rfl after

/-- Even an apparently harmless positive refund requires the proved
headroom. The new gas value is exact in the integers. -/
def Flow.credit {y : Nat} (hp : OutcomeSteps.Next P i (redepositGas k) [g] [y])
    (ht : T.find? g = some (scalar .gas)) (fund : d + k ≤ s.room)
    (tail : Flow P s (i+1) ((T.drop [g]).set y (scalar .gas)) y (d+k)) : Flow P s i T g d where
  run V :=
    let x := part ((V.find? g).getD []) 0
    tail.run ((V.drop [g]).set y [x + Felt.ofNat' k])
  valid := by
    intro start V state
    obtain ⟨x,read,_,live⟩ := state.owner ht
    obtain ⟨room,bound⟩ := live.credit state.funded fund
    have eq : (x + Felt.ofNat' k).val = x.val + k := (MathRedeposit.no_wrap room).1
    have typed : Typed [scalar .gas] [[x + Felt.ofNat' k]] :=
      .cons (.cons (show (x + Felt.ofNat' k).val < 2^64 by omega) .nil) .nil
    rw [read]
    have next := tail.valid (start := start) (V := (V.drop [g]).set y [x + Felt.ofNat' k])
      ⟨(state.fit.drop [g]).setAll [y] typed,state.funded,
        ⟨x + Felt.ofNat' k,by simp [Env.find?_set],by rw [eq]; exact bound⟩⟩
    exact next.before fun _ after => .invoke (b := 0) (vals := [[x]]) (ys := [[x + Felt.ofNat' k]])
      hp (by simp [Env.get,read]) (fun _ => ⟨⟨_,rfl⟩,redepositGas_det k,rfl,_,rfl,rfl⟩) rfl rfl after

/-- Withdraw the solved constant. Success decreases the available budget,
failure preserves the full counter, and both consume one range check. -/
def Flow.debit {r a b j u v : Nat}
    (hp : P i = some (.invoke (fun _ => withdrawGas k) [r,g] [(i+1,[a,b]),(j,[u,v])]))
    (hr : T.find? r = some (scalar .rc)) (hg : T.find? g = some (scalar .gas))
    (paid : Flow P s (i+1) ((T.drop [r,g]).setAll [a,b] [scalar .rc,scalar .gas]) b (d-k))
    (low : Flow P s j ((T.drop [r,g]).setAll [u,v] [scalar .rc,scalar .gas]) v d) :
    Flow P s i T g d where
  run V :=
    let q := part ((V.find? r).getD []) 0
    let x := part ((V.find? g).getD []) 0
    let rest := V.drop [r,g]
    if k ≤ x.val then paid.run (rest.setAll [a,b] [[q+1],[Felt.ofNat' (x.val-k)]])
    else low.run (rest.setAll [u,v] [[q+1],[x]])
  valid := by
    intro start V state
    obtain ⟨q,x,rc,read,small,live⟩ := state.tokens hr hg
    rw [rc,read]
    have pre : (withdrawGas k).pre [[q],[x]] := ⟨_,_,rfl,by omega⟩
    have get : V.get [r,g] = some [[q],[x]] := by simp [Env.get,rc,read]
    change Exit.Sound _ _ _ _ _ (if k ≤ x.val then _ else _)
    split
    · rename_i enough
      obtain ⟨after,rel⟩ := state.debited (r := r) (a := a) (b := b) (q := q) small live enough
      exact (paid.valid after).before fun _ tail =>
        .invoke (b := 0) hp get (fun _ => ⟨pre,withdrawGas_det _,rel⟩) rfl rfl tail
    · rename_i short
      obtain ⟨after,rel⟩ := state.refused (r := r) (a := u) (b := v) (q := q) small live short
      exact (low.valid after).before fun _ tail =>
        .invoke (b := 1) hp get (fun _ => ⟨pre,withdrawGas_det _,rel⟩) rfl rfl tail

/-- An actual successful return owns precisely the range pointer,
gas token and named success enum. -/
def Flow.ret {r x : Nat}
    (hp : P i = some (.ret [r,g,x])) (hr : T.find? r = some (scalar .rc))
    (hg : T.find? g = some (scalar .gas)) (hx : T.find? x = some (successTy s.id s.data))
    (budget : d ≤ s.room) : Flow P s i T g d where
  run V := .done ⟨part ((V.find? r).getD []) 0,part ((V.find? g).getD []) 0,
    .success [(V.find? x).getD []]⟩
  valid := by
    intro start V state
    obtain ⟨q,gas,rc,read,small,live⟩ := state.tokens hr hg
    obtain ⟨v,raw,ok⟩ := state.fit x _ hx
    rw [rc,read,raw]
    have next : ∀ H, Family P H i V (.success [[q],[gas],v]) :=
      fun _ => OutcomeSteps.finish hp (by simp [Env.get,rc,read,raw])
    exact ⟨⟨.cons ok .nil,small,live.returned budget⟩,.ofFamily next⟩

end HairyCairoSpec.Refine.Charged
