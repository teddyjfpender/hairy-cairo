import HairyCairoSpec.Refine.AutomaticOutcome

/-! # Compositional proof steps for exact Sierra return families -/

namespace HairyCairoSpec.Refine.TypedFlow.OutcomeSteps

open Sierra

/-- One fallthrough with exact input and output bindings. -/
def Next (P : Nat → Option PStmt) (i : Nat) (s : LibfuncSem) (args xs : List Nat) : Prop :=
  P i = some (.invoke (fun _ => s) args [(i+1,xs)])

/-- The exact helper and its shared allocation procedure. -/
def Payload (P : Nat → Option PStmt) (entry maker : Nat) (word : Int) : Prop :=
  Next P entry (felt252Const word) [] [0] ∧
  Next P (entry+1) identity [0] [0] ∧
  P (entry+2) = some (.call maker [0] [0] [1]) ∧
  P (entry+3) = some (.ret [1]) ∧ MakePayload P maker 0 1 2 3 4

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
  {out : Outcome} {args xs : List Nat} {ins vs : List Value}

theorem step {s : LibfuncSem} {ys : List Value}
    (hp : Next P i s args xs) (hv : V.get args = some ins)
    (pre : s.pre ins) (det : s.Deterministic) (rel : s.rel 0 ins ys)
    (len : ys.length = xs.length)
    (tail : Family P H (i+1) ((V.drop args).setAll xs ys) out) : Family P H i V out :=
  .invoke hp hv pre det rel rfl len tail

theorem align (hp : Next P i nothing [] [])
    (tail : Family P H (i+1) (V.drop []) out) : Family P H i V out :=
  step (ins := []) (ys := []) hp rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl tail

theorem keep {x y : Nat} {v : Value} (hp : Next P i identity [x] [y])
    (hv : V.get [x] = some [v]) (tail : Family P H (i+1) ((V.drop [x]).set y v) out) :
    Family P H i V out :=
  step (ys := [v]) hp hv ⟨v,rfl⟩ identity_det ⟨rfl,v,rfl,rfl⟩ rfl tail

theorem copyStep {x a b : Nat} {v : Value} (hp : Next P i duplicate [x] [a,b])
    (hv : V.get [x] = some [v])
    (tail : Family P H (i+1) (((V.drop [x]).set a v).set b v) out) : Family P H i V out :=
  step (ys := [v,v]) hp hv ⟨v,rfl⟩ duplicate_det ⟨rfl,v,rfl,rfl⟩ rfl tail

theorem castStep {x y : Nat} {v : Value} (hp : Next P i passthrough [x] [y])
    (hv : V.get [x] = some [v]) (tail : Family P H (i+1) ((V.drop [x]).set y v) out) :
    Family P H i V out :=
  step (ys := [v]) hp hv trivial passthrough_det ⟨rfl,rfl⟩ rfl tail

theorem discardStep {x : Nat} {v : Value} (hp : Next P i dropValue [x] [])
    (hv : V.get [x] = some [v]) (tail : Family P H (i+1) (V.drop [x]) out) :
    Family P H i V out :=
  step (ys := []) hp hv ⟨v,rfl⟩ dropValue_det ⟨rfl,⟨v,rfl⟩,rfl⟩ rfl tail

theorem immediateStep {k : Int} {x : Nat} (hp : Next P i (felt252Const k) [] [x])
    (tail : Family P H (i+1) ((V.drop []).set x [Felt.ofInt k]) out) : Family P H i V out :=
  step (ins := []) (ys := [[Felt.ofInt k]]) hp rfl rfl (felt252Const_det _) ⟨rfl,rfl,rfl⟩ rfl tail

theorem finish (hp : P i = some (.ret args)) (hv : V.get args = some vs) :
    Family P H i V (.success vs) := by
  have t : Total P H i V vs := .ret hp hv
  exact ⟨t.allPaths, fun ys => by simp [Outcome.render]; exact ⟨t.unique,by rintro rfl; exact t.returns⟩⟩

theorem Payload.family {entry helper : Nat} {word : Int} (h : Payload P entry helper word) : Family P H entry [] .payload := by
  obtain ⟨code,store,call,ret,maker⟩ := h
  refine immediateStep code (keep (v := [Felt.ofInt word]) store rfl ?_)
  refine Family.call (vals := [[Felt.ofInt word]]) (ret := .payload) call rfl
    (maker.family (v := Felt.ofInt word) rfl) (fun _ => rfl) ?_
  exact fun _ => .ret ret rfl

/-- A one-cell panic preserves both addresses and the exact range pointer. -/
theorem terminal {entry helper r x y : Nat} {word : Int} {q : Felt}
    (call : P i = some (.call entry [] [] [x])) (callee : Payload P entry helper word)
    (wrap : Wrap P (i+1) x y 0 (some r)) : Family P H i [(r,[q])] (.failure (some q) 0) := by
  refine Family.call (vals := []) call rfl callee.family (fun _ => rfl) ?_
  intro ptr
  have typed : Typed [scalar .rc] [[q]] := .cons (.cons trivial .nil) .nil
  have done := wrap.total (H := H) (V := [(r,[q])]) (typed.env [r]) ptr
  change Total P H _ _ (Outcome.failure (some (part ((Env.find? [(r,[q])] r).getD []) 0)) 0
    |>.render ptr) at done
  simp [Env.find?, part] at done
  exact done

/-- An unconditional jump does not alter the environment. -/
theorem jump {j : Nat} (hp : P i = some (.invoke (fun _ => nothing) [] [(j,[])]))
    (tail : Family P H j (V.drop []) out) : Family P H i V out :=
  Family.invoke (vals := []) (ys := []) hp rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl rfl tail

end HairyCairoSpec.Refine.TypedFlow.OutcomeSteps
