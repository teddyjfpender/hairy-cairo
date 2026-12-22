import HairyCairoSpec.Simulation.Machine
import HairyCairoSpec.Refine.ExecutionTree

/-! # Sierra as a machine

The states and moves are those of `Refine.SierraSteps`. The heap in `RunContext` is the prover's
memory, so Sierra is an adversarial level: the context is a `Choice`. Allocation leaves the
address open, so the machine is not deterministic even in one context (`Controls`).
-/

namespace HairyCairoSpec.Simulation

open Sierra Refine Refine.SierraSteps

variable {Q I E R : Type}

/-- Sierra in one context. `emit` gives the events of a move. `decode` splits the returned values
into outcomes such as return and panic. An undecodable reply is stuck, not an outcome. -/
def sierra (P : Nat → Option PStmt) (H : RunContext) (emit : State → State → List E)
    (decode : List Sierra.Value → R → Prop) : Lts State E R where
  step s e t := e = emit s t ∧ SierraSteps.Step P H s t
  final s r := ∃ vs, s = .reply vs [] ∧ decode vs r
  halted := by rintro s r e t ⟨_, rfl, _⟩ ⟨_, h⟩; cases h

/-- What each invocation shows: a function of the context, the statement, the inputs, the branch and
the outputs. The context is needed because event data lies in the heap. -/
abbrev Events (E : Type) :=
  RunContext → Nat → List Sierra.Value → Nat → List Sierra.Value → List E

/-- The events of a move. Only invocations have any. -/
def Events.sierra (ev : Events E) (P : Nat → Option PStmt) (H : RunContext) :
    State → State → List E
  | .running i V _, .select _ b _ outs _ =>
    match P i with
    | some (.invoke _ args _) => match V.get args with
      | some ins => ev H i ins b outs
      | none => []
    | _ => []
  | _, _ => []

/-- The Sierra level. `enforced` and `reference` restrict the context. `reference` is HONEST
ONLY. An invocation without an entry has no start. Events and outcomes may read the heap of the
run, since event data and panic data are arrays. -/
def sierraMachine (legal : Q → Prop) (code : Q → Nat → Option PStmt)
    (entry : Q → I → Option (Nat × Env Sierra.Value))
    (enforced reference : Q → I → RunContext → Prop)
    (sub : ∀ {q i H}, reference q i H → enforced q i H)
    (emit : Q → RunContext → State → State → List E)
    (decode : Q → RunContext → List Sierra.Value → R → Prop) : Machine Q I E R where
  State := State
  Choice := RunContext
  admissible := legal
  accepts := enforced
  honest := reference
  honest_accepts := sub
  start q i _ s := ∃ e, entry q i = some e ∧ s = .running e.1 e.2 []
  sys q _ H := sierra (code q) H (emit q H) (decode q H)

variable {P : Nat → Option PStmt} {H : RunContext} {emit : State → State → List E}
  {decode : List Sierra.Value → R → Prop}

theorem sierra_reaches {s t} :
    (∃ n es, (sierra P H emit decode).Steps n s es t) ↔ Reaches P H s t := by
  constructor
  · rintro ⟨n, es, h⟩
    induction h with
    | refl => exact .refl
    | cons a _ ih => exact .cons a.2 ih
  · intro h
    induction h with
    | refl => exact ⟨0, [], .refl _⟩
    | cons a _ ih => obtain ⟨n, es, p⟩ := ih; exact ⟨n + 1, _, .cons ⟨rfl, a⟩ p⟩

/-- The existing all-path result gives safety and termination, if every permitted result can be
decoded. -/
theorem sierra_settles {Q' : List Sierra.Value → Prop} {s} (h : Finishes P H Q' s)
    (total : ∀ vs, Q' vs → ∃ r, decode vs r) :
    (sierra P H emit decode).Safe s ∧ (sierra P H emit decode).Terminates s := by
  constructor
  · intro n es t p st
    rcases h.progress (sierra_reaches.mp ⟨n, es, p⟩) with ⟨vs, rfl, q⟩ | ⟨u, a⟩
    · obtain ⟨r, d⟩ := total vs q; exact st.1 r ⟨vs, rfl, d⟩
    · exact st.2 _ u ⟨rfl, a⟩
  · clear total
    induction h with
    | done => exact .intro _ fun _ ⟨_, _, a⟩ => nomatch a
    | more _ _ ih => exact .intro _ fun t ⟨_, _, a⟩ => ih t a

/-! ## Agreement with the big-step relations

`Returns` and `IllTyped` say nothing about a program that gets stuck or runs for ever. The
small-step system agrees with them wherever they speak, for every program and without evidence
that all paths finish. -/

/-- The next statement would apply an operation outside its typing precondition. This is the
failure that `IllTyped` reports. -/
def IllAt (P : Nat → Option PStmt) (H : RunContext) : State → Prop
  | .running i V _ => ∃ sem args brs vals, P i = some (.invoke sem args brs) ∧
      V.get args = some vals ∧ ¬ (sem H).pre vals
  | _ => False

theorem IllAt.stuck {s : State} (h : IllAt P H s) : (sierra P H emit decode).Stuck s := by
  cases s with
  | running i V k =>
    obtain ⟨sem, args, brs, vals, hp, hv, bad⟩ := h
    refine ⟨fun _ => nofun, ?_⟩
    rintro e t ⟨_, a⟩
    cases a with
    | invoke p v pre _ =>
      cases Option.some.inj (p.symm.trans hp)
      cases Option.some.inj (v.symm.trans hv)
      exact bad pre
    | _ => simp_all
  | _ => exact h.elim

/-- A run from an activation to a finished or ill-typed state either stays in the activation, which
is then ill-typed, or completes it. -/
private theorem split : ∀ n {i V k es t}, (sierra P H emit decode).Steps n (.running i V k) es t →
    (IllAt P H t ∨ ∃ vs, t = .reply vs []) → (IllAt P H t ∧ IllTyped P H i V) ∨
      ∃ vs m es', m < n ∧ Returns P H i V vs ∧
        (sierra P H emit decode).Steps m (.reply vs k) es' t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i V k es t run goal
  cases run with
  | refl =>
    rcases goal with h | ⟨_, h⟩
    · have ⟨_, _, _, _, hp, hv, bad⟩ := h
      exact .inl ⟨h, .here hp hv bad⟩
    · cases h
  | @cons n _ _ _ _ _ a run =>
    rcases a with ⟨_, a⟩
    cases a with
    | ret hp hv => exact .inr ⟨_, n, _, Nat.lt_succ_self n, .ret hp hv, run⟩
    | invoke hp hv pre rel =>
      cases run with
      | refl => rcases goal with h | ⟨_, h⟩ <;> cases h
      | @cons n _ _ _ _ _ a run =>
        rcases a with ⟨_, a⟩
        cases a with
        | select br len =>
        rcases ih n (by omega) run goal with ⟨h, bad⟩ | ⟨vs, m, _, lt, ret, rest⟩
        · exact .inl ⟨h, .invoke hp hv pre rel br len bad⟩
        · exact .inr ⟨vs, m, _, by omega, .invoke hp hv pre rel br len ret, rest⟩
    | call hp hv =>
      rcases ih n (by omega) run goal with ⟨h, bad⟩ | ⟨rets, m, _, lt, inner, rest⟩
      · exact .inl ⟨h, .callIn hp hv bad⟩
      · cases rest with
        | refl => rcases goal with h | ⟨_, h⟩ <;> cases h
        | @cons m _ _ _ _ _ a rest =>
          rcases a with ⟨_, a⟩
          cases a with
          | resume len =>
          rcases ih m (by omega) rest goal with ⟨h, bad⟩ | ⟨vs, l, _, lt', outer, rest⟩
          · exact .inl ⟨h, .callRet hp hv inner len bad⟩
          · exact .inr ⟨vs, l, _, by omega, .call hp hv inner len outer, rest⟩

/-- Finished small-step runs are exactly the big-step returns. -/
theorem sierra_returns {i V} (r : R) :
    (∃ n es, (sierra P H emit decode).Completes n (.running i V []) ⟨es, r⟩) ↔
      ∃ vs, Returns P H i V vs ∧ decode vs r := by
  constructor
  · rintro ⟨n, es, _, p, vs, rfl, d⟩
    rcases split n p (.inr ⟨vs, rfl⟩) with ⟨h, _⟩ | ⟨vs', m, _, _, ret, rest⟩
    · exact h.elim
    · cases rest with
      | refl => exact ⟨vs, ret, d⟩
      | cons a _ => rcases a with ⟨_, a⟩; cases a
  · rintro ⟨vs, h, d⟩
    obtain ⟨n, es, p⟩ := sierra_reaches (emit := emit) (decode := decode).mpr (realize h [])
    exact ⟨n, es, _, p, vs, rfl, d⟩

private theorem ill_reaches {i V} (h : IllTyped P H i V) (k : List Frame) :
    ∃ t, Reaches P H (.running i V k) t ∧ IllAt P H t := by
  induction h generalizing k with
  | here hp hv bad => exact ⟨_, .refl, _, _, _, _, hp, hv, bad⟩
  | invoke hp hv pre rel br len _ ih =>
    obtain ⟨t, p, bad⟩ := ih k
    exact ⟨t, .cons (.invoke hp hv pre rel) (.cons (.select br len) p), bad⟩
  | callIn hp hv _ ih =>
    obtain ⟨t, p, bad⟩ := ih _
    exact ⟨t, .cons (.call hp hv) p, bad⟩
  | callRet hp hv ret len _ ih =>
    obtain ⟨t, p, bad⟩ := ih k
    exact ⟨t, .cons (.call hp hv) ((realize ret _).trans (.cons (.resume len) p)), bad⟩

/-- `IllTyped` is reachability of an ill-typed application, at any call depth. -/
theorem sierra_ill {i V} : IllTyped P H i V ↔
    ∃ n es t, (sierra P H emit decode).Steps n (.running i V []) es t ∧ IllAt P H t := by
  constructor
  · intro h
    obtain ⟨t, p, bad⟩ := ill_reaches h []
    obtain ⟨n, es, p⟩ := sierra_reaches (emit := emit) (decode := decode).mpr p
    exact ⟨n, es, t, p, bad⟩
  · rintro ⟨n, es, t, p, bad⟩
    rcases split n p (.inl bad) with ⟨_, h⟩ | ⟨vs, m, _, _, _, rest⟩
    · exact h
    · cases rest with
      | refl => exact bad.elim
      | cons a _ => rcases a with ⟨_, a⟩; cases a

end HairyCairoSpec.Simulation
