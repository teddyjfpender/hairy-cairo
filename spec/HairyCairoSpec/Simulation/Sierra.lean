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

/-- What each invocation shows: a function of the statement, the inputs, the branch and the outputs.
It cannot read the heap. `arrayAppend` does not relate the appended value to a cell, so the heap says
nothing about what the program wrote (`ControlsRelocate.any_data`). -/
abbrev Events (E : Type) := Nat → List Sierra.Value → Nat → List Sierra.Value → List E

/-- The events of a move. Only invocations have any. -/
def Events.sierra (ev : Events E) (P : Nat → Option PStmt) : State → State → List E
  | .running i V _, .select _ b _ outs _ =>
    match P i with
    | some (.invoke _ args _) => match V.get args with
      | some ins => ev i ins b outs
      | none => []
    | _ => []
  | _, _ => []

/-- The Sierra level. `enforced` and `reference` restrict the context. `reference` is HONEST
ONLY. An invocation without an entry has no start.

Events and outcomes see returned cells only. An array is seen as its two pointers, never its
contents: panic data and event payloads are NOT observed at this level. -/
def sierraMachine (legal : Q → Prop) (code : Q → Nat → Option PStmt)
    (entry : Q → I → Option (Nat × Env Sierra.Value))
    (enforced reference : Q → I → RunContext → Prop)
    (sub : ∀ {q i H}, reference q i H → enforced q i H)
    (emit : Q → State → State → List E) (decode : Q → List Sierra.Value → R → Prop) : Machine Q I E R where
  State := State
  Choice := RunContext
  admissible := legal
  accepts := enforced
  honest := reference
  honest_accepts := sub
  start q i _ s := ∃ e, entry q i = some e ∧ s = .running e.1 e.2 []
  sys q _ H := sierra (code q) H (emit q) (decode q)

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

/-- Safety and termination together are the existing `Finishes`. -/
theorem sierra_finishes {s} (total : ∀ vs, ∃ r, decode vs r) :
    (sierra P H emit decode).Safe s ∧ (sierra P H emit decode).Terminates s ↔
      Finishes P H (fun _ => True) s := by
  refine ⟨fun h => ?_, fun h => sierra_settles h fun vs _ => total vs⟩
  obtain ⟨safe, fin⟩ := h
  induction fin with
  | intro s _ ih =>
    by_cases stop : ∃ r, (sierra P H emit decode).final s r
    · obtain ⟨_, vs, rfl, _⟩ := stop; exact .done trivial
    · have go : ∃ t, SierraSteps.Step P H s t := Classical.byContradiction fun no =>
        safe 0 [] s (.refl s) ⟨fun r f => stop ⟨r, f⟩, fun _ t a => no ⟨t, a.2⟩⟩
      exact .more go fun t a => ih t ⟨_, rfl, a⟩ (safe.after (.one ⟨rfl, a⟩))

/-- **The machine in big-step terms**, for a level without events: results are `Returns` in an
accepted context, and an honest failure is a context in which some path does not finish. A
definition of Sierra semantics by these two clauses is therefore this machine. -/
theorem sierraMachine_meaning {legal : Q → Prop} {code : Q → Nat → Option PStmt}
    {entry : Q → I → Option (Nat × Env Sierra.Value)} {enforced reference : Q → I → RunContext → Prop}
    {sub : ∀ {q i H}, reference q i H → enforced q i H} {emit : Q → State → State → List E}
    {decode : Q → List Sierra.Value → R → Prop} {q : Q} {i : I} {e : Nat × Env Sierra.Value}
    (invoked : entry q i = some e) (mute : ∀ s t, emit q s t = [])
    (total : ∀ vs, ∃ r, decode q vs r) :
    let m := (sierraMachine legal code entry enforced reference sub emit decode).semantics
    (∀ es r, m.possible q i (es, r) ↔
      es = [] ∧ ∃ H vs, enforced q i H ∧ Returns (code q) H e.1 e.2 vs ∧ decode q vs r) ∧
    (m.honest q i none ↔
      ∃ H, reference q i H ∧ ¬ Finishes (code q) H (fun _ => True) (.running e.1 e.2 [])) := by
  have quiet {H n s es t} (h : (sierra (code q) H (emit q) (decode q)).Steps n s es t) : es = [] := by
    induction h with
    | refl => rfl
    | cons a _ ih => rw [a.1, ih, mute]; rfl
  refine ⟨fun es r => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨H, _, n, hH, ⟨_, h, rfl⟩, run⟩
    cases invoked.symm.trans h
    obtain ⟨vs, ret, d⟩ := (sierra_returns r).mp ⟨n, es, run⟩
    obtain ⟨_, steps, _⟩ := run
    exact ⟨quiet steps, H, vs, hH, ret, d⟩
  · rintro ⟨rfl, H, vs, hH, ret, d⟩
    obtain ⟨n, es, run⟩ := (sierra_returns (emit := emit q) r).mpr ⟨vs, ret, d⟩
    obtain ⟨_, steps, _⟩ := id run
    obtain rfl := quiet steps
    exact ⟨H, _, n, hH, ⟨e, invoked, rfl⟩, run⟩
  · rintro ⟨H, hH, none | ⟨_, ⟨_, h, rfl⟩, bad⟩⟩
    · exact (none _ ⟨e, invoked, rfl⟩).elim
    · cases invoked.symm.trans h
      exact ⟨H, hH, fun fin => bad ((sierra_finishes total).mpr fin)⟩
  · rintro ⟨H, hH, bad⟩
    exact ⟨H, hH, .inr ⟨_, ⟨e, invoked, rfl⟩, fun ok => bad ((sierra_finishes total).mp ok)⟩⟩

end HairyCairoSpec.Simulation
