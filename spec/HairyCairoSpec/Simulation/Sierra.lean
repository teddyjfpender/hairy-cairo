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

/-- The Sierra level. `enforced` and `reference` restrict the context. `reference` is HONEST
ONLY. -/
def sierraMachine (legal : Q → Prop) (code : Q → Nat → Option PStmt)
    (entry : Q → I → Nat × Env Sierra.Value) (enforced reference : Q → I → RunContext → Prop)
    (sub : ∀ {q i H}, reference q i H → enforced q i H) (emit : Q → State → State → List E)
    (decode : Q → List Sierra.Value → R → Prop) : Machine Q I E R where
  State := State
  Choice := RunContext
  admissible := legal
  accepts := enforced
  honest := reference
  honest_accepts := sub
  start q i _ s := s = .running (entry q i).1 (entry q i).2 []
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

/-- On programs covered by the all-path pass, finished small-step runs are the big-step returns. -/
theorem sierra_returns {i V} (tree : AllPaths P H i V) (r : R) :
    (∃ n es, (sierra P H emit decode).Completes n (.running i V []) ⟨es, r⟩) ↔
      ∃ vs, Returns P H i V vs ∧ decode vs r := by
  constructor
  · rintro ⟨n, es, _, p, vs, rfl, d⟩
    exact ⟨vs, (replies tree).mp (sierra_reaches.mp ⟨n, es, p⟩), d⟩
  · rintro ⟨vs, h, d⟩
    obtain ⟨n, es, p⟩ := sierra_reaches (emit := emit) (decode := decode).mpr
      ((replies tree).mpr h)
    exact ⟨n, es, _, p, vs, rfl, d⟩

end HairyCairoSpec.Simulation
