import HairyCairoSpec.Simulation.Transition

/-! # A language level and its induced source semantics

A machine separates what an accepted proof enforces about the prover's choice (`accepts`) from
what the reference prover does (`honest`). The induced `Source.Semantics` reports an honest
failure to start, a reachable stuck state and divergence all as `none`.
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Source

/-- One level: programs `P`, invocation contexts `I`, events `E`, outcomes `R`. The adversary
fixes `Choice` (for CASM the whole memory) before the run. -/
structure Machine (P I E R : Type) where
  /-- Configurations. -/
  State : Type
  /-- Everything the prover picks. -/
  Choice : Type
  /-- Static legality of a program. -/
  admissible : P → Prop
  /-- Exactly what acceptance enforces about a choice. Each conjunct is an assumption about the
  verifier and must be reviewed: too strong a predicate hides provers. -/
  accepts : P → I → Choice → Prop
  /-- HONEST ONLY. Choices the reference prover can make. All of them must be listed, since a
  narrow predicate hides stuck runs. -/
  honest : P → I → Choice → Prop
  /-- Honest proofs are accepted. -/
  honest_accepts : ∀ {p i w}, honest p i w → accepts p i w
  /-- Initial configurations. -/
  start : P → I → Choice → State → Prop
  /-- The transition system once the choice is fixed. -/
  sys : P → I → Choice → Lts State E R

namespace Machine

variable {P I E R : Type}

/-- A choice fails if it cannot start, can get stuck, or can run for ever. -/
def Fails (m : Machine P I E R) (p : P) (i : I) (w : m.Choice) : Prop :=
  (∀ s, ¬ m.start p i w s) ∨
    ∃ s, m.start p i w s ∧ ¬ ((m.sys p i w).Safe s ∧ (m.sys p i w).Terminates s)

/-- Why a choice fails. `honest … none` does not say which case it was. -/
inductive Failure (m : Machine P I E R) (p : P) (i : I) (w : m.Choice) : Prop
  /-- There is no initial configuration, for example because the function does not exist. -/
  | refused : (∀ s, ¬ m.start p i w s) → Failure m p i w
  /-- A run reaches a state that is neither final nor able to move. -/
  | stuck {s n es t} : m.start p i w s → (m.sys p i w).Steps n s es t → (m.sys p i w).Stuck t →
      Failure m p i w
  /-- A run goes on for ever. -/
  | diverges {s} : m.start p i w s → (m.sys p i w).Diverges s → Failure m p i w

/-- The failure clause contains these three cases and nothing else. -/
theorem fails_iff {m : Machine P I E R} {p : P} {i : I} {w : m.Choice} :
    m.Fails p i w ↔ m.Failure p i w := by
  constructor
  · rintro (none | ⟨s, st, bad⟩)
    · exact .refused none
    · by_cases safe : (m.sys p i w).Safe s
      · exact .diverges st (Lts.not_terminates.mp fun fin => bad ⟨safe, fin⟩)
      · obtain ⟨n, es, t, run, stuck⟩ : ∃ n es t, (m.sys p i w).Steps n s es t ∧
            (m.sys p i w).Stuck t := Classical.byContradiction fun no =>
          safe fun n es t run stuck => no ⟨n, es, t, run, stuck⟩
        exact .stuck st run stuck
  · rintro (none | ⟨st, run, stuck⟩ | ⟨st, run⟩)
    · exact .inl none
    · exact .inr ⟨_, st, fun ok => ok.1 _ _ _ run stuck⟩
    · exact .inr ⟨_, st, fun ok => Lts.not_terminates.mpr run ok.2⟩

/-- The meaning used by `Preserves`. `possible` ranges over every accepted choice. -/
def semantics (m : Machine P I E R) : Semantics P I (Behaviour E R) where
  admissible := m.admissible
  possible p i b := ∃ w s n, m.accepts p i w ∧ m.start p i w s ∧ (m.sys p i w).Completes n s b
  honest p i
    | some b => ∃ w s n, m.honest p i w ∧ m.start p i w s ∧ (m.sys p i w).Completes n s b
    | none => ∃ w, m.honest p i w ∧ m.Fails p i w
  honest_possible := fun ⟨w, s, n, h, rest⟩ => ⟨w, s, n, m.honest_accepts h, rest⟩

/-- No accepted choice shows more than the honest ones do. -/
def Settled (m : Machine P I E R) (p : P) : Prop :=
  ∀ i b, m.semantics.possible p i b → m.semantics.honest p i (some b)

/-- For a level without an adversary `accepts` and `honest` coincide. Sierra and Lowered are not
such levels: their heap belongs to the prover. -/
theorem settled_of_closed (m : Machine P I E R) (p : P)
    (h : ∀ i w, m.accepts p i w → m.honest p i w) : m.Settled p :=
  fun _ _ ⟨w, s, n, a, r⟩ => ⟨w, s, n, h _ w a, r⟩

/-- For any other level it is a conclusion of the previous pass. -/
theorem settled_of_preserves {A : Type} {s : Semantics A I (Behaviour E R)} {a : A}
    {m : Machine P I E R} {p : P} (h : Preserves s m.semantics a p) : m.Settled p :=
  fun i b k => h.realize i b (h.reflect i b k)

/-- Every honest start of a defined program is safe and terminates. -/
theorem honest_ok {m : Machine P I E R} {p : P} (d : Defined m.semantics p) {i : I}
    {v : m.Choice} {x : m.State} (h : m.honest p i v) (s : m.start p i v x) :
    (m.sys p i v).Safe x ∧ (m.sys p i v).Terminates x :=
  Classical.byContradiction fun bad => d.safe i ⟨v, h, .inr ⟨x, s, bad⟩⟩

/-- `Defined` from local facts: some honest start exists at every input and all are good. -/
theorem defined_of_ok {m : Machine P I E R} {p : P} (inhabited : Nonempty I)
    (legal : m.admissible p) (choice : ∀ i, ∃ w, m.honest p i w)
    (starts : ∀ i w, m.honest p i w → ∃ s, m.start p i w s)
    (ok : ∀ i w s, m.honest p i w → m.start p i w s →
      (m.sys p i w).Safe s ∧ (m.sys p i w).Terminates s) : Defined m.semantics p where
  inhabited := inhabited
  legal := legal
  total i := by
    obtain ⟨w, h⟩ := choice i
    obtain ⟨s, st⟩ := starts i w h
    have good := ok i w s h st
    obtain ⟨n, b, run⟩ := good.1.completes good.2
    exact ⟨b, w, s, n, h, st, run⟩
  safe i := by
    rintro ⟨w, h, none | ⟨s, st, bad⟩⟩
    · obtain ⟨s, st⟩ := starts i w h; exact none s st
    · exact bad (ok i w s h st)

end Machine

end HairyCairoSpec.Simulation
