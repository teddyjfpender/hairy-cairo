import HairyCairoSpec.Source.Contract

/-! # Transition systems with events and outcomes

One `Lts` is one machine under one fixed program, input and prover choice. Observations are the
events in order together with the outcome. A state that is neither final nor able to step is
`Stuck`. Being stuck is never an outcome, so a missing case cannot disappear from a theorem.
See docs/spec/22-simulation.md.
-/

namespace HairyCairoSpec.Simulation

/-- Everything visible about a finished run: the events in the order in which they happened, and
how the run ended. Outcomes such as return, panic with data, out of gas and refused entry are
different values of `R`, chosen by the caller of this library. -/
abbrev Behaviour (E R : Type) := List E × R

/-- A labelled transition system over states `S`, events `E` and outcomes `R`. -/
structure Lts (S E R : Type) where
  /-- One move and the events it emits. A silent move emits `[]`. -/
  step : S → List E → S → Prop
  /-- The state is a finished run with this outcome. -/
  final : S → R → Prop
  /-- Finished runs do not move. A machine that halts by jumping to itself must cut that loop. -/
  halted : ∀ {s r e t}, final s r → ¬ step s e t

namespace Lts

variable {S E R : Type} (m : Lts S E R)

/-- A run of exactly `n` moves with the concatenation of its events. -/
inductive Steps : Nat → S → List E → S → Prop
  /-- No move. -/
  | refl (s : S) : Steps 0 s [] s
  /-- One move, then a run. -/
  | cons {n s e t es u} : m.step s e t → Steps n t es u → Steps (n + 1) s (e ++ es) u

/-- A finished run of `n` moves with behaviour `b`. -/
def Completes (n : Nat) (s : S) (b : Behaviour E R) : Prop :=
  ∃ t, m.Steps n s b.1 t ∧ m.final t b.2

/-- Neither finished nor able to move. -/
def Stuck (s : S) : Prop := (∀ r, ¬ m.final s r) ∧ ∀ e t, ¬ m.step s e t

/-- No run from here reaches a stuck state. -/
def Safe (s : S) : Prop := ∀ n es t, m.Steps n s es t → ¬ m.Stuck t

/-- Every sequence of moves from here is finite. -/
def Terminates (s : S) : Prop := Acc (fun t s => ∃ e, m.step s e t) s

/-- An infinite run from here. -/
def Diverges (s : S) : Prop := ∃ f : Nat → S, f 0 = s ∧ ∀ n, ∃ e, m.step (f n) e (f (n + 1))

/-- The next move, its events and the outcome are functions of the state. For CASM this holds
only once the memory is fixed (`Casm.Step.det`). -/
structure Determinate : Prop where
  /-- At most one move. -/
  step : ∀ {s e e' t t'}, m.step s e t → m.step s e' t' → e = e' ∧ t = t'
  /-- At most one outcome. -/
  final : ∀ {s r r'}, m.final s r → m.final s r' → r = r'

variable {m}

theorem Steps.trans {n k s es t es' u} (h : m.Steps n s es t) (h' : m.Steps k t es' u) :
    m.Steps (n + k) s (es ++ es') u := by
  induction h with
  | refl => simpa using h'
  | cons a _ ih => rw [Nat.add_right_comm, List.append_assoc]; exact .cons a (ih h')

theorem Steps.one {s e t} (h : m.step s e t) : m.Steps 1 s e t := by
  simpa using Steps.cons h (.refl t)

theorem Safe.after {n s es t} (h : m.Safe s) (p : m.Steps n s es t) : m.Safe t :=
  fun _ _ _ q => h _ _ _ (p.trans q)

theorem Terminates.after {n s es t} (h : m.Terminates s) (p : m.Steps n s es t) :
    m.Terminates t := by
  induction p with
  | refl => exact h
  | cons a _ ih => exact ih (h.inv ⟨_, a⟩)

/-- What does not terminate runs for ever. -/
theorem not_terminates {s} : ¬ m.Terminates s ↔ m.Diverges s := by
  constructor
  · intro h
    have next : ∀ x : {x // ¬ m.Terminates x}, ∃ y : {y // ¬ m.Terminates y}, ∃ e, m.step x.1 e y.1 :=
      fun ⟨x, hx⟩ => Classical.byContradiction fun no => hx (.intro x fun y ⟨e, a⟩ =>
        Classical.byContradiction fun hy => no ⟨⟨y, hy⟩, e, a⟩)
    let f : Nat → {x // ¬ m.Terminates x} := Nat.rec ⟨s, h⟩ fun _ x => (next x).choose
    exact ⟨fun n => (f n).1, rfl, fun n => (next (f n)).choose_spec⟩
  · rintro ⟨f, rfl, run⟩ h
    suffices ∀ x, m.Terminates x → ∀ n, f n ≠ x from this _ h 0 rfl
    intro x h
    induction h with
    | intro x _ ih => rintro n rfl; exact ih _ (run n) (n + 1) rfl

/-- Under determinism a run that gets stuck cannot also go on for ever. -/
theorem Determinate.stuck_terminates (d : m.Determinate) {n s es t} (p : m.Steps n s es t)
    (h : m.Stuck t) : m.Terminates s := by
  induction p with
  | refl => exact .intro _ fun _ ⟨_, a⟩ => (h.2 _ _ a).elim
  | cons a _ ih => exact .intro _ fun _ ⟨_, a'⟩ => (d.step a a').2 ▸ ih h

/-- Progress and termination together give a finished run. -/
theorem Safe.completes {s} (safe : m.Safe s) (h : m.Terminates s) :
    ∃ n b, m.Completes n s b := by
  induction h with
  | intro s _ ih =>
    by_cases f : ∃ r, m.final s r
    · obtain ⟨r, f⟩ := f; exact ⟨0, ⟨[], r⟩, s, .refl s, f⟩
    · by_cases g : ∃ e t, m.step s e t
      · obtain ⟨e, t, a⟩ := g
        obtain ⟨n, b, u, p, q⟩ := ih t ⟨e, a⟩ (safe.after (.one a))
        exact ⟨n + 1, ⟨e ++ b.1, b.2⟩, u, .cons a p, q⟩
      · exact (safe 0 [] s (.refl s) ⟨fun r h => f ⟨r, h⟩, fun e t h => g ⟨e, t, h⟩⟩).elim

/-- Under determinism one finished run excludes every stuck prefix and divergence. -/
theorem Determinate.settle (d : m.Determinate) {n s b} (h : m.Completes n s b) :
    m.Safe s ∧ m.Terminates s := by
  obtain ⟨u, p, f⟩ := h
  generalize b.1 = es at p
  induction p with
  | refl s =>
    refine ⟨?_, .intro _ fun t ⟨e, a⟩ => (m.halted f a).elim⟩
    intro n es t q
    cases q with
    | refl => exact fun st => st.1 _ f
    | cons a _ => exact (m.halted f a).elim
  | cons a _ ih =>
    obtain ⟨safe, fin⟩ := ih f
    refine ⟨?_, .intro _ fun t ⟨e, a'⟩ => (d.step a a').2 ▸ fin⟩
    intro n es t q
    cases q with
    | refl => exact fun st => st.2 _ _ a
    | cons a' q => obtain ⟨rfl, rfl⟩ := d.step a a'; exact safe _ _ _ q

/-- Under determinism a finished run is still finished after any prefix. -/
theorem Determinate.completes_after (d : m.Determinate) {n k s es t b} (h : m.Completes n s b)
    (p : m.Steps k s es t) : ∃ n' b', m.Completes n' t b' :=
  have ok := d.settle h
  (ok.1.after p).completes (ok.2.after p)

/-- Under determinism all finished runs from one state agree on every event and the outcome. -/
theorem Determinate.unique (d : m.Determinate) {n k s b c} (h : m.Completes n s b)
    (h' : m.Completes k s c) : b = c := by
  obtain ⟨u, p, f⟩ := h
  obtain ⟨v, q, g⟩ := h'
  cases b with | mk tr r => cases c with | mk tr' r' =>
  simp only at p f q g
  induction p generalizing k tr' with
  | refl =>
    cases q with
    | refl => rw [d.final f g]
    | cons a _ => exact (m.halted f a).elim
  | cons a _ ih =>
    cases q with
    | refl => exact (m.halted g a).elim
    | cons a' q =>
      obtain ⟨rfl, rfl⟩ := d.step a a'
      have := ih f _ q
      cases this; rfl

/-- Being safe and terminating is a property of the state and its successors. -/
theorem settle_of_next {s : S} (live : ¬ m.Stuck s)
    (next : ∀ e t, m.step s e t → m.Safe t ∧ m.Terminates t) : m.Safe s ∧ m.Terminates s := by
  refine ⟨?_, .intro _ fun t ⟨e, a⟩ => (next e t a).2⟩
  intro n es t p
  cases p with
  | refl => exact live
  | cons a p => exact (next _ _ a).1 _ _ _ p

end Lts

/-- What an executable machine does in one state. -/
inductive Next (S E R : Type) where
  /-- Move, emitting events. -/
  | go (events : List E) (next : S)
  /-- Finish. -/
  | done (outcome : R)
  /-- Neither. -/
  | stuck
deriving DecidableEq

/-- The transition system of an executable machine. -/
def Lts.ofNext {S E R : Type} (f : S → Next S E R) : Lts S E R where
  step s e t := f s = .go e t
  final s r := f s = .done r
  halted h h' := by rw [h] at h'; cases h'

theorem Lts.ofNext_determinate {S E R : Type} (f : S → Next S E R) : (ofNext f).Determinate where
  step h h' := by cases h.symm.trans h'; exact ⟨rfl, rfl⟩
  final h h' := by cases h.symm.trans h'; rfl

theorem Lts.ofNext_stuck {S E R : Type} {f : S → Next S E R} {s : S} :
    (ofNext f).Stuck s ↔ f s = .stuck := by
  constructor
  · rintro ⟨a, b⟩
    cases h : f s with
    | go e t => exact (b e t h).elim
    | done r => exact (a r h).elim
    | stuck => rfl
  · intro h
    exact ⟨fun _ h' => (nomatch h.symm.trans h'), fun _ _ h' => (nomatch h.symm.trans h')⟩

/-- Run an executable machine for at most `fuel` moves. -/
def runNext {S E R : Type} (f : S → Next S E R) : Nat → S → Option (Behaviour E R)
  | 0, _ => none
  | fuel + 1, s =>
    match f s with
    | .go e t => (runNext f fuel t).map fun b => ⟨e ++ b.1, b.2⟩
    | .done r => some ⟨[], r⟩
    | .stuck => none

theorem runNext_sound {S E R : Type} {f : S → Next S E R} {fuel : Nat} {s : S}
    {b : Behaviour E R} (h : runNext f fuel s = some b) :
    ∃ n, (Lts.ofNext f).Completes n s b := by
  induction fuel generalizing s b with
  | zero => cases h
  | succ fuel ih =>
    simp only [runNext] at h
    split at h
    · rename_i e t a
      obtain ⟨b, h', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n, u, p, g⟩ := ih h'
      exact ⟨n + 1, u, .cons a p, g⟩
    · rename_i r a
      cases h
      exact ⟨0, s, .refl s, a⟩
    · cases h

end HairyCairoSpec.Simulation
