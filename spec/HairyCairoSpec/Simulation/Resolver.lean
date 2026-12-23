import HairyCairoSpec.Simulation.Machine

/-! # Choices made during a run

A machine whose moves branch is turned into one that is deterministic for each choice. The choice
gains a resolver, a function from time and state to the next move. A resolver must be `Faithful`:
it picks a legal move whenever there is one. `Machine.guided_semantics` proves that the meaning is
unchanged, including stuck states and divergence, so the construction hides nothing.
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Source

namespace Lts

variable {S E R : Type} (m : Lts S E R)

/-- The next move at a time and state, or `none` to claim that there is none. -/
abbrev Resolver (S E : Type) := Nat → S → Option (List E × S)

/-- The resolver is right at every time and state. -/
def Faithful (r : Resolver S E) : Prop :=
  ∀ n s, (∀ e t, r n s = some (e, t) → m.step s e t) ∧ (r n s = none → ∀ e t, ¬ m.step s e t)

/-- The machine that makes exactly the moves chosen by `r`. The state carries the time. -/
def guided (r : Resolver S E) : Lts (Nat × S) E R where
  step s e t := m.step s.2 e t.2 ∧ t.1 = s.1 + 1 ∧ r s.1 s.2 = some (e, t.2)
  final s o := m.final s.2 o
  halted f h := m.halted f h.1

variable {m}

theorem guided_determinate {r : Resolver S E}
    (f : ∀ {s o o'}, m.final s o → m.final s o' → o = o') : (m.guided r).Determinate where
  step := by
    rintro ⟨n, s⟩ e e' ⟨k, t⟩ ⟨k', t'⟩ ⟨_, h, p⟩ ⟨_, h', p'⟩
    simp only at h h' p p'
    cases Option.some.inj (p.symm.trans p')
    subst h h'; exact ⟨rfl, rfl⟩
  final := f

theorem guided_steps {r : Resolver S E} {n x es y} (h : (m.guided r).Steps n x es y) :
    m.Steps n x.2 es y.2 := by
  induction h with
  | refl => exact .refl _
  | cons a _ ih => exact .cons a.1 ih

theorem Faithful.stuck {r : Resolver S E} (ok : m.Faithful r) {n s} :
    (m.guided r).Stuck (n, s) ↔ m.Stuck s := by
  constructor
  · rintro ⟨f, g⟩
    refine ⟨f, (ok n s).2 (Option.eq_none_iff_forall_ne_some.mpr ?_)⟩
    rintro ⟨e, t⟩ h
    exact g e (n + 1, t) ⟨(ok n s).1 e t h, rfl, h⟩
  · exact fun ⟨f, g⟩ => ⟨f, fun e t h => g e t.2 h.1⟩

open Classical in
/-- Some legal move, with moves into `P` preferred. -/
noncomputable def prefer (m : Lts S E R) (P : S → Prop) : Resolver S E := fun _ s =>
  if h : ∃ a : List E × S, m.step s a.1 a.2 ∧ P a.2 then some h.choose
  else if h : ∃ a : List E × S, m.step s a.1 a.2 then some h.choose else none

theorem prefer_faithful (P : S → Prop) : m.Faithful (m.prefer P) := by
  intro n s
  unfold prefer
  split
  · next h => exact ⟨fun e t eq => by have := h.choose_spec.1; simp_all, nofun⟩
  · split
    · next h => exact ⟨fun e t eq => by have := h.choose_spec; simp_all, nofun⟩
    · next h => exact ⟨nofun, fun _ e t a => h ⟨(e, t), a⟩⟩

/-- Every run is guided by some faithful resolver. -/
theorem steps_guided {n s es t} (h : m.Steps n s es t) (k : Nat) :
    ∃ r, m.Faithful r ∧ (m.guided r).Steps n (k, s) es (k + n, t) := by
  classical
  induction h generalizing k with
  | refl => exact ⟨_, prefer_faithful fun _ => True, .refl _⟩
  | @cons n s e t es u a _ ih =>
    obtain ⟨r, ok, q⟩ := ih (k + 1)
    refine ⟨fun i x => if i = k ∧ x = s then some (e, t) else r i x, ?_,
      .cons (t := (k + 1, t)) ⟨a, rfl, by simp⟩ ?_⟩
    · intro i x
      by_cases c : i = k ∧ x = s
      · obtain ⟨rfl, rfl⟩ := c
        simp only [and_self, ite_true, reduceCtorEq, false_implies, and_true]
        rintro _ _ h; cases h; exact a
      · simp only [c, ite_false]; exact ok i x
    · have lift : ∀ {j x es y}, (m.guided r).Steps j x es y → k < x.1 →
          (m.guided fun i x => if i = k ∧ x = s then some (e, t) else r i x).Steps j x es y := by
        intro j x es y h
        induction h with
        | refl => exact fun _ => .refl _
        | cons a _ ih =>
          intro lt
          refine .cons ⟨a.1, a.2.1, ?_⟩ (ih (by have := a.2.1; omega))
          exact (ite_eq_right (by omega)).trans a.2.2
      have := lift q (Nat.lt_succ_self k)
      rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- All faithful guided runs settle exactly when all runs do. -/
theorem guided_settles (s : S) (k : Nat) :
    (∀ r, m.Faithful r → (m.guided r).Safe (k, s) ∧ (m.guided r).Terminates (k, s)) ↔
      m.Safe s ∧ m.Terminates s := by
  constructor
  · intro h
    constructor
    · intro n es t p st
      obtain ⟨r, ok, q⟩ := steps_guided p k
      exact (h r ok).1 _ _ _ q (ok.stuck.mpr st)
    · have fin := (h _ (prefer_faithful fun t => ¬ m.Terminates t)).2
      clear h
      generalize hx : (k, s) = x at fin
      induction fin generalizing k s with
      | intro x _ ih =>
        subst hx
        refine Classical.byContradiction fun bad => ?_
        have ⟨t, ⟨e, a⟩, bt⟩ : ∃ t, (∃ e, m.step s e t) ∧ ¬ m.Terminates t :=
          Classical.byContradiction fun no => bad (.intro _ fun t a =>
            Classical.byContradiction fun b => no ⟨t, a, b⟩)
        have ex : ∃ a : List E × S, m.step s a.1 a.2 ∧ ¬ m.Terminates a.2 := ⟨(e, t), a, bt⟩
        have pick : m.prefer (fun t => ¬ m.Terminates t) k s = some ex.choose := by
          unfold prefer; exact dite_eq_left ex
        exact ex.choose_spec.2
          (ih (k + 1, ex.choose.2) ⟨_, ex.choose_spec.1, rfl, pick⟩ _ _ rfl)
  · rintro ⟨safe, fin⟩ r ok
    refine ⟨fun n es t p st => safe n es t.2 (guided_steps p) (ok.stuck.mp st), ?_⟩
    clear safe
    induction fin generalizing k with
    | intro s _ ih =>
      refine .intro _ ?_
      rintro ⟨k', t⟩ ⟨e, a⟩
      exact ih t ⟨e, a.1⟩ k'

end Lts

namespace Machine

variable {P I E R : Type}

/-- The same level with every internal choice made before the run. -/
def guided (m : Machine P I E R) : Machine P I E R where
  State := Nat × m.State
  Choice := m.Choice × Lts.Resolver m.State E
  admissible := m.admissible
  accepts p i w := m.accepts p i w.1 ∧ (m.sys p i w.1).Faithful w.2
  honest p i w := m.honest p i w.1 ∧ (m.sys p i w.1).Faithful w.2
  honest_accepts h := ⟨m.honest_accepts h.1, h.2⟩
  start p i w s := s.1 = 0 ∧ m.start p i w.1 s.2
  sys p i w := (m.sys p i w.1).guided w.2

/-- **Nothing is hidden.** Resolving choices in advance leaves the semantics equal, including
the honest failures. -/
theorem guided_semantics (m : Machine P I E R) : m.guided.semantics = m.semantics := by
  have runs : ∀ (A : P → I → m.Choice → Prop) p i b,
      (∃ (w : m.Choice × Lts.Resolver m.State E) (s : Nat × m.State) (n : Nat),
        (A p i w.1 ∧ (m.sys p i w.1).Faithful w.2) ∧ (s.1 = 0 ∧ m.start p i w.1 s.2) ∧
          ((m.sys p i w.1).guided w.2).Completes n s b) ↔
      ∃ w s n, A p i w ∧ m.start p i w s ∧ (m.sys p i w).Completes n s b := by
    intro A p i b
    constructor
    · rintro ⟨w, s, n, ⟨a, _⟩, ⟨_, st⟩, t, q, f⟩
      exact ⟨w.1, s.2, n, a, st, t.2, Lts.guided_steps q, f⟩
    · rintro ⟨w, s, n, a, st, t, q, f⟩
      obtain ⟨r, ok, q'⟩ := Lts.steps_guided q 0
      exact ⟨(w, r), (0, s), n, ⟨a, ok⟩, ⟨rfl, st⟩, _, q', f⟩
  have fails : ∀ p i, (∃ w, m.guided.honest p i w ∧ m.guided.Fails p i w) ↔
      ∃ w, m.honest p i w ∧ m.Fails p i w := by
    intro p i
    constructor
    · rintro ⟨⟨w, r⟩, ⟨a, ok⟩, none | ⟨⟨k, s⟩, ⟨rfl, st⟩, bad⟩⟩
      · exact ⟨w, a, .inl fun s st => none (0, s) ⟨rfl, st⟩⟩
      · exact ⟨w, a, .inr ⟨s, st, fun good =>
          bad ((Lts.guided_settles s 0).mpr good r ok)⟩⟩
    · rintro ⟨w, a, none | ⟨s, st, bad⟩⟩
      · exact ⟨(w, (m.sys p i w).prefer fun _ => True), ⟨a, Lts.prefer_faithful (m := m.sys p i w) fun _ => True⟩, .inl fun s st => none s.2 st.2⟩
      · refine Classical.byContradiction fun no => bad ((Lts.guided_settles s 0).mp ?_)
        exact fun r ok => Classical.byContradiction fun b =>
          no ⟨(w, r), ⟨a, ok⟩, .inr ⟨(0, s), ⟨rfl, st⟩, b⟩⟩
  unfold semantics
  congr 1
  · funext p i b; exact propext (runs m.accepts p i b)
  · funext p i o
    cases o with
    | none => exact propext (fails p i)
    | some b => exact propext (runs m.honest p i b)

end Machine

end HairyCairoSpec.Simulation
