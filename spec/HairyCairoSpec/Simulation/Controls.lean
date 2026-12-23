import HairyCairoSpec.Simulation.Pass
import HairyCairoSpec.Simulation.Resolver
import HairyCairoSpec.Simulation.Sierra
import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # Witnesses and negative controls

Nothing here is used by another module. Each theorem shows either that a definition of the library
is inhabited or that dropping one of its premises admits a wrong result.
-/

namespace HairyCairoSpec.Simulation.Controls

open HairyCairoSpec.Source

/-- Distinct ways to finish. -/
inductive Outcome where
  /-- A value. -/
  | ret (n : Nat)
  /-- A panic with its data. -/
  | panic (data : List Nat)
  /-- The budget is exhausted. -/
  | outOfGas
deriving DecidableEq

/-! ## A metered loop whose decrement comes from a hint -/

/-- Counter, accumulator and remaining budget. -/
structure Loop where
  /-- Iterations left. -/
  k : Nat
  /-- Sum so far. -/
  acc : Nat
  /-- Budget left. -/
  gas : Nat

/-- The sum 3 panics, any other sum returns, and an empty budget stops the loop. -/
def out (s : Loop) (r : Outcome) : Prop :=
  (s.k = 0 ∧ r = if s.acc = 3 then .panic [s.acc] else .ret s.acc) ∨
  (s.k ≠ 0 ∧ s.gas = 0 ∧ r = .outOfGas)

/-- The source: add `k` and emit it, for `k` down to 0. -/
def src : Lts Loop Nat Outcome where
  step s e t := s.k ≠ 0 ∧ s.gas ≠ 0 ∧ e = [s.k] ∧ t = ⟨s.k - 1, s.acc + s.k, s.gas - 1⟩
  final := out
  halted := by rintro s r e t (⟨h, _⟩ | ⟨_, h, _⟩) ⟨a, b, _⟩ <;> contradiction

/-- The target reads the decremented counter from the untrusted cell `hint k`. The emitted check
is `check k (hint k)`. -/
def tgt (check : Nat → Nat → Prop) (hint : Nat → Nat) : Lts (Bool × Loop) Nat Outcome where
  step s e t := match s with
    | (false, s) => s.k ≠ 0 ∧ s.gas ≠ 0 ∧ e = [s.k] ∧ t = (true, ⟨s.k, s.acc + s.k, s.gas - 1⟩)
    | (true, s) => check s.k (hint s.k) ∧ e = [] ∧ t = (false, ⟨hint s.k, s.acc, s.gas⟩)
  final s r := s.1 = false ∧ out s.2 r
  halted := by
    rintro ⟨b, s⟩ r e t ⟨rfl, ⟨h, _⟩ | ⟨_, h, _⟩⟩ ⟨a, b, _⟩ <;> contradiction

/-- The source level has no adversary. -/
def S : Machine Unit (Nat × Nat) Nat Outcome where
  State := Loop
  Choice := Unit
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start _ i _ s := s = ⟨i.1, 0, i.2⟩
  sys _ _ _ := src

/-- The target level. `accepted` says which hints the verifier lets through. -/
def level (accepted : (Nat → Nat) → Prop) (sub : accepted Nat.pred) :
    Machine (Nat → Nat → Prop) (Nat × Nat) Nat Outcome where
  State := Bool × Loop
  Choice := Nat → Nat
  admissible _ := True
  accepts _ _ := accepted
  honest _ _ w := w = Nat.pred
  honest_accepts h := h ▸ sub
  start _ i _ s := s = (false, ⟨i.1, 0, i.2⟩)
  sys q _ w := tgt q w

/-- The real target: every hint is accepted. -/
def T := level (fun _ => True) trivial

/-- The right check. -/
def good : Nat → Nat → Prop := fun k h => h + 1 = k
/-- The check was forgotten. -/
def unchecked : Nat → Nat → Prop := fun _ _ => True
/-- The check refuses honest values. -/
def overchecked : Nat → Nat → Prop := fun k h => h + 1 = k ∧ k < 2

theorem src_safe (s) : src.Safe s := by
  intro n es t _ st
  by_cases h : t.k = 0
  · exact st.1 _ (.inl ⟨h, rfl⟩)
  · by_cases g : t.gas = 0
    · exact st.1 _ (.inr ⟨h, g, rfl⟩)
    · exact st.2 _ _ ⟨h, g, rfl, rfl⟩

theorem src_fin : ∀ s, src.Terminates s := by
  intro ⟨k, a, g⟩
  induction k generalizing a g with
  | zero => exact .intro _ fun _ ⟨_, h, _⟩ => (h rfl).elim
  | succ k ih => exact .intro _ fun _ ⟨_, _, _, _, h⟩ => h ▸ ih _ _

theorem out_det {s r r'} (h : out s r) (h' : out s r') : r = r' := by
  rcases h with ⟨a, rfl⟩ | ⟨a, _, rfl⟩ <;> rcases h' with ⟨b, rfl⟩ | ⟨b, _, rfl⟩ <;>
    first | rfl | contradiction

theorem src_det : src.Determinate where
  step := by rintro s e e' t t' ⟨_, _, rfl, rfl⟩ ⟨_, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  final := out_det

theorem tgt_det (q w) : (tgt q w).Determinate where
  step := by
    rintro ⟨b, s⟩ e e' t t' h h'
    cases b
    · obtain ⟨_, _, rfl, rfl⟩ := h; obtain ⟨_, _, rfl, rfl⟩ := h'; exact ⟨rfl, rfl⟩
    · obtain ⟨_, rfl, rfl⟩ := h; obtain ⟨_, rfl, rfl⟩ := h'; exact ⟨rfl, rfl⟩
  final h h' := out_det h.2 h'.2

theorem defined : Defined S.semantics () :=
  Machine.defined_of_ok ⟨(0, 0)⟩ trivial (fun _ => ⟨(), trivial⟩) (fun _ _ _ => ⟨_, rfl⟩)
    fun _ _ s _ _ => ⟨src_safe s, src_fin s⟩

theorem closed : S.Settled () := S.settled_of_closed _ fun _ _ => id

theorem src_step {k a g} (hk : k ≠ 0) (hg : g ≠ 0) :
    src.step ⟨k, a, g⟩ [k] ⟨k - 1, a + k, g - 1⟩ := ⟨hk, hg, rfl, rfl⟩
theorem head {q w k a g} (hk : k ≠ 0) (hg : g ≠ 0) :
    (tgt q w).step (false, ⟨k, a, g⟩) [k] (true, ⟨k, a + k, g - 1⟩) := ⟨hk, hg, rfl, rfl⟩
theorem tail {q : Nat → Nat → Prop} {w : Nat → Nat} {k a g} (h : q k (w k)) :
    (tgt q w).step (true, ⟨k, a, g⟩) [] (false, ⟨w k, a, g⟩) := ⟨h, rfl, rfl⟩

/-- In the middle of a round the source is already at the next round. -/
def rel (t : Bool × Loop) (s : Loop) : Prop :=
  match t with
  | (false, t) => s = t
  | (true, t) => t.k ≠ 0 ∧ s = ⟨t.k - 1, t.acc, t.gas⟩

/-- Target-driven evidence for every accepted hint, provided check and acceptance together pin
the value. -/
theorem up {accepted sub} {q : Nat → Nat → Prop}
    (pinned : ∀ w, accepted w → ∀ k, k ≠ 0 → q k (w k) → w k = k - 1) :
    Reflection S (level accepted sub) () q (fun _ _ : Unit => False)
      (fun _ _ w _ y x => accepted w ∧ rel y x) where
  init := by rintro i w y ok rfl; exact ⟨(), _, (), trivial, rfl, ok, rfl⟩
  diagram i v w := by
    refine Stepwise.toMatches
      (M := fun y x => (accepted w ∧ rel y x) ∧ (True → src.Safe x)) ⟨?_, ?_⟩
    · rintro ⟨b, t⟩ s r ⟨⟨_, m⟩, _⟩ ⟨hb, o⟩
      cases hb; cases m
      exact ⟨0, _, .refl _, o⟩
    · rintro ⟨b, t⟩ s e t' ⟨⟨ok, m⟩, _⟩ h
      cases b
      · cases m; obtain ⟨a, g, rfl, rfl⟩ := h
        exact ⟨1, _, .one ⟨a, g, rfl, rfl⟩, ⟨ok, a, rfl⟩, fun _ => src_safe _⟩
      · obtain ⟨nz, rfl⟩ := m; obtain ⟨a, rfl, rfl⟩ := h
        refine ⟨0, _, .refl _, ⟨ok, ?_⟩, fun _ => src_safe _⟩
        simp [rel, pinned w ok _ nz a]

theorem down_diagram {q : Nat → Nat → Prop} (pass : ∀ k, k ≠ 0 → q k k.pred) (w) :
    Matches src (tgt q w) (fun (_ : Unit) s t => w = Nat.pred ∧ t = (false, s))
      (fun _ _ => False) := by
  refine Stepwise.toMatches (M := fun s t => w = Nat.pred ∧ t = (false, s)) ⟨?_, ?_⟩
  · rintro s _ r ⟨_, rfl⟩ o; exact ⟨0, _, .refl _, rfl, o⟩
  · rintro s _ e t ⟨rfl, rfl⟩ ⟨a, g, rfl, rfl⟩
    exact ⟨2, _, .cons (head a g) (.one (tail (w := Nat.pred) (pass _ a))), rfl, rfl⟩

/-- Honest evidence, provided that the check lets honest values pass. -/
theorem down {accepted sub} {q : Nat → Nat → Prop} (pass : ∀ k, k ≠ 0 → q k k.pred) :
    Realization S (level accepted sub) () q (fun _ _ : Unit => False)
      (fun _ _ w _ x y => w = Nat.pred ∧ y = (false, x)) where
  prepare := by rintro i v x _ rfl; exact ⟨Nat.pred, _, (), rfl, rfl, rfl, rfl⟩
  starts i w _ := ⟨_, rfl⟩
  diagram i v w := down_diagram pass w
  settles := by
    rintro i w y h rfl
    exact settles_of_determinate (T := level accepted sub) (v := ()) (k := ()) defined noOrder
      trivial rfl ⟨h, rfl⟩ (down_diagram pass w) (tgt_det q w)

/-- The library applied: all inputs, all budgets, all hints. -/
theorem preserved : Preserves S.semantics T.semantics () good :=
  preserves defined trivial closed
    ((up fun w _ k _ (h : w k + 1 = k) => by omega).reflect noOrder defined)
    noOrder (down fun _ h => Nat.succ_pred_eq_of_ne_zero h)

theorem ret_run : S.semantics.possible () (1, 1) ⟨[1], .ret 1⟩ :=
  ⟨(), _, 1, trivial, rfl, _, .one (src_step (by decide) (by decide)), .inl ⟨rfl, rfl⟩⟩
theorem panic_run : S.semantics.possible () (2, 2) ⟨[2, 1], .panic [3]⟩ :=
  ⟨(), _, 2, trivial, rfl, _,
    .cons (src_step (by decide) (by decide)) (.one (src_step (by decide) (by decide))),
    .inl ⟨rfl, rfl⟩⟩
theorem gas_run : S.semantics.possible () (2, 1) ⟨[2], .outOfGas⟩ :=
  ⟨(), _, 1, trivial, rfl, _, .one (src_step (by decide) (by decide)),
    .inr ⟨by decide, rfl, rfl⟩⟩

/-- Every kind of outcome is reached on the target too. -/
theorem all_outcomes : T.semantics.honest good (1, 1) (some ⟨[1], .ret 1⟩) ∧
    T.semantics.honest good (2, 2) (some ⟨[2, 1], .panic [3]⟩) ∧
    T.semantics.honest good (2, 1) (some ⟨[2], .outOfGas⟩) :=
  ⟨preserved.realize _ _ ret_run, preserved.realize _ _ panic_run, preserved.realize _ _ gas_run⟩

/-! ## The determinism route on the same pass -/

/-- A finished target run at the head of a round passed the check of that round. -/
theorem finished_round {q w s n b} (h : (tgt q w).Completes n (false, s) b) (nz : s.k ≠ 0)
    (gas : s.gas ≠ 0) : q s.k (w s.k) := by
  obtain ⟨t, p, f⟩ := h
  generalize b.1 = es at p
  cases p with
  | refl => rcases f.2 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> contradiction
  | cons a p =>
    obtain ⟨_, _, rfl, rfl⟩ := a
    cases p with
    | refl => cases f.1
    | cons a _ => exact a.1

/-- The source drives and the hint is still arbitrary. That the target finishes is what supplies
the emitted check. -/
theorem covered : Coverage S T () good (fun _ _ : Unit => False)
    (fun _ _ _ _ x y => y = (false, x)) where
  cover := by rintro i w y n b _ rfl _; exact ⟨(), _, (), trivial, rfl, rfl⟩
  diagram i v w := by
    refine Stepwise.toMatches (M := fun s t => t = (false, s) ∧
      ∃ n b, (tgt good w).Completes n t b) ⟨?_, ?_⟩
    · rintro s _ r ⟨rfl, _⟩ o; exact ⟨0, _, .refl _, rfl, o⟩
    · rintro s _ e t ⟨rfl, n, b, run⟩ ⟨a, g, rfl, rfl⟩
      have ok := finished_round run a g
      have path := Lts.Steps.cons (head (q := good) (w := w) (a := s.acc) a g) (.one (tail ok))
      have same : w s.k = s.k - 1 := by simp only [good] at ok; omega
      rw [same] at path
      exact ⟨2, _, path, rfl, (tgt_det good w).completes_after run path⟩

theorem preserved_by_determinism : Preserves S.semantics T.semantics () good :=
  preserves defined trivial closed (covered.reflect noOrder (fun _ w _ => tgt_det good w) defined)
    noOrder (down fun _ h => Nat.succ_pred_eq_of_ne_zero h)

/-! ## Composition of evidence -/

theorem same_up : Reflection T T good good (fun _ _ : Unit => False)
    (fun _ v w _ y x => v = w ∧ y = x) where
  init _ w y ok st := ⟨w, y, (), ok, st, rfl, rfl⟩
  diagram := by rintro i v w - y x n b ⟨⟨rfl, rfl⟩, _⟩ run; exact .inl ⟨n, run⟩

theorem same_down : Realization T T good good (fun _ _ : Unit => False)
    (fun _ v w _ x y => v = w ∧ x = y) where
  prepare _ v x ok st := ⟨v, x, (), ok, st, rfl, rfl⟩
  diagram := by rintro i v w - x y n b ⟨rfl, rfl⟩ run; exact .inl ⟨n, run⟩
  starts _ _ _ := ⟨_, rfl⟩
  settles _ _ _ ok st := Machine.honest_ok preserved.target ok st

/-- Two passes, composed from their evidence instead of their theorems. -/
theorem composed : Preserves S.semantics T.semantics () good :=
  have first := up fun w _ k _ (h : good k (w k)) => by simp only [good] at h; omega
  have back := first.comp noOrder preserved.target same_up noOrder
  have forth := (down (q := good) fun _ h => Nat.succ_pred_eq_of_ne_zero h).comp noOrder same_down noOrder
  preserves defined trivial closed (back.reflect noOrder defined) noOrder forth

/-! ## Adversarial choices -/

/-- A forgotten check is refuted, by one dishonest hint. -/
theorem unchecked_refuted : ¬ Preserves S.semantics T.semantics () unchecked := by
  intro h
  have bad : T.semantics.possible unchecked (2, 2) ⟨[2], .ret 2⟩ :=
    ⟨fun _ => 0, _, 2, trivial, rfl, (false, ⟨0, 2, 1⟩),
      .cons (head (by decide) (by decide))
        (.one (tail (q := unchecked) (w := fun _ => 0) trivial)), rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨_, _, n, _, st, r⟩ := h.reflect _ _ bad
  obtain ⟨_, _, k, _, st', r'⟩ := panic_run
  cases st; cases st'
  exact absurd (src_det.unique r r') (by simp)

/-- **Dropping coverage of adversarial choices is unsound.** The unchecked target has all honest
evidence, and every accepted choice makes it deterministic. It still does not preserve. -/
theorem honest_evidence_insufficient :
    Realization S T () unchecked (fun _ _ : Unit => False)
      (fun _ _ w _ x y => w = Nat.pred ∧ y = (false, x)) ∧
    (∀ i w, T.accepts unchecked i w → (T.sys unchecked i w).Determinate) ∧
    ¬ Preserves S.semantics T.semantics () unchecked :=
  ⟨down fun _ _ => trivial, fun _ w _ => tgt_det unchecked w, unchecked_refuted⟩

/-- Declaring only honest hints accepted makes the same broken target pass. The library cannot
detect this, which is why `accepts` has to be reviewed. -/
theorem narrowed_accepts_passes :
    Preserves S.semantics (level (· = Nat.pred) rfl).semantics () unchecked :=
  preserves defined trivial closed ((up fun _ h _ _ _ => congrFun h _).reflect noOrder defined)
    noOrder (down fun _ _ => trivial)

/-- A check that is too strong makes an honest run stuck. -/
theorem overchecked_refuted : ¬ Preserves S.semantics T.semantics () overchecked := by
  intro h
  refine h.safe (2, 2) ⟨Nat.pred, rfl, .inr ⟨_, rfl, fun ⟨safe, _⟩ => ?_⟩⟩
  refine safe 1 [2] (true, ⟨2, 2, 1⟩) (.one (head (by decide) (by decide))) ⟨?_, ?_⟩
  · rintro r ⟨h, _⟩; cases h
  · rintro e t ⟨⟨_, h⟩, _⟩; exact absurd h (by decide)

/-! ## Observations: a level that prints a fixed list -/

/-- Print the list, then finish with the given outcome. -/
def script : Machine (List Nat × Outcome) Unit Nat Outcome where
  State := List Nat
  Choice := Unit
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start p _ _ s := s = p.1
  sys p _ _ :=
    { step := fun s e t => ∃ a, s = a :: t ∧ e = [a]
      final := fun s r => s = [] ∧ r = p.2
      halted := by rintro s r e t ⟨rfl, _⟩ ⟨_, h, _⟩; cases h }

theorem script_prints (p i) : ∀ s, (script.sys p i ()).Completes s.length s ⟨s, p.2⟩
  | [] => ⟨_, .refl _, rfl, rfl⟩
  | a :: s => by
    obtain ⟨t, q, f⟩ := script_prints p i s
    exact ⟨t, .cons (e := [a]) ⟨a, rfl, rfl⟩ q, f⟩

theorem script_det (p i w) : (script.sys p i w).Determinate where
  step := by rintro _ e e' t t' ⟨a, rfl, rfl⟩ ⟨_, h, rfl⟩; cases h; exact ⟨rfl, rfl⟩
  final h h' := h.2.trans h'.2.symm

theorem script_possible {p b} : script.semantics.possible p () b ↔ b = ⟨p.1, p.2⟩ := by
  constructor
  · rintro ⟨_, _, _, _, rfl, r⟩
    exact (script_det p () ()).unique r (script_prints p () p.1)
  · rintro rfl; exact ⟨(), _, _, trivial, rfl, script_prints p () p.1⟩

/-- **Events and outcomes are compared exactly.** -/
theorem script_iff {p q} : Preserves script.semantics script.semantics p q ↔ p = q := by
  constructor
  · intro h
    have := script_possible.mp (h.reflect () _ (script_possible.mpr rfl))
    cases p; cases q; cases this; rfl
  · rintro rfl
    have d : Defined script.semantics p :=
      Machine.defined_of_ok ⟨()⟩ trivial (fun _ => ⟨(), trivial⟩) (fun _ _ _ => ⟨_, rfl⟩)
        (by rintro i w s _ rfl; exact (script_det p i w).settle (script_prints p i p.1))
    exact ⟨d, trivial, d.safe, fun _ _ => id, script.settled_of_closed p fun _ _ => id⟩

theorem wrong_event : ¬ Preserves script.semantics script.semantics
    ([1, 2], .ret 0) ([1, 3], .ret 0) := by rw [script_iff]; decide
theorem dropped_event : ¬ Preserves script.semantics script.semantics
    ([1, 2], .ret 0) ([1], .ret 0) := by rw [script_iff]; decide
theorem repeated_event : ¬ Preserves script.semantics script.semantics
    ([1, 2], .ret 0) ([1, 2, 2], .ret 0) := by rw [script_iff]; decide
theorem reordered_event : ¬ Preserves script.semantics script.semantics
    ([1, 2], .ret 0) ([2, 1], .ret 0) := by rw [script_iff]; decide
theorem gas_for_panic : ¬ Preserves script.semantics script.semantics
    ([1], .panic []) ([1], .outOfGas) := by rw [script_iff]; decide

/-! ## Dropping the measure -/

/-- **Without a well-founded order the realize direction is unsound.** All fields of `Realization`
hold for a target that returns 1 where the source returns 0, since the order lets the matching
stutter for ever. -/
theorem no_measure_realize :
    Defined script.semantics ([], .ret 0) ∧ script.Settled ([], .ret 0) ∧
    Realization script script ([], .ret 0) ([], .ret 1) (fun _ _ : Unit => True)
      (fun _ _ _ _ _ _ => True) ∧
    ¬ script.semantics.honest ([], .ret 1) () (some ⟨[], .ret 0⟩) := by
  refine ⟨(script_iff.mpr rfl).source, script.settled_of_closed _ fun _ _ => id, ?_, ?_⟩
  · constructor
    · exact fun _ _ _ _ _ => ⟨(), _, (), trivial, rfl, trivial⟩
    · intro i v w k x y n b _ r
      exact .inr ⟨[], b.1, 0, n, (), x, y, rfl, .refl y, trivial, r, .inr ⟨rfl, trivial⟩⟩
    · exact fun _ _ _ => ⟨_, rfl⟩
    · rintro i w y _ rfl; exact (script_det _ i w).settle (script_prints _ i [])
  · intro h
    exact absurd (script_possible.mp (script.semantics.honest_possible h)) (by decide)

/-- The reflect direction is unsound without the order in the same way. -/
theorem no_measure_reflect :
    Reflection script script ([], .ret 0) ([], .ret 1) (fun _ _ : Unit => True)
      (fun _ _ _ _ _ _ => True) ∧
    script.semantics.possible ([], .ret 1) () ⟨[], .ret 1⟩ ∧
    ¬ script.semantics.possible ([], .ret 0) () ⟨[], .ret 1⟩ := by
  refine ⟨⟨fun _ _ _ _ _ => ⟨(), _, (), trivial, rfl, trivial⟩, ?_⟩, script_possible.mpr rfl,
    by rw [script_possible]; decide⟩
  intro i v w k y x n b m r
  exact .inr ⟨[], b.1, 0, n, (), y, x, rfl, .refl x, m, r, .inr ⟨rfl, trivial⟩⟩

/-- A silent loop. -/
def spin : Lts Unit Nat Outcome := ⟨fun _ e _ => e = [], fun _ _ => False, fun h => h.elim⟩

theorem spin_diverges : ¬ spin.Terminates () := by
  intro h
  have : ∀ u, Acc (fun t s => ∃ e, spin.step s e t) u → False := by
    intro u h; induction h with | intro u _ ih => exact ih () ⟨[], rfl⟩
  exact this () h

/-- It is never stuck, so progress alone does not exclude it. -/
theorem spin_safe : spin.Safe () := fun _ _ _ _ h => h.2 [] () rfl

/-- **Without the measure termination does not transfer.** The other premises of
`settle_of_progress` hold, the follower has finished, and the driver runs for ever. -/
theorem no_measure_terminates :
    (∀ {k : Unit} {x y e x'}, True → spin.step x e x' →
      ∃ j k' y', src.Steps j y e y' ∧ True ∧ (0 < j ∨ (fun _ _ : Unit => True) k' k)) ∧
    (∀ {x y}, True → src.Safe y → ¬ spin.Stuck x) ∧
    src.Safe ⟨0, 0, 0⟩ ∧ src.Terminates ⟨0, 0, 0⟩ ∧ ¬ spin.Terminates () :=
  ⟨by rintro - x y e x' _ rfl; exact ⟨0, (), y, .refl y, trivial, .inr trivial⟩,
    fun _ _ h => h.2 [] () rfl, src_safe _, src_fin _, spin_diverges⟩

/-! ## Dropping determinism -/

/-- States of the machine below. -/
inductive Side where
  /-- Before the branch. -/
  | root
  /-- The good branch. -/
  | left
  /-- The other branch. -/
  | right

/-- One silent branch. The left state returns 0, the right state does what `other` says. -/
def fork (other : Outcome → Prop) : Machine Unit Unit Nat Outcome where
  State := Side
  Choice := Unit
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start _ _ _ s := s = .root
  sys _ _ _ :=
    { step := fun s e t => s = .root ∧ e = [] ∧ (t = .left ∨ t = .right)
      final := fun s r => (s = .left ∧ r = .ret 0) ∨ (s = .right ∧ other r)
      halted := by rintro s r e t (⟨rfl, _⟩ | ⟨rfl, _⟩) ⟨h, _⟩ <;> cases h }

theorem fork_left (other) : ((fork other).sys () () ()).Completes 1 Side.root ⟨[], .ret 0⟩ :=
  ⟨Side.left, .one ⟨rfl, rfl, .inl rfl⟩, .inl ⟨rfl, rfl⟩⟩

theorem fork_diagram (other) (v w : Unit) :
    Matches (script.sys ([], .ret 0) () v) ((fork other).sys () () w)
      (fun (_ : Unit) x y => (x = [] ∧ y = Side.root) ∧ ∃ n b, ((fork other).sys () () w).Completes n y b)
      (fun _ _ => False) := by
  rintro - x y n b ⟨⟨rfl, rfl⟩, _⟩ r
  obtain rfl := (script_det ([], .ret 0) () v).unique r (script_prints _ _ [])
  exact .inl ⟨1, fork_left other⟩

/-- **Without determinism a source-driven matching does not give reflect.** Coverage holds for
every choice, yet the target may also return 1. -/
theorem no_determinism_reflect :
    Defined script.semantics ([], .ret 0) ∧
    Coverage script (fork (· = .ret 1)) ([], .ret 0) () (fun _ _ : Unit => False)
      (fun _ _ _ _ x y => x = [] ∧ y = Side.root) ∧
    (fork (· = .ret 1)).semantics.possible () () ⟨[], .ret 1⟩ ∧
    ¬ script.semantics.possible ([], .ret 0) () ⟨[], .ret 1⟩ := by
  refine ⟨(script_iff.mpr rfl).source, ⟨?_, fun _ v w => fork_diagram _ v w⟩, ?_, ?_⟩
  · rintro i w y n b _ rfl _; exact ⟨(), _, (), trivial, rfl, rfl, rfl⟩
  · exact ⟨(), Side.root, 1, trivial, rfl, Side.right, .one ⟨rfl, rfl, .inr rfl⟩, .inr ⟨rfl, rfl⟩⟩
  · rw [script_possible]; decide

/-- **Without determinism one good honest run does not give safety.** The other branch is
stuck. -/
theorem no_determinism_settles :
    (∃ n b, ((fork fun _ => False).sys () () ()).Completes n Side.root b) ∧
    ¬ ((fork fun _ => False).sys () () ()).Safe Side.root := by
  refine ⟨⟨1, _, fork_left _⟩, fun h => h 1 [] Side.right (.one ⟨rfl, rfl, .inr rfl⟩) ⟨?_, ?_⟩⟩
  · rintro r (⟨h, _⟩ | ⟨_, h⟩)
    · cases h
    · exact h
  · rintro e t ⟨h, _⟩; cases h

/-- Resolving the branch in advance gives determinism without hiding either result. -/
theorem fork_guided (w) : (((fork (· = .ret 1)).guided).sys () () w).Determinate ∧
    (fork (· = .ret 1)).guided.semantics.possible () () ⟨[], .ret 0⟩ ∧
    (fork (· = .ret 1)).guided.semantics.possible () () ⟨[], .ret 1⟩ := by
  refine ⟨Lts.guided_determinate ?_, ?_, ?_⟩
  · rintro s o o' (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨b, rfl⟩ | ⟨b, rfl⟩) <;> first | rfl | cases a.symm.trans b
  · rw [Machine.guided_semantics]; exact ⟨(), Side.root, 1, trivial, rfl, fork_left _⟩
  · rw [Machine.guided_semantics]
    exact ⟨(), Side.root, 1, trivial, rfl, Side.right, .one ⟨rfl, rfl, .inr rfl⟩, .inr ⟨rfl, rfl⟩⟩

open Sierra Refine Refine.SierraSteps in
/-- Determinism fails for the actual `array_new` relation: one context, two addresses. -/
theorem sierra_not_determinate {E R : Type} (H : RunContext) (emit : State → State → List E)
    (decode : List Sierra.Value → R → Prop) :
    ¬ (sierra (fun _ => some (.invoke (fun _ => arrayNew) [] [(1, [0])])) H emit
      decode).Determinate := by
  intro d
  have go (p : Felt) :
      (sierra (fun _ => some (.invoke (fun _ => arrayNew) [] [(1, [0])])) H emit decode).step
        (.running 0 [] []) _ (.select [(1, [0])] 0 (Refine.Env.drop [] []) [[p, p]] []) :=
    ⟨rfl, .invoke rfl rfl rfl ⟨rfl, rfl, p, rfl⟩⟩
  have h := (d.step (go 0) (go 1)).2
  simp at h
  exact absurd h (by decide)

open Refine Refine.SierraSteps in
/-- A missing statement, which `Returns` and `IllTyped` both leave out, is stuck. -/
theorem missing_statement_stuck {E R : Type} {P : Nat → Option PStmt} {H : Sierra.RunContext}
    {emit : State → State → List E} {decode : List Sierra.Value → R → Prop} {i V k}
    (h : P i = none) : (sierra P H emit decode).Stuck (.running i V k) := by
  refine ⟨fun _ => nofun, ?_⟩
  rintro e t ⟨_, a⟩
  cases a <;> simp_all

/-! ## Evidence that is empty -/

/-- An empty relation cannot be used for the honest direction. -/
theorem empty_relation (lt : Unit → Unit → Prop) :
    ¬ Realization S T () good lt (fun _ _ _ _ _ _ => False) :=
  fun h => by obtain ⟨_, _, _, _, _, _, _, h⟩ := h.inhabited defined (0, 0); exact h

/-- Nor for the adversarial direction. -/
theorem empty_reflection (lt : Unit → Unit → Prop) :
    ¬ Reflection S T () good lt (fun _ _ _ _ _ _ => False) :=
  fun h => by obtain ⟨_, _, _, _, _, h⟩ := h.init (0, 0) Nat.pred _ trivial rfl; exact h

/-- The target level when the verifier accepts nothing. -/
def refusing : Machine (Nat → Nat → Prop) (Nat × Nat) Nat Outcome :=
  { T with accepts := fun _ _ _ => False, honest := fun _ _ _ => False, honest_accepts := id }

/-- Nothing wrong is accepted there, but nothing can be realized. -/
theorem refusing_refuted : (∀ i b, ¬ refusing.semantics.possible good i b) ∧
    ¬ Preserves S.semantics refusing.semantics () good := by
  have none : ∀ i b, ¬ refusing.semantics.possible good i b := fun _ _ ⟨_, _, _, h, _⟩ => h
  exact ⟨none, fun h => none _ _ (h.possible_iff _ _ |>.mpr ret_run)⟩

/-! ## Ways to fail -/

/-- Program 0 has no start, program 1 is stuck at its start, and any other runs for ever. -/
def failing : Machine Nat Unit Nat Outcome where
  State := Unit
  Choice := Unit
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start p _ _ _ := p ≠ 0
  sys p _ _ :=
    { step := fun _ e _ => 1 < p ∧ e = []
      final := fun _ _ => False
      halted := False.elim }

/-- **All three are the same honest failure, and `Failure` tells them apart.** -/
theorem failures_differ : (∀ p, failing.semantics.honest p () none) ∧
    (∀ s, ¬ failing.start 0 () () s) ∧
    ((failing.sys 1 () ()).Stuck () ∧ ¬ (failing.sys 1 () ()).Diverges ()) ∧
    ((failing.sys 2 () ()).Diverges () ∧ (failing.sys 2 () ()).Safe ()) := by
  have still : (failing.sys 1 () ()).Stuck () := ⟨fun _ => id, fun _ _ h => absurd h.1 (by decide)⟩
  have runs (n) : (failing.sys (n + 2) () ()).Diverges () :=
    ⟨fun _ => (), rfl, fun _ => ⟨[], Nat.succ_lt_succ (Nat.succ_pos n), rfl⟩⟩
  refine ⟨fun p => ⟨(), trivial, Machine.fails_iff.mpr ?_⟩, fun _ h => h rfl, ⟨still, fun ⟨_, _, h⟩ => ?_⟩,
    runs 0, fun _ _ _ _ h => h.2 [] () ⟨by decide, rfl⟩⟩
  · match p with
    | 0 => exact .refused fun _ h => h rfl
    | 1 => exact .stuck (m := failing) (s := ()) Nat.one_ne_zero (.refl _) still
    | n + 2 => exact .diverges (m := failing) (s := ()) (Nat.succ_ne_zero _) (runs n)
  · obtain ⟨_, h, _⟩ := h 0; exact absurd h (by decide)

/-! ## Hidden runs and free responses -/

/-- Count to 2 inside a region. -/
def walk (inside : Nat → Prop) : Lts Nat Nat Outcome where
  step s e t := inside s ∧ s < 2 ∧ e = [] ∧ t = s + 1
  final s r := s = 2 ∧ r = .ret 7
  halted := by rintro s r e t ⟨rfl, _⟩ ⟨_, h, _⟩; omega

/-- **A region narrower than the run hides it.** The run is real, the narrowed system reports
nothing, and any claim about its finished runs holds vacuously. -/
theorem narrow_region_hides :
    (walk fun _ => True).Completes 2 0 ⟨[], .ret 7⟩ ∧
    ∀ n b, ¬ (walk fun s => s ≠ 1).Completes n 0 b := by
  constructor
  · exact ⟨2, .cons (e := []) ⟨trivial, by decide, rfl, rfl⟩
      (.one (s := 1) ⟨trivial, by decide, rfl, rfl⟩), rfl, rfl⟩
  · rintro n ⟨tr, r⟩ ⟨t, p, f⟩
    generalize tr = es at p
    cases p with
    | refl => exact absurd f.1 (by decide)
    | cons a p =>
      obtain ⟨_, _, rfl, rfl⟩ := a
      cases p with
      | refl => exact absurd f.1 (by decide)
      | cons a _ => exact a.1 rfl

/-- The prover picks the response that the program prints. -/
def host : Machine Unit Unit Nat Outcome where
  State := Bool
  Choice := Nat
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start _ _ _ s := s = false
  sys _ _ w :=
    { step := fun s e t => s = false ∧ e = [w] ∧ t = true
      final := fun s r => s = true ∧ r = .ret 0
      halted := by rintro s r e t ⟨rfl, _⟩ ⟨h, _⟩; cases h }

/-- No deterministic source is preserved by it: responses belong to the input. -/
theorem free_response {A : Type} {s : Semantics A Unit (Behaviour Nat Outcome)} {a : A}
    (det : ∀ x y, s.possible a () x → s.possible a () y → x = y) :
    ¬ Preserves s host.semantics a () := by
  intro h
  have any (x : Nat) : host.semantics.possible () () ⟨[x], .ret 0⟩ :=
    ⟨x, false, 1, trivial, rfl, true, .one ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  exact absurd (h.unique () det (any 0) (any 1)) (by decide)

end HairyCairoSpec.Simulation.Controls
