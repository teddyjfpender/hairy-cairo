import HairyCairoSpec.Simulation.Pass

/-! # Passes that move in step

A pass that only renames things answers every move with one move, in both directions. Then the two
levels have the same finished runs, the same stuck states and the same divergence, so nothing needs
a measure, determinism or progress. A `Twin` states this for one pair of programs.
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Source

variable {X Y E R : Type}

/-- Related states finish alike and each move of one side has an answer in one move. -/
structure Lockstep (a : Lts X E R) (b : Lts Y E R) (M : X → Y → Prop) : Prop where
  /-- Same outcomes. -/
  final : ∀ {x y r}, M x y → (a.final x r ↔ b.final y r)
  /-- Moves of the first system. -/
  left : ∀ {x y e x'}, M x y → a.step x e x' → ∃ y', b.step y e y' ∧ M x' y'
  /-- Moves of the second system. -/
  right : ∀ {x y e y'}, M x y → b.step y e y' → ∃ x', a.step x e x' ∧ M x' y'

namespace Lockstep

variable {a : Lts X E R} {b : Lts Y E R} {M : X → Y → Prop}

theorem flip (h : Lockstep a b M) : Lockstep b a fun y x => M x y where
  final m := (h.final m).symm
  left := h.right
  right := h.left

theorem stepwise (h : Lockstep a b M) : Stepwise a b M where
  finish m f := ⟨0, _, .refl _, (h.final m).mp f⟩
  step m s := by obtain ⟨y', s', m'⟩ := h.left m s; exact ⟨1, y', .one s', m'⟩

theorem completes (h : Lockstep a b M) {x y n o} (m : M x y) (c : a.Completes n x o) :
    ∃ j, b.Completes j y o :=
  h.stepwise.toMatches.transfer noOrder n () x y o m c

/-- A run is answered by a run of the same length. -/
theorem steps (h : Lockstep a b M) {n x es x' y} (p : a.Steps n x es x') (m : M x y) :
    ∃ y', b.Steps n y es y' ∧ M x' y' := by
  induction p generalizing y with
  | refl => exact ⟨y, .refl y, m⟩
  | cons s _ ih =>
    obtain ⟨_, s', m'⟩ := h.left m s
    obtain ⟨y', q, m''⟩ := ih m'
    exact ⟨y', .cons s' q, m''⟩

theorem stuck (h : Lockstep a b M) {x y} (m : M x y) (s : a.Stuck x) : b.Stuck y :=
  ⟨fun r f => s.1 r ((h.final m).mpr f), fun e y' t => by
    obtain ⟨x', t', _⟩ := h.right m t; exact s.2 e x' t'⟩

/-- Related states settle alike. -/
theorem settle (h : Lockstep a b M) {x y} (m : M x y) (ok : a.Safe x ∧ a.Terminates x) :
    b.Safe y ∧ b.Terminates y :=
  settle_of_progress (M := fun _ : Unit => fun y x => M x y) noOrder
    (fun m s => by obtain ⟨x', s', m'⟩ := h.right m s; exact ⟨1, (), x', .one s', m', .inl Nat.one_pos⟩)
    (fun m safe st => safe 0 [] _ (.refl _) (h.flip.stuck m st)) (k := ()) m ok.1 ok.2

end Lockstep

variable {P Q I : Type}

/-- Both levels in step, with choices and starts matched in both directions. -/
structure Twin (S : Machine P I E R) (T : Machine Q I E R) (p : P) (q : Q)
    (pair : I → S.Choice → T.Choice → Prop)
    (rel : I → S.Choice → T.Choice → S.State → T.State → Prop) : Prop where
  /-- Accepted source choices have an accepted partner. -/
  accepts_left : ∀ i v, S.accepts p i v → ∃ w, T.accepts q i w ∧ pair i v w
  /-- Accepted target choices have an accepted partner. ADVERSARIAL. -/
  accepts_right : ∀ i w, T.accepts q i w → ∃ v, S.accepts p i v ∧ pair i v w
  /-- Honest source choices have an honest partner. HONEST. -/
  honest_left : ∀ i v, S.honest p i v → ∃ w, T.honest q i w ∧ pair i v w
  /-- Honest target choices have an honest partner. HONEST. -/
  honest_right : ∀ i w, T.honest q i w → ∃ v, S.honest p i v ∧ pair i v w
  /-- Source starts. -/
  start_left : ∀ i v w x, pair i v w → S.start p i v x → ∃ y, T.start q i w y ∧ rel i v w x y
  /-- Target starts. -/
  start_right : ∀ i v w y, pair i v w → T.start q i w y → ∃ x, S.start p i v x ∧ rel i v w x y
  /-- Moves. -/
  step : ∀ i v w, pair i v w → Lockstep (S.sys p i v) (T.sys q i w) (rel i v w)

namespace Twin

variable {S : Machine P I E R} {T : Machine Q I E R} {p : P} {q : Q}
  {pair : I → S.Choice → T.Choice → Prop}
  {rel : I → S.Choice → T.Choice → S.State → T.State → Prop}

theorem flip (h : Twin S T p q pair rel) :
    Twin T S q p (fun i w v => pair i v w) (fun i w v y x => rel i v w x y) where
  accepts_left := h.accepts_right
  accepts_right := h.accepts_left
  honest_left := h.honest_right
  honest_right := h.honest_left
  start_left i w v := h.start_right i v w
  start_right i w v := h.start_left i v w
  step i w v m := (h.step i v w m).flip

theorem possible (h : Twin S T p q pair rel) {i b} (r : S.semantics.possible p i b) :
    T.semantics.possible q i b := by
  obtain ⟨v, x, n, hv, st, run⟩ := r
  obtain ⟨w, hw, m⟩ := h.accepts_left i v hv
  obtain ⟨y, st', m'⟩ := h.start_left i v w x m st
  obtain ⟨j, run⟩ := (h.step i v w m).completes m' run
  exact ⟨w, y, j, hw, st', run⟩

theorem honest (h : Twin S T p q pair rel) {i} : ∀ {o}, S.semantics.honest p i o →
    T.semantics.honest q i o
  | some b, r => by
    obtain ⟨v, x, n, hv, st, run⟩ := r
    obtain ⟨w, hw, m⟩ := h.honest_left i v hv
    obtain ⟨y, st', m'⟩ := h.start_left i v w x m st
    obtain ⟨j, run⟩ := (h.step i v w m).completes m' run
    exact ⟨w, y, j, hw, st', run⟩
  | none, ⟨v, hv, bad⟩ => by
    obtain ⟨w, hw, m⟩ := h.honest_left i v hv
    refine ⟨w, hw, ?_⟩
    rcases bad with none | ⟨x, st, bad⟩
    · refine .inl fun y st => ?_
      obtain ⟨x, st', _⟩ := h.start_right i v w y m st
      exact none x st'
    · obtain ⟨y, st', m'⟩ := h.start_left i v w x m st
      exact .inr ⟨y, st', fun ok => bad ((h.step i v w m).flip.settle m' ok)⟩

/-- The two programs have the same meaning at every input: the same results for every accepted
prover, the same honest results, and the same honest failures. No premise about the source. -/
theorem same (h : Twin S T p q pair rel) (i : I) :
    (∀ b, S.semantics.possible p i b ↔ T.semantics.possible q i b) ∧
    ∀ o, S.semantics.honest p i o ↔ T.semantics.honest q i o :=
  ⟨fun _ => ⟨h.possible, h.flip.possible⟩, fun _ => ⟨h.honest, h.flip.honest⟩⟩

/-- `Defined` moves along the pass in both directions. -/
theorem defined (h : Twin S T p q pair rel) (legal : T.admissible q)
    (d : Defined S.semantics p) : Defined T.semantics q where
  inhabited := d.inhabited
  legal := legal
  total i := by obtain ⟨b, r⟩ := d.total i; exact ⟨b, h.honest r⟩
  safe i bad := d.safe i (h.flip.honest bad)

/-- So does `Settled`. -/
theorem settled (h : Twin S T p q pair rel) (s : S.Settled p) : T.Settled q :=
  fun i b k => h.honest (s i b (h.flip.possible k))

theorem preserves (h : Twin S T p q pair rel) (legal : T.admissible q)
    (d : Defined S.semantics p) (settled : S.Settled p) :
    Preserves S.semantics T.semantics p q :=
  ⟨d, legal, (h.defined legal d).safe, fun _ _ => h.flip.possible,
    fun i b r => h.honest (settled i b r)⟩

end Twin

end HairyCairoSpec.Simulation
