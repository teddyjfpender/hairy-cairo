import HairyCairoSpec.Simulation.Transition

/-! # Measured matching

`driver` is the side whose run is given, `follower` the side whose run is built. For the honest
direction the driver is the source. For the adversarial direction it is the target. The same
induction serves both. It uses no determinism and no property of the languages.

The order `lt` is needed at cut points where the driver did not move. Where it moved, the length
of its own finished run decreases.
-/

namespace HairyCairoSpec.Simulation

variable {X Y E R ι : Type}

/-- Matching along a given finished run of `driver`, from cut point to cut point. Either the
follower can finish with the same behaviour, or both sides reach related states having emitted
the same events, and the pair (remaining driver moves, index) has decreased. -/
def Matches (driver : Lts X E R) (follower : Lts Y E R) (M : ι → X → Y → Prop)
    (lt : ι → ι → Prop) : Prop :=
  ∀ k x y n b, M k x y → driver.Completes n x b →
    (∃ j, follower.Completes j y b) ∨
    ∃ es rest j n' k' x' y', b.1 = es ++ rest ∧ follower.Steps j y es y' ∧
      M k' x' y' ∧ driver.Completes n' x' ⟨rest, b.2⟩ ∧
      (n' < n ∨ (n' = n ∧ lt k' k))

/-- **Transfer.** Every finished run of the driver is a finished run of the follower with the
same behaviour. -/
theorem Matches.transfer {driver : Lts X E R} {follower : Lts Y E R} {M : ι → X → Y → Prop}
    {lt : ι → ι → Prop} (h : Matches driver follower M lt) (wf : WellFounded lt) :
    ∀ n k x y b, M k x y → driver.Completes n x b → ∃ j, follower.Completes j y b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n outer =>
  intro k
  induction k using wf.induction with
  | h k inner =>
  intro x y b m run
  rcases h k x y n b m run with done | ⟨es, rest, j, n', k', x', y', tr, p, m', run', dec⟩
  · exact done
  · have next : ∃ j, follower.Completes j y' ⟨rest, b.2⟩ := by
      rcases dec with small | ⟨rfl, small⟩
      · exact outer n' small k' x' y' _ m' run'
      · exact inner k' small x' y' _ m' run'
    obtain ⟨i, z, q, f⟩ := next
    exact ⟨j + i, z, tr ▸ p.trans q, f⟩

/-- Matchings compose through a middle system. The composite needs no order of its own. -/
theorem Matches.comp {Z κ : Type} {a : Lts X E R} {b : Lts Y E R} {c : Lts Z E R}
    {M : ι → X → Y → Prop} {N : κ → Y → Z → Prop} {lt : ι → ι → Prop} {lt' : κ → κ → Prop}
    (h : Matches a b M lt) (wf : WellFounded lt) (h' : Matches b c N lt')
    (wf' : WellFounded lt') :
    Matches a c (fun (_ : Unit) x z => ∃ k k' y, M k x y ∧ N k' y z) (fun _ _ => False) := by
  rintro - x z n o ⟨k, k', y, m, m'⟩ run
  obtain ⟨_, r⟩ := h.transfer wf n k x y o m run
  exact .inl (h'.transfer wf' _ k' y z o m' r)

/-- The order for matchings that never need one. -/
theorem noOrder : WellFounded (fun _ _ : ι => False) := ⟨fun _ => .intro _ fun _ h => h.elim⟩

/-- One driver move at a time, answered by any number of follower moves. -/
structure Stepwise (driver : Lts X E R) (follower : Lts Y E R) (M : X → Y → Prop) : Prop where
  /-- A finished driver is answered by finishing silently with the same outcome. -/
  finish : ∀ {x y r}, M x y → driver.final x r →
    ∃ j y', follower.Steps j y [] y' ∧ follower.final y' r
  /-- A move is answered with the same events. -/
  step : ∀ {x y e x'}, M x y → driver.step x e x' → ∃ j y', follower.Steps j y e y' ∧ M x' y'

theorem Stepwise.toMatches {driver : Lts X E R} {follower : Lts Y E R} {M : X → Y → Prop}
    (h : Stepwise driver follower M) :
    Matches driver follower (fun _ : Unit => M) (fun _ _ => False) := by
  rintro - x y n ⟨tr, r⟩ m ⟨u, p, f⟩
  cases p with
  | refl => obtain ⟨j, y', q, g⟩ := h.finish m f; exact .inl ⟨j, y', q, g⟩
  | cons a p =>
    obtain ⟨j, y', q, m'⟩ := h.step m a
    exact .inr ⟨_, _, j, _, (), _, y', rfl, q, m', ⟨u, p, f⟩, .inl (Nat.lt_succ_self _)⟩

/-- Termination of the follower gives termination of the driver. Here the order is essential:
otherwise a terminated follower could answer infinitely many driver moves with none. -/
theorem terminates_of_measured {driver : Lts X E R} {follower : Lts Y E R}
    {M : ι → X → Y → Prop} {lt : ι → ι → Prop} (wf : WellFounded lt)
    (step : ∀ {k x y e x'}, M k x y → driver.step x e x' →
      ∃ j k' y', follower.Steps j y e y' ∧ M k' x' y' ∧ (0 < j ∨ lt k' k))
    {k x y} (m : M k x y) (fin : follower.Terminates y) : driver.Terminates x := by
  have fin' : Acc (fun t s => ∃ n es, 0 < n ∧ follower.Steps n s es t) y := by
    clear m
    induction fin with
    | intro y _ ih =>
      refine .intro _ ?_
      rintro z ⟨n, es, pos, p⟩
      cases p with
      | refl => cases pos
      | @cons n _ e t es _ a p =>
        have at_t := ih t ⟨e, a⟩
        cases p with
        | refl => exact at_t
        | cons a' p => exact at_t.inv ⟨_, _, Nat.succ_pos _, .cons a' p⟩
  clear fin
  induction fin' generalizing k x with
  | intro y _ outer =>
  induction k using wf.induction generalizing x y with
  | h k inner =>
  refine .intro _ ?_
  rintro x' ⟨e, a⟩
  obtain ⟨j, k', y', p, m', dec⟩ := step m a
  cases j with
  | zero =>
    cases p
    rcases dec with h | h
    · cases h
    · exact inner k' h y ‹_› outer m'
  | succ j => exact outer y' ⟨_, _, Nat.succ_pos _, p⟩ m'

/-- Safety and termination of a driver that may have many successors. Allocation makes the Sierra
machine such a driver even in one fixed context, so determinism is not available there. -/
theorem settle_of_progress {driver : Lts X E R} {follower : Lts Y E R}
    {M : ι → X → Y → Prop} {lt : ι → ι → Prop} (wf : WellFounded lt)
    (step : ∀ {k x y e x'}, M k x y → driver.step x e x' →
      ∃ j k' y', follower.Steps j y e y' ∧ M k' x' y' ∧ (0 < j ∨ lt k' k))
    (live : ∀ {k x y}, M k x y → follower.Safe y → ¬ driver.Stuck x)
    {k x y} (m : M k x y) (safe : follower.Safe y) (fin : follower.Terminates y) :
    driver.Safe x ∧ driver.Terminates x := by
  refine ⟨?_, terminates_of_measured wf step m fin⟩
  intro n es t run
  clear fin
  induction run generalizing k y with
  | refl => exact live m safe
  | cons a _ ih => obtain ⟨_, _, _, q, m', _⟩ := step m a; exact ih m' (safe.after q)

end HairyCairoSpec.Simulation
