import HairyCairoSpec.Improve.Relation

/-!
# Properties that an improvement keeps

A property is proved once, about the old program. `Cheaper.carry` and `Cheaper.carry_blind` say when
it also holds for the new one. Neither looks at a program: each holds for every property of its class
and for every pair with `Cheaper`.

A property is about what a finished call shows (`Observation`): its exchanges with the host in order,
with the gas of each, and its ending with the gas that is left. Storage, events and calls of other contracts are
exchanges with the host. There are two classes.

* `Rising`: more gas cannot make the property false. This is the largest class for which a comparison like
  `AtLeast` is enough (`rising_iff`). An exact amount of gas is not in it. The property carries up to
  where the old program lacks gas.
* `GasBlind`: gas does not matter at all. If the property holds on all paths of the old program, whatever each gas
  test says, and whatever the host would answer to the same request at another gas level, it carries to every call
  without an exception.

`Cheaper.invariant` lifts the second form to finite histories of calls. How calls change the world is
a parameter there. A call that comes in while another one runs is part of the replies of the host, so `next` has to
account for what it changes.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd

variable {P Q I : Type} {σ : Starved} {ok : I → Prop} {S : Level P I} {T : Level Q I} {a : P} {b : Q}

/-! ## Classes of properties -/

/-- What a finished call shows to the outside. -/
abbrev Observation := Trace Request Reply × Outcome

/-- The observation of a finished run. A failed withdrawal is not part of it, because no caller sees it. -/
def observed (y : Shown) : Observation := (asks y.1, y.2)

/-- More gas at any point cannot make the property false. -/
def Rising (φ : Observation → Prop) : Prop := ∀ x y, AtLeast x y → φ x → φ y

/-- An observation without its gas. -/
def content (x : Observation) : List (Felt × List (List Felt) × Answer) × Ending :=
  (x.1.map fun e => (e.request.selector, e.request.args, e.response.answer), x.2.ending)

/-- The property does not depend on gas. -/
def GasBlind (φ : Observation → Prop) : Prop := ∀ x y, content x = content y → φ x → φ y

theorem AtLeast.content_eq {x y : Observation} (h : AtLeast x y) : content x = content y := by
  induction h with
  | stop a => simp [content, a.ending]
  | ask a b _ ih =>
    simp only [content, Prod.mk.injEq] at ih
    simp [content, a.selector, a.args, b.answer, ih.1, ih.2]

/-- At the end the new run has at least as much gas. -/
theorem AtLeast.gas {x y : Observation} (h : AtLeast x y) : x.2.gas ≤ y.2.gas := by
  induction h with
  | stop a => exact a.gas
  | ask _ _ _ ih => exact ih

theorem AtLeast.refl : ∀ x : Observation, AtLeast x x
  | ([], o) => .stop (.refl o)
  | (⟨q, r⟩ :: t, o) => .ask (.refl q) (.refl r) (AtLeast.refl (t, o))

/-- What does not depend on gas is not hurt by more of it. -/
theorem GasBlind.rising {φ : Observation → Prop} (h : GasBlind φ) : Rising φ :=
  fun x y le => h x y le.content_eq

/-- What every exchange says without gas does not depend on gas. -/
theorem gasBlind_exchanges (ψ : Felt → List (List Felt) → Answer → Prop) :
    GasBlind fun x => ∀ e ∈ x.1, ψ e.request.selector e.request.args e.response.answer := by
  have same (x : Observation) : (∀ e ∈ x.1, ψ e.request.selector e.request.args e.response.answer) ↔
      ∀ c ∈ (content x).1, ψ c.1 c.2.1 c.2.2 := by simp [content]
  intro x y eq has
  exact (same y).mpr (eq ▸ (same x).mp has)

/-- The exchanges are the marks that are no failed withdrawal. -/
theorem mem_asks {q : Request} {r : Reply} : ∀ {t : List Mark}, ⟨q, r⟩ ∈ asks t ↔ .ask q r ∈ t
  | [] => by simp [asks]
  | .ask q' r' :: t => by simp [asks, mem_asks (t := t)]
  | .short :: t => by simp [asks, mem_asks (t := t)]

/-- At least `g x` gas is left, where `g` does not depend on gas. With a fixed budget this is an upper limit
of the cost. -/
theorem rising_gas {g : Observation → Nat} (blind : ∀ x y, content x = content y → g x = g y) :
    Rising fun x => g x ≤ x.2.gas :=
  fun x y le h => by
    have same := blind x y le.content_eq
    simp only at h ⊢
    exact same ▸ Nat.le_trans h le.gas

theorem Rising.and {φ ψ : Observation → Prop} (h : Rising φ) (g : Rising ψ) : Rising fun x => φ x ∧ ψ x :=
  fun x y le s => ⟨h x y le s.1, g x y le s.2⟩

theorem Rising.or {φ ψ : Observation → Prop} (h : Rising φ) (g : Rising ψ) : Rising fun x => φ x ∨ ψ x :=
  fun x y le s => s.imp (h x y le) (g x y le)

theorem Same.content_eq {x y : Seen} (h : Same x y) : ∀ {o o'}, x.2 = some o → y.2 = some o' →
    content (asks x.1, o) = content (asks y.1, o') := by
  induction h with
  | cut => intro o o' e; cases e
  | stop => intro o o' e e'; cases e; cases e'; rfl
  | short _ ih => exact ih
  | ask p q r _ ih =>
    intro o o' e e'
    have := ih e e'
    simp only [content, Prod.mk.injEq] at this
    simp [content, asks, p, q, r, this.1, this.2]

/-- Both sides of `Same` are finished, or neither is. -/
theorem Same.finished {x y : Seen} (h : Same x y) {o' : Outcome} (e : y.2 = some o') : ∃ o, x.2 = some o := by
  induction h with
  | cut => cases e
  | stop => exact ⟨_, rfl⟩
  | short _ ih | ask _ _ _ _ ih => exact ih e

/-- **A finished new run belongs to a finished old one with at most as much gas at each point, or the old one stopped
where it lacked gas.** -/
theorem Upto.finished {x y : Seen} (h : Upto σ x y) {o' : Outcome} (e : y.2 = some o') :
    (∃ o, x.2 = some o ∧ AtLeast (asks x.1, o) (asks y.1, o')) ∨ (x.2 = none ∧ ¬ Solvent σ x.1) := by
  induction h with
  | cut => cases e
  | stop le => cases e; exact .inl ⟨_, rfl, .stop le⟩
  | ask p q _ ih =>
    rcases ih e with ⟨o, eq, le⟩ | ⟨unfinished, no⟩
    · exact .inl ⟨o, eq, .ask p q le⟩
    · exact .inr ⟨unfinished, fun s => no fun m mem => s m (List.mem_cons_of_mem _ mem)⟩
  | short _ ih =>
    exact (ih e).imp id fun ⟨unfinished, _⟩ => ⟨unfinished, fun s => s _ (List.mem_cons_self ..)⟩
  | lacked => exact .inr ⟨rfl, fun s => s _ (List.mem_cons_self ..)⟩
  | starved _ out =>
    refine .inr ⟨rfl, fun s => ?_⟩
    have := s _ (List.mem_cons_self ..)
    simp only [out] at this
    cases this

/-! ## The theorems -/

/-- **The exception.** The old program has a run at this input that agrees with `y` up to a point where it lacks gas: a
withdrawal fails, or a call comes back out of gas. The comparison ends there, and `y` went on. -/
def Lacked (σ : Starved) (S : Level P I) (a : P) (i : I) (y : Shown) : Prop :=
  ∃ t, S.runs a i (t, none) ∧ ¬ Solvent σ t ∧ Upto σ (t, none) (y.1, some y.2)

/-- **Prove a property of the old program once, and it holds for the new one**, up to where the old one lacks gas.
The property may speak about gas, as long as more gas cannot make it false. -/
theorem Cheaper.carry (h : Cheaper σ ok S T a b) {i : I} (premise : ok i) {φ : Observation → Prop}
    (rising : Rising φ) (proved : ∀ x, S.real.possible a i x → φ (observed x))
    {y : Shown} (run : T.real.possible b i y) : φ (observed y) ∨ Lacked σ S a i y := by
  obtain ⟨⟨t, o⟩, old, upto⟩ := h.reflect i premise _ (T.finished.mp run)
  rcases upto.finished rfl with ⟨o, eq, le⟩ | ⟨eq, no⟩ <;> cases eq
  · exact .inl (rising _ _ le (proved (t, o) (S.finished.mpr old)))
  · exact .inr ⟨t, old, no, upto⟩

/-- **The same without the exception**, at an input where no run of the old program lacks gas. -/
theorem Cheaper.carry_funded (h : Cheaper σ ok S T a b) {i : I} (premise : ok i) {φ : Observation → Prop}
    (rising : Rising φ) (funded : ∀ x, S.runs a i x → Solvent σ x.1)
    (proved : ∀ x, S.real.possible a i x → φ (observed x)) {y : Shown} (run : T.real.possible b i y) :
    φ (observed y) :=
  (h.carry premise rising proved run).elim id fun ⟨_, old, no, _⟩ => (no (funded _ old)).elim

/-- **A property without gas carries to every finished call, also where the old program runs out of gas.** For this it
has to hold on all paths of the old program, whatever each gas test says, and whatever the host would answer to the
same request at another gas level (`Level.free`). Then nothing is asked of the host. A property that holds only for
the answers at the gas of the old program may not carry (`CarryControls.other_answers`). -/
theorem Cheaper.carry_blind (h : Cheaper σ ok S T a b) {i : I} {φ : Observation → Prop} (blind : GasBlind φ)
    (proved : ∀ x : Shown, S.free a i (x.1, some x.2) → φ (observed x)) {y : Shown}
    (run : T.real.possible b i y) : φ (observed y) := by
  obtain ⟨⟨t, o⟩, old, same⟩ := h.path run
  obtain ⟨o, rfl⟩ := same.finished rfl
  exact blind _ _ (same.content_eq rfl rfl) (proved (t, o) old)

/-! ## The first class cannot be larger -/

/-- A level with one run. -/
private def only (x : Shown) : Level Unit Unit where
  real := { admissible := fun _ => True, possible := fun _ _ y => y = x, honest := fun _ _ y => y = some x
            honest_possible := by rintro _ _ _ ⟨⟩; rfl }
  runs _ _ y := y = (x.1, some x.2)
  free _ _ y := y = (x.1, some x.2)
  steady _ _ := True
  finished := by intro _ _ t o; constructor <;> (intro h; cases h; rfl)
  runs_free := id

private theorem exists_marks {x y : Observation} (h : AtLeast x y) : ∃ t t' : List Mark,
    asks t = x.1 ∧ asks t' = y.1 ∧ Upto σ (t, some x.2) (t', some y.2) ∧ Same (t, some x.2) (t', some y.2) := by
  induction h with
  | @stop o o' le =>
    refine ⟨[], [], rfl, rfl, .stop le, ?_⟩
    obtain ⟨_, _⟩ := o; obtain ⟨_, _⟩ := o'; cases le.ending; exact .stop
  | @ask q q' r r' _ _ _ _ p g _ ih =>
    obtain ⟨t, t', e, e', u, s⟩ := ih
    exact ⟨.ask q r :: t, .ask q' r' :: t', by simp [asks, e], by simp [asks, e'], .ask p g u,
      .ask p.selector p.args g.answer s⟩

/-- **`Rising` is exactly the class that carries.** A property outside it fails for some improvement: the old
side has it and the new side does not, although neither lacks gas. -/
theorem rising_iff {φ : Observation → Prop} : Rising φ ↔
    ∀ (S T : Level Unit Unit), Cheaper σ (fun _ => True) S T () () →
      (∀ x, S.real.possible () () x → φ (observed x)) →
      ∀ y, T.real.possible () () y → φ (observed y) ∨ Lacked σ S () () y := by
  refine ⟨fun h S T le proved y run => le.carry trivial h proved run, fun h x y le has => ?_⟩
  obtain ⟨t, t', e, e', upto, same⟩ := exists_marks (σ := σ) le
  have good : Cheaper σ (fun _ => True) (only (t, x.2)) (only (t', y.2)) () () :=
    ⟨id, fun _ _ _ r => ⟨_, rfl, by cases r; exact upto⟩, fun _ _ r => ⟨_, rfl, by cases r; exact same⟩⟩
  have := h _ _ good (by rintro _ ⟨⟩; simpa [observed, e] using has) (t', y.2) rfl
  rcases this with done | ⟨_, no, _⟩
  · simpa [observed, e'] using done
  · cases no

/-! ## Finite histories of calls -/

/-- `w'` comes from `w` by finitely many finished calls, one after another. `run` says what a call can show,
`calls` which calls are possible in a world, with what its host answers, and `next` how a call changes the world. -/
inductive Leads {W : Type} (run : I → Shown → Prop) (calls : W → I → Prop) (next : W → I → Observation → W) :
    W → W → Prop
  /-- No call. -/
  | refl (w : W) : Leads run calls next w w
  /-- One call, and then the others. -/
  | step {w w' : W} {i : I} {y : Shown} : calls w i → run i y → Leads run calls next (next w i (observed y)) w' →
      Leads run calls next w w'

/-- What every call keeps, every finite history of calls keeps. -/
theorem Leads.keeps {W : Type} {run : I → Shown → Prop} {calls : W → I → Prop} {next : W → I → Observation → W}
    {Inv : W → Prop} (each : ∀ w i y, Inv w → calls w i → run i y → Inv (next w i (observed y))) {w w' : W}
    (history : Leads run calls next w w') (start : Inv w) : Inv w' := by
  induction history with
  | refl => exact start
  | step may shown _ ih => exact ih (each _ _ _ start may shown)

/-- **An invariant of the old program is one of the new program**, for every finite history of calls. Each call of the
old program has to keep it on all paths, whatever each gas test says, and whatever the host would answer to the same
request at another gas level. The new world may not depend on gas. -/
theorem Cheaper.invariant (h : Cheaper σ ok S T a b) {W : Type} {calls : W → I → Prop}
    {next : W → I → Observation → W} (blind : ∀ w i x y, content x = content y → next w i x = next w i y)
    {Inv : W → Prop} (proved : ∀ w i (x : Shown), Inv w → calls w i → S.free a i (x.1, some x.2) →
      Inv (next w i (observed x)))
    {w w' : W} (start : Inv w) (history : Leads (T.real.possible b) calls next w w') : Inv w' :=
  history.keeps (fun w i _ has may run => h.carry_blind (φ := fun x => Inv (next w i x))
    (fun x y same has => by simpa only [blind w i x y same] using has) (fun x path => proved w i x has may path) run) start

end HairyCairoSpec.Improve
