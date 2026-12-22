import HairyCairoSpec.EndToEnd.Closed
import HairyCairoSpec.EndToEnd.Observation
import HairyCairoSpec.Target.Platform

/-! # A whole-program result as a pass of the end-to-end statement

`endToEnd` turns `Preserves s (casm …)` into `EndToEnd` over `platform`, restricted to the
placements at which the reference prover is known to complete (`Abi.honestly`). The prover of the
receipt is the staged one: `leftBehind` is the memory that its run leaves, and a run that does not
complete leaves nothing, so honest failures stay failures (`staged_honest`, `staged_fails`).

Two weaker claims have their own names, so that neither can be mistaken for `EndToEnd` or `Correct`.

- `UpToPanicData`: outcomes are `Blurred`. That a panic happened is compared, its data is not.
- `SoundOnly`: the `sound` half of `Correct` on stated inputs. It does not say that a run exists.

`sound_everywhere` gives `SoundOnly` at every placement a verifier accepts, also the packed ones
that `Abi.honestly` leaves out. See docs/spec/21-target-progress.md section 21.12.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source HairyCairoSpec.EndToEnd

variable {P P' I O Q R K L : Type}

/-! ## The staged prover as the prover of a receipt -/

/-- HONEST ONLY. The placements at which the reference prover is asked to complete. -/
def Abi.honestly (abi : Abi P I) (b : P) (i : I) (l : Layout) : Prop :=
  l.Honest (abi.code b).length (abi.args i).length (abi.base i)

/-- Every placement that a verifier accepts. -/
def anywhere (_ : P) (_ : I) (_ : Layout) : Prop := True

/-- HONEST ONLY. The prover's run at this placement completes in `σ` after `n` steps. -/
def Finishes (abi : Abi P I) (π : Prover P) (b : P) (i : I) (s : Loading) (n : Nat) (σ : Config) :
    Prop :=
  Plays (π b s.layout.base) s.layout.fin n (abi.begin b i s.layout s.entry) σ ∧
    Accepts abi b i s.layout s.entry σ.mem n σ.reg ∧
    Tight σ.mem σ.reg (abi.base i) (abi.slot i) ∧ (result abi i σ.mem σ.reg).isSome

open Classical in
/-- HONEST ONLY. The memory that the staged prover leaves. A run that does not complete leaves an
empty memory, which no verifier accepts. -/
noncomputable def leftBehind (abi : Abi P I) (π : Prover P) : EndToEnd.Prover P I Q R Loading :=
  fun b i s _ => if h : ∃ σ n, Finishes abi π b i s n σ then h.choose.mem.fill else fun _ => none

variable {abi : Abi P I} {view : View I O} {π : Prover P} {b : P} {i : I} {o : O} {n : Nat}
  {place : P → I → Layout → Prop}

theorem leftBehind_eq {s : Loading} {σ : Config} (h : Finishes abi π b i s n σ) (e : Env Q R) :
    leftBehind abi π b i s e = σ.mem.fill := by
  have x : ∃ σ n, Finishes abi π b i s n σ := ⟨σ, n, h⟩
  obtain ⟨k, own⟩ := x.choose_spec
  have same := (own.1.arrival h.1 own.2.1.done h.2.1.done).2
  simp only [leftBehind, dite_eq_left x, same]

/-- A completed run is shown, with the steps it took. -/
theorem Finishes.shows {s : Loading} {σ : Config} (h : Finishes abi π b i s n σ)
    (entry : abi.entry b i s.entry) (there : place b i s.layout) (e : Env Q R) :
    (platform (Q := Q) (R := R) abi view place).fits b i s ∧
      EndToEnd.Shows (platform (Q := Q) (R := R) abi view place) b i s (leftBehind abi π b i s e) []
        (view i (result abi i σ.mem σ.reg)) n := by
  rw [leftBehind_eq h]
  obtain ⟨-, acc, tight, some⟩ := h
  obtain ⟨cells, read⟩ := Option.isSome_iff_exists.mp some
  have full := acc.fill fun q hq => by
    obtain ⟨Q, own, _⟩ := tight q hq
    simp [own]
  obtain ⟨fits, acc'⟩ := (accepts_iff (Q := Q) (R := R) (view := view) (place := place) (s := s)).mpr
    ⟨⟨σ.mem.fill_total, entry, full⟩, there⟩
  refine ⟨fits, .ran rfl acc' ?_⟩
  simp only [platform, result] at read ⊢
  rw [stackRef_mono σ.mem.fill_le read, read]

/-- What the platform shows is an accepted run of `Target`. The cost is its number of steps. -/
theorem shows_accepts {s : Loading} {m : Memory} {tr : Trace Q R} {k : Nat}
    (fits : (platform (Q := Q) (R := R) abi view place).fits b i s)
    (h : EndToEnd.Shows (platform abi view place) b i s m tr o k) :
    tr = [] ∧ ∃ z, (∀ a, (m a).isSome) ∧ abi.entry b i s.entry ∧
      Accepts abi b i s.layout s.entry m k z ∧ o = view i (result abi i m z) := by
  cases h with
  | refused no => cases no
  | @ran _ z _ _ _ _ acc eq =>
    cases eq
    obtain ⟨⟨total, entry, acc⟩, _⟩ := accepts_iff.mp ⟨fits, acc⟩
    exact ⟨rfl, z, total, entry, acc, rfl⟩

/-- The empty memory shows nothing, so what `leftBehind` shows is a completed run. -/
theorem shows_finishes {s : Loading} {e : Env Q R} {tr : Trace Q R} {k : Nat}
    (fits : (platform (Q := Q) (R := R) abi view place).fits b i s)
    (h : EndToEnd.Shows (platform abi view place) b i s (leftBehind abi π b i s e) tr o k) :
    tr = [] ∧ Completes abi view π b i s.layout s.entry o := by
  by_cases x : ∃ σ n, Finishes abi π b i s n σ
  · obtain ⟨σ, n, done⟩ := x
    have shown := (done.shows (view := view) (place := place) fits.1.entry fits.2 e).2
    obtain ⟨none, rfl, rfl⟩ := h.unique shown
    obtain ⟨run, acc, tight, some⟩ := done
    obtain ⟨cells, read⟩ := Option.isSome_iff_exists.mp some
    exact ⟨none, _, σ, cells, run, acc, tight, read, by rw [read]⟩
  · obtain ⟨_, _, total, _⟩ := shows_accepts fits h
    have := total 0
    simp only [leftBehind, dite_eq_right x] at this
    cases this

/-- **The honest answers of the receipt are those of the staged prover.** -/
theorem staged_honest {e : Env Q R} {tr : Trace Q R} :
    ((platform abi view abi.honestly).component (leftBehind abi π)).honest b i e (some (tr, o)) ↔
      tr = [] ∧ (casm abi view π).honest b i (some o) := by
  constructor
  · rintro ⟨s, k, fits, shown, _⟩
    obtain ⟨rfl, done⟩ := shows_finishes fits shown
    exact ⟨rfl, s.layout, s.entry, fits.2, fits.1.entry, done⟩
  · rintro ⟨rfl, l, a, honest, entry, k, σ, cells, run, acc, tight, read, rfl⟩
    have done : Finishes abi π b i ⟨l, a⟩ k σ := ⟨run, acc, tight, by simp [read]⟩
    obtain ⟨fits, shown⟩ := done.shows (view := view) (place := abi.honestly) entry honest e
    exact ⟨⟨l, a⟩, k, fits, read ▸ shown, trivial⟩

/-- **So are its failures.** The only other failure of `casm` is an input without an entry point,
which the platform calls inadmissible. -/
theorem staged_fails {e : Env Q R} (entry : ∃ a, abi.entry b i a) :
    ((platform (Q := Q) (R := R) abi view abi.honestly).component (leftBehind abi π)).honest b i e none ↔
      (casm abi view π).honest b i none := by
  constructor
  · rintro ⟨s, fits, no⟩
    refine ⟨s.layout, fits.2, .inr ⟨s.entry, fits.1.entry, fun o done => no ?_⟩⟩
    obtain ⟨k, σ, cells, run, acc, tight, read, _⟩ := done
    have done : Finishes abi π b i s k σ := ⟨run, acc, tight, by simp [read]⟩
    exact ⟨[], _, _, (done.shows fits.1.entry fits.2 e).2, trivial⟩
  · rintro ⟨l, honest, none | ⟨a, entry, no⟩⟩
    · exact (none _ entry.choose_spec).elim
    · refine ⟨⟨l, a⟩, ⟨⟨entry, honest.ok, honest.fits⟩, honest⟩, ?_⟩
      rintro ⟨tr, o, k, shown, _⟩
      exact no o (shows_finishes ⟨⟨entry, honest.ok, honest.fits⟩, honest⟩ shown).2

/-! ## The pass -/

/-- The target cost, given first, is within the printed one. -/
def atMost (_ : I) (target source : Nat) : Prop := target ≤ source

theorem atMost_trans (i : I) (x y z : Nat) (h : atMost i x y) (g : atMost i y z) : atMost i x z :=
  Nat.le_trans h g

/-- A printed bound on the steps of **every** accepted run, also of a dishonest prover's. -/
def Paced (abi : Abi P I) (b : P) (price : I → Nat) : Prop :=
  ∀ {i l e m n z}, (∀ a, (m a).isSome) → abi.entry b i e → Accepts abi b i l e m n z → n ≤ price i

/-- Without any analysis of the code: the trace bound of the platform. -/
theorem Paced.short (abi : Abi P I) (b : P) : Paced abi b fun _ => 2 ^ 48 := by
  intro _ _ _ _ _ _ _ _ acc
  have := acc.short
  simp only [maxGrowth] at this
  show _ ≤ 2 ^ 48
  omega

variable {s : Semantics P' I O} {a : P'} {A : Interface I Q R} {fine : O → Prop} {price : I → Nat}

/-- Every input has an honest placement, because the reference prover completes at one. -/
theorem honest_fits (h : Preserves s (casm abi view π) a b) (i : I) :
    ∃ x, (platform (Q := Q) (R := R) abi view abi.honestly).fits b i x := by
  obtain ⟨_, l, e, honest, entry, _⟩ := h.target.total i
  exact ⟨⟨l, e⟩, ⟨entry, honest.ok, honest.fits⟩, honest⟩

/-- Behaviours, in both directions, with the staged prover. -/
theorem staged (h : Preserves s (casm abi view π) a b) (A : Interface I Q R) :
    Refines A (closed s) ((platform abi view abi.honestly).component (leftBehind abi π)) a b := by
  refine ⟨((closed_iff A).mpr h).source, ⟨h.legal, honest_fits h⟩, ?_, ?_, ?_⟩
  · intro x bad
    obtain ⟨s, fits⟩ := honest_fits (Q := Q) (R := R) h x.1.1
    exact h.safe _ ((staged_fails ⟨_, fits.1.entry⟩).mp bad)
  · rintro x ⟨tr, o⟩ ⟨⟨s, m, k, fits, shown⟩, follows⟩
    obtain ⟨rfl, z, total, entry, acc, rfl⟩ := shows_accepts fits shown
    exact ⟨⟨rfl, h.reflect _ _ ⟨s.layout, m, total, s.entry, k, z, entry, acc, rfl⟩⟩, follows⟩
  · rintro x ⟨tr, o⟩ ⟨⟨rfl, run⟩, _⟩
    exact staged_honest.mpr ⟨rfl, h.realize _ _ run⟩

/-- **A whole-program result is a pass of the end-to-end statement**, against every host interface,
at the honest placements, with a printed bound on the steps. -/
theorem endToEnd (h : Preserves s (casm abi view π) a b) (paced : Paced abi b price)
    (settles : ∀ i o, s.possible a i o → fine o) (A : Interface I Q R) :
    EndToEnd A atMost fine (tariff s fun i _ => price i) (platform abi view abi.honestly) a b where
  observe := ⟨leftBehind abi π, staged h A⟩
  resources _ fits shown := by
    obtain ⟨rfl, z, total, entry, acc, rfl⟩ := shows_accepts fits shown
    exact ⟨_, ⟨⟨rfl, h.reflect _ _ ⟨_, _, total, _, _, z, entry, acc, rfl⟩⟩, rfl⟩, paced total entry acc⟩
  settles _ run := settles _ _ run.2

/-! ## Soundness alone -/

/-- **The `sound` half of `Correct`, on the inputs `dom`.** It is weaker than `Correct`: an artifact
for which no run is ever accepted satisfies it (`Controls.idle_sound`). `answers` says that at least
the source has a behaviour at each of these inputs. -/
structure SoundOnly (A : Interface I Q R) (rel : I → K → K → Prop) (fine : O → Prop)
    {s : Component P' I Q R O} (src : Meter s K) (m : Platform P I Q R O K L) (dom : I → Prop)
    (a : P') (b : P) : Prop where
  /-- Source and artifact are legal, and some input is meant. -/
  real : s.admissible a ∧ m.admissible b ∧ ∃ i, dom i
  /-- The source has a behaviour. Nothing is said about the artifact. -/
  answers : ∀ {i}, dom i → ∃ tr o, A.Conforms i [] tr ∧ s.accepts a i tr o
  /-- Whatever any prover shows is a settled source behaviour at an allowed cost. -/
  sound : ∀ {i l mem tr o k}, dom i → A.Conforms i [] tr → m.fits b i l →
    EndToEnd.Shows m b i l mem tr o k → fine o ∧ ∃ j, src.cost a i tr o j ∧ rel i k j

/-- The full claim is stronger. -/
theorem _root_.HairyCairoSpec.EndToEnd.Correct.soundOnly {rel : I → K → K → Prop}
    {s : Component P' I Q R O} {src : Meter s K} {m : Platform P I Q R O K L}
    (h : Correct A rel fine src m a b) : SoundOnly A rel fine src m (fun _ => True) a b where
  real := ⟨h.real.1, h.real.2.1, h.real.2.2.1.elim fun i => ⟨i, trivial⟩⟩
  answers {i} _ := by
    obtain ⟨l, fits⟩ := h.real.2.2.2 i
    obtain ⟨_, tr, o, _, shown, follows⟩ := h.provable (A.answer_ok i) fits
    have conforms := Interface.conforms_of_follows (A.answer_ok i) follows
    obtain ⟨_, _, cost, _⟩ := h.sound conforms fits shown
    exact ⟨tr, o, conforms, src.exact.mpr ⟨_, cost⟩⟩
  sound _ := h.sound

/-- Earlier passes compose in front of it. -/
theorem SoundOnly.compose {P₀ : Type} {rel up low : I → K → K → Prop} {dom : I → Prop}
    {s₀ : Component P₀ I Q R O} {s : Component P' I Q R O} {src₀ : Meter s₀ K} {src : Meter s K}
    {m : Platform P I Q R O K L} {c : P₀}
    (le : ∀ i x y z, low i x y → up i y z → rel i x z) (pass : Pass A up src₀ src c a)
    (h : SoundOnly A low fine src m dom a b) : SoundOnly A rel fine src₀ m dom c b where
  real := ⟨pass.observe.source.legal, h.real.2⟩
  answers d := by
    obtain ⟨tr, o, conforms, run⟩ := h.answers d
    exact ⟨tr, o, conforms, pass.observe.reflect_trace conforms run⟩
  sound d conforms fits shown := by
    obtain ⟨good, j, x, y⟩ := h.sound d conforms fits shown
    obtain ⟨j', x', y'⟩ := pass.resources _ _ _ j conforms x
    exact ⟨good, j', x', le _ _ _ _ y y'⟩

/-- **Soundness at every placement**, from backward preservation at the inputs `dom`. No prover
occurs in the premises. -/
theorem sound_everywhere {dom : I → Prop} (source : s.admissible a) (legal : abi.legal b)
    (some_ : ∃ i, dom i) (answers : ∀ i, dom i → ∃ o, s.possible a i o)
    (reflect : ∀ i o, dom i → (casm abi view π).possible b i o → s.possible a i o)
    (paced : Paced abi b price) (settles : ∀ i o, dom i → s.possible a i o → fine o)
    (A : Interface I Q R) :
    SoundOnly A atMost fine (tariff s fun i _ => price i) (platform abi view anywhere) dom a b where
  real := ⟨source, legal, some_⟩
  answers d := by
    obtain ⟨o, run⟩ := answers _ d
    exact ⟨[], o, trivial, rfl, run⟩
  sound d _ fits shown := by
    obtain ⟨rfl, z, total, entry, acc, rfl⟩ := shows_accepts fits shown
    have run := reflect _ _ d ⟨_, _, total, _, _, z, entry, acc, rfl⟩
    exact ⟨settles _ _ d run, _, ⟨⟨rfl, run⟩, rfl⟩, paced total entry acc⟩

/-! ## Outcomes without panic data -/

/-- An outcome in which the data of a panic is not given. It is a type of its own: `panicked` has
no data that a reader could take for the message. -/
inductive Blurred where
  /-- Any outcome except a panic, with everything `Outcome` has. -/
  | exactly (o : Outcome)
  /-- A panic, with the gas left. **Its data is unknown.** -/
  | panicked (gas : Nat)
  deriving DecidableEq, Repr

/-- Forget the data of a panic and nothing else (`blur_iff`). -/
def blur (o : Outcome) : Blurred :=
  match o.ending with
  | .panicked _ => .panicked o.gas
  | _ => .exactly o

/-- **What is lost.** Two outcomes look the same exactly if they are equal, or both are panics with
the same gas. -/
theorem blur_iff {x y : Outcome} : blur x = blur y ↔
    x = y ∨ ∃ d d' g, x = ⟨.panicked d, g⟩ ∧ y = ⟨.panicked d', g⟩ := by
  obtain ⟨x, g⟩ := x
  obtain ⟨y, k⟩ := y
  cases x <;> cases y <;> simp [blur]

/-- An outcome that a certified program may have. `exactly` never holds a panic in a claim, since
that would state its data. -/
def Blurred.Settled : Blurred → Prop
  | .exactly o => o.Settled ∧ blur o = .exactly o
  | .panicked _ => True

/-- **The end-to-end claim without panic data.** The same as `EndToEnd` in every other respect. A
program that panics with a wrong message satisfies it. -/
def UpToPanicData (A : Interface I Q R) (rel : I → K → K → Prop) {s : Component P' I Q R Blurred}
    (src : Meter s K) (m : Platform P I Q R Blurred K L) (a : P') (b : P) : Prop :=
  EndToEnd A rel Blurred.Settled src m a b

/-- Earlier passes compose, if they too compare outcomes without panic data. -/
theorem UpToPanicData.compose {P₀ : Type} {rel up low : I → K → K → Prop}
    {s₀ : Component P₀ I Q R Blurred} {s : Component P' I Q R Blurred} {src₀ : Meter s₀ K}
    {src : Meter s K} {m : Platform P I Q R Blurred K L} {c : P₀}
    (le : ∀ i x y z, low i x y → up i y z → rel i x z) (pass : Pass A up src₀ src c a)
    (h : UpToPanicData A low src m a b) : UpToPanicData A rel src₀ m c b :=
  EndToEnd.compose le pass h

/-! ## Another reader -/

/-- A reader behind a view is a view. -/
theorem casm_through {V : Type} (f : I → O → V) :
    (casm abi view π).through f = casm abi (fun i c => f i (view i c)) π := by
  refine Semantics.ext (fun _ => Iff.rfl) (fun b i v => ⟨?_, ?_⟩) (fun b i v => ⟨?_, ?_⟩) fun b i => ?_
  · rintro ⟨_, ⟨l, m, total, e, n, z, entry, acc, rfl⟩, rfl⟩
    exact ⟨l, m, total, e, n, z, entry, acc, rfl⟩
  · rintro ⟨l, m, total, e, n, z, entry, acc, rfl⟩
    exact ⟨_, ⟨l, m, total, e, n, z, entry, acc, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, e, ok, entry, n, σ, cells, run, acc, tight, read, rfl⟩, rfl⟩
    exact ⟨l, e, ok, entry, n, σ, cells, run, acc, tight, read, rfl⟩
  · rintro ⟨l, e, ok, entry, n, σ, cells, run, acc, tight, read, rfl⟩
    exact ⟨_, ⟨l, e, ok, entry, n, σ, cells, run, acc, tight, read, rfl⟩, rfl⟩
  · constructor
    · rintro ⟨l, ok, none | ⟨e, entry, no⟩⟩
      · exact ⟨l, ok, .inl none⟩
      · refine ⟨l, ok, .inr ⟨e, entry, ?_⟩⟩
        rintro _ ⟨n, σ, cells, run, acc, tight, read, _⟩
        exact no _ ⟨n, σ, cells, run, acc, tight, read, rfl⟩
    · rintro ⟨l, ok, none | ⟨e, entry, no⟩⟩
      · exact ⟨l, ok, .inl none⟩
      · refine ⟨l, ok, .inr ⟨e, entry, ?_⟩⟩
        rintro _ ⟨n, σ, cells, run, acc, tight, read, _⟩
        exact no _ ⟨n, σ, cells, run, acc, tight, read, rfl⟩

theorem sierra_through {V : Type} (x : Meaning P I) (f : I → O → V) :
    (sierra x view).through f = sierra x fun i c => f i (view i c) := by
  have same : ∀ p i v, ((sierra x view).through f).possible p i v ↔
      (sierra x fun i c => f i (view i c)).possible p i v := by
    intro p i v
    constructor
    · rintro ⟨_, ⟨H, vs, ret, rfl⟩, rfl⟩
      exact ⟨H, vs, ret, rfl⟩
    · rintro ⟨H, vs, ret, rfl⟩
      exact ⟨_, ⟨H, vs, ret, rfl⟩, rfl⟩
  exact Semantics.ext (fun _ => Iff.rfl) same same fun _ _ => Iff.rfl

end HairyCairoSpec.Target
