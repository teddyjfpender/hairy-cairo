/-!
# Preservation across a checked translation

The consumer fixes the program types, operational meanings, input domain and observations.
An input includes the entire invocation context. An observation includes the whole visible
trace. A language panic or exhaustion of program gas is an observation. A stuck honest
execution is represented separately. See docs/spec/17-source-assurance.md.
-/

namespace HairyCairoSpec.Source

/-- Meaning of one representation under a fixed policy. All accepting executions count,
including those using arbitrary witnesses. Honest executions additionally expose failure. -/
structure Semantics (Program Input Observation : Type) where
  /-- Static admissibility, including the language version and defined entry points. -/
  admissible : Program → Prop
  /-- Observations permitted by the semantics, including any accepting target witness. -/
  possible : Program → Input → Observation → Prop
  /-- A maximal honest execution. A stuck execution gives `none`. -/
  honest : Program → Input → Option Observation → Prop
  /-- Every honest success is a possible observation. -/
  honest_possible : ∀ {p i o}, honest p i (some o) → possible p i o

variable {A B C I J O V : Type}

/-- A program has an honest execution at every admitted input and no honest execution
gets stuck. `I` is fixed externally and must represent the entire declared domain. -/
structure Defined (s : Semantics A I O) (a : A) : Prop where
  /-- An empty domain cannot discharge all obligations by contradiction. -/
  inhabited : Nonempty I
  /-- The program is legal in the selected profile. -/
  legal : s.admissible a
  /-- There is a real execution to account for at each input. -/
  total : ∀ i, ∃ o, s.honest a i (some o)
  /-- No honest path is stuck, even if another path gives an answer. -/
  safe : ∀ i, ¬ s.honest a i none

/-- Exact observational preservation for an explicitly admitted source and target.
The same input and observation occur on both sides. Neither the compiler nor its
certificate gets to select an input subset or project away a visible effect. -/
structure Preserves (s : Semantics A I O) (t : Semantics B I O) (a : A) (b : B) : Prop where
  /-- Source admission and progress have separate proofs. -/
  source : Defined s a
  /-- The emitted program is legal. -/
  legal : t.admissible b
  /-- Honest target executions cannot get stuck. -/
  safe : ∀ i, ¬ t.honest b i none
  /-- Soundness for every possible target observation. -/
  reflect : ∀ i o, t.possible b i o → s.possible a i o
  /-- Every permitted source result is achievable by honest execution. -/
  realize : ∀ i o, s.possible a i o → t.honest b i (some o)

variable {s : Semantics A I O} {t : Semantics B I O} {u : Semantics C I O}
  {a : A} {b : B} {c : C}

/-- Progress transfers to the target. Refusing every execution cannot satisfy the contract. -/
theorem Preserves.target (h : Preserves s t a b) : Defined t b := by
  refine ⟨h.source.inhabited, h.legal, ?_, h.safe⟩
  intro i
  obtain ⟨o, run⟩ := h.source.total i
  exact ⟨o, h.realize i o (s.honest_possible run)⟩

/-- Composition uses the very same intermediate program and semantics. -/
theorem Preserves.trans (left : Preserves s t a b) (right : Preserves t u b c) :
    Preserves s u a c := by
  refine ⟨left.source, right.legal, right.safe, ?_, ?_⟩
  · exact fun i o run => left.reflect i o (right.reflect i o run)
  · exact fun i o run => right.realize i o (t.honest_possible (left.realize i o run))

/-- A permitted observation is preserved in both directions. -/
theorem Preserves.possible_iff (h : Preserves s t a b) (i : I) (o : O) :
    t.possible b i o ↔ s.possible a i o :=
  ⟨h.reflect i o, fun run => t.honest_possible (h.realize i o run)⟩

/-- Honest execution produces exactly the source observations. This also
excludes a stuck path for sources that allow several different answers. -/
theorem Preserves.honest_iff (h : Preserves s t a b) (i : I) (o : Option O) :
    t.honest b i o ↔ ∃ x, o = some x ∧ s.possible a i x := by
  constructor
  · intro run
    cases o with
    | none => exact False.elim (h.safe i run)
    | some x => exact ⟨x, rfl, h.reflect i x (t.honest_possible run)⟩
  · rintro ⟨x, rfl, possible⟩
    exact h.realize i x possible

/-- Two independently validated implementations of the same source preserve each other.
This applies to nondeterministic programs too. Every permitted observation on either
side has an honest realization on the other side. -/
theorem Preserves.parallel (left : Preserves s t a b) (right : Preserves s u a c) :
    Preserves t u b c :=
  ⟨left.target, right.legal, right.safe,
    fun i o h => (left.possible_iff i o).mpr (right.reflect i o h),
    fun i o h => right.realize i o (left.reflect i o h)⟩

/-- For a deterministic source, even different target witness choices agree on the
entire observation. The witnesses themselves need not coincide. -/
theorem Preserves.unique (h : Preserves s t a b) (i : I)
    (det : ∀ x y, s.possible a i x → s.possible a i y → x = y)
    {x y : O} (hx : t.possible b i x) (hy : t.possible b i y) : x = y :=
  det x y (h.reflect i x hx) (h.reflect i y hy)

/-- The same program at reindexed inputs. An entry point is one use: its input type maps into
the input type of the whole artifact. -/
def Semantics.comap (s : Semantics A I O) (g : J → I) : Semantics A J O where
  admissible := s.admissible
  possible a j := s.possible a (g j)
  honest a j := s.honest a (g j)
  honest_possible h := s.honest_possible h

/-- The same program seen through a fixed reader. Whoever owns the policy owns the reader. A
stuck honest execution stays stuck. -/
def Semantics.map (s : Semantics A I O) (f : O → V) : Semantics A I V where
  admissible := s.admissible
  possible a i v := ∃ o, s.possible a i o ∧ f o = v
  honest a i
    | some v => ∃ o, s.honest a i (some o) ∧ f o = v
    | none => s.honest a i none
  honest_possible := fun ⟨o, run, eq⟩ => ⟨o, s.honest_possible run, eq⟩

/-- The same program seen through a reader that also knows the input. `map` is the case where it
ignores the input. -/
def Semantics.through (s : Semantics A I O) (f : I → O → V) : Semantics A I V where
  admissible := s.admissible
  possible a i v := ∃ o, s.possible a i o ∧ f i o = v
  honest a i
    | some v => ∃ o, s.honest a i (some o) ∧ f i o = v
    | none => s.honest a i none
  honest_possible := fun ⟨o, run, eq⟩ => ⟨o, s.honest_possible run, eq⟩

/-- Two meanings with the same clauses are equal, so one may replace the other in any claim. -/
theorem Semantics.ext {s t : Semantics A I O} (legal : ∀ a, s.admissible a ↔ t.admissible a)
    (possible : ∀ a i o, s.possible a i o ↔ t.possible a i o)
    (honest : ∀ a i o, s.honest a i (some o) ↔ t.honest a i (some o))
    (fails : ∀ a i, s.honest a i none ↔ t.honest a i none) : s = t := by
  obtain ⟨_, _, h, _⟩ := s
  obtain ⟨_, _, k, _⟩ := t
  obtain rfl := funext fun a => propext (legal a)
  obtain rfl := funext fun a => funext fun i => funext fun o => propext (possible a i o)
  obtain rfl : h = k := funext fun a => funext fun i => funext fun o => propext (by
    cases o with
    | none => exact fails a i
    | some o => exact honest a i o)
  rfl

/-- Preservation holds on every nonempty family of inputs. -/
theorem Preserves.comap (h : Preserves s t a b) (g : J → I) (one : Nonempty J) :
    Preserves (s.comap g) (t.comap g) a b :=
  ⟨⟨one, h.source.legal, fun j => h.source.total (g j), fun j => h.source.safe (g j)⟩, h.legal,
    fun j => h.safe (g j), fun j => h.reflect (g j), fun j => h.realize (g j)⟩

/-- Preservation survives any common reader of the observations. -/
theorem Preserves.map (h : Preserves s t a b) (f : O → V) :
    Preserves (s.map f) (t.map f) a b := by
  refine ⟨⟨h.source.inhabited, h.source.legal, ?_, h.source.safe⟩, h.legal, h.safe, ?_, ?_⟩
  · intro i
    obtain ⟨o, run⟩ := h.source.total i
    exact ⟨f o, o, run, rfl⟩
  · rintro i _ ⟨o, run, eq⟩
    exact ⟨o, h.reflect i o run, eq⟩
  · rintro i _ ⟨o, run, eq⟩
    exact ⟨o, h.realize i o run, eq⟩

/-- The same for a reader that knows the input. -/
theorem Preserves.through (h : Preserves s t a b) (f : I → O → V) :
    Preserves (s.through f) (t.through f) a b := by
  refine ⟨⟨h.source.inhabited, h.source.legal, ?_, h.source.safe⟩, h.legal, h.safe, ?_, ?_⟩
  · intro i
    obtain ⟨o, run⟩ := h.source.total i
    exact ⟨f i o, o, run, rfl⟩
  · rintro i _ ⟨o, run, eq⟩
    exact ⟨o, h.reflect i o run, eq⟩
  · rintro i _ ⟨o, run, eq⟩
    exact ⟨o, h.realize i o run, eq⟩

/-- A pure, context-independent literal, for a language of closed expressions with
no further observable effects. Whole-program cost and effect preservation are separate. -/
def literal (I O : Type) : Semantics O I O where
  admissible _ := True
  possible value _ observed := observed = value
  honest value _ result := result = some value
  honest_possible h := Option.some.inj h

/-- A constant replacement is valid exactly when it is legal, safe and represents
every possible evaluation in every context. This applies to any source semantics. -/
theorem fold_iff {value : O} :
    Preserves s (literal I O) a value ↔
      Defined s a ∧ ∀ i o, s.possible a i o → o = value := by
  constructor
  · intro h
    exact ⟨h.source, fun i o run => Option.some.inj (h.realize i o run)⟩
  · rintro ⟨defined, same⟩
    refine ⟨defined, trivial, fun _ => nofun, ?_, ?_⟩
    · intro i o h
      obtain ⟨actual, run⟩ := defined.total i
      have step := s.honest_possible run
      have eq : o = actual := Eq.trans h (same i actual step).symm
      exact eq.symm ▸ step
    · exact fun i o run => congrArg some (same i o run)

/-- A source with different observations, even at different inputs, cannot be folded. -/
theorem no_fold_of_difference {i j : I} {x y : O} (hx : s.possible a i x)
    (hy : s.possible a j y) (different : x ≠ y) (value : O) :
    ¬ Preserves s (literal I O) a value := by
  intro h
  have same := (fold_iff.mp h).2
  exact different ((same i x hx).trans (same j y hy).symm)

end HairyCairoSpec.Source
