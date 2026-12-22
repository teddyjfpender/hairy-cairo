import HairyCairoSpec.Source.Contract

/-!
# Programs that talk to a host

A contract asks its host for storage, events and calls, and continues with the reply. Its
behaviour is the ordered list of requests and replies together with an outcome. Nothing here
fixes who answers: `Interface` states what a reply may be, and `Component.under` closes a
program over every host that respects it. The result is an ordinary `Source.Semantics`, so
composition, uniqueness and validators are inherited from `Source.Contract`.
See docs/spec/19-end-to-end.md.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Source

/-- One exchange with the host. -/
structure Event (Q R : Type) where
  /-- What the program asked. -/
  request : Q
  /-- What it was told. -/
  response : R
  deriving DecidableEq

/-- Exchanges in the order in which they happened. -/
abbrev Trace (Q R : Type) := List (Event Q R)

/-- A host strategy. It sees the whole history, so a re-entrant call may change any later
answer. -/
abbrev Env (Q R : Type) := Trace Q R → Q → R

variable {P P' P'' I Q R O K : Type}

/-- The replies in the second trace are those the host gives after the first. -/
def Follows (e : Env Q R) : Trace Q R → Trace Q R → Prop
  | _, [] => True
  | h, x :: t => x.response = e h x.request ∧ Follows e (h ++ [x]) t

/-- The meaning of one representation, open to its host. -/
structure Component (P I Q R O : Type) where
  /-- Static legality. -/
  admissible : P → Prop
  /-- Some accepting witness, honest or not, shows this trace and outcome. There is no premise
  about who answered. -/
  accepts : P → I → Trace Q R → O → Prop
  /-- A maximal honest run against one host. `none` is a run that shows nothing. -/
  honest : P → I → Env Q R → Option (Trace Q R × O) → Prop
  /-- An honest run is accepted. -/
  honest_accepts : ∀ {p i e t o}, honest p i e (some (t, o)) → accepts p i t o
  /-- An honest run reports the replies the host gave. -/
  honest_follows : ∀ {p i e t o}, honest p i e (some (t, o)) → Follows e [] t

/-- What a program may assume about replies, including those of the contracts it calls. This is
the only premise about the outside world in the top-level statement. -/
structure Interface (I Q R : Type) where
  /-- The reply is allowed after this history. -/
  ok : I → Trace Q R → Q → R → Prop
  /-- One allowed host. -/
  answer : I → Env Q R
  /-- Every request has an allowed reply, so an interface cannot rule out all runs. -/
  answer_ok : ∀ i h q, ok i h q (answer i h q)

/-- The host only gives allowed replies. -/
def Interface.Meets (A : Interface I Q R) (i : I) (e : Env Q R) : Prop :=
  ∀ h q, A.ok i h q (e h q)

/-- Every reply in the second trace is allowed after the first. -/
def Interface.Conforms (A : Interface I Q R) (i : I) : Trace Q R → Trace Q R → Prop
  | _, [] => True
  | h, x :: t => A.ok i h x.request x.response ∧ A.Conforms i (h ++ [x]) t

/-- Runs against an allowed host only see allowed replies. -/
theorem Interface.conforms_of_follows {A : Interface I Q R} {i : I} {e : Env Q R}
    (m : A.Meets i e) : ∀ {h t}, Follows e h t → A.Conforms i h t
  | _, [], _ => trivial
  | _, _ :: _, ⟨a, b⟩ => ⟨a ▸ m _ _, conforms_of_follows m b⟩

/-- Quantifying over strategies loses no trace. -/
theorem Interface.cover {A : Interface I Q R} {i : I} :
    ∀ {t h}, A.Conforms i h t → ∃ e, A.Meets i e ∧ Follows e h t
  | [], _, _ => ⟨A.answer i, A.answer_ok i, trivial⟩
  | x :: t, h, ⟨good, rest⟩ => by
    classical
    obtain ⟨e, meets, follows⟩ := Interface.cover rest
    let e' : Env Q R := fun k q => if k = h ∧ q = x.request then x.response else e k q
    refine ⟨e', ?_, by simp [e'], ?_⟩
    · intro k q
      by_cases c : k = h ∧ q = x.request
      · simp only [e', c, and_self, ite_true]; exact good
      · simp only [e', c, ite_false]; exact meets k q
    · have go : ∀ (u k : Trace Q R), h.length < k.length → Follows e k u → Follows e' k u := by
        intro u
        induction u with
        | nil => exact fun _ _ _ => trivial
        | cons y u ih =>
          intro k long ⟨a, b⟩
          have ne : ¬(k = h ∧ y.request = x.request) := fun c => by
            rw [c.1] at long; exact Nat.lt_irrefl _ long
          exact ⟨by simp only [e', ne, ite_false]; exact a, ih _ (by simp; omega) b⟩
      exact go t _ (by simp) follows

/-- A trace allowed by a stricter interface is allowed. -/
theorem Interface.Conforms.mono {A B : Interface I Q R} {i : I}
    (le : ∀ h q r, B.ok i h q r → A.ok i h q r) : ∀ {t h}, B.Conforms i h t → A.Conforms i h t
  | [], _, _ => trivial
  | _ :: _, _, c => ⟨le _ _ _ c.1, Conforms.mono le c.2⟩

/-- An invocation together with an allowed host. -/
abbrev Interface.Input (A : Interface I Q R) := {x : I × Env Q R // A.Meets x.1 x.2}

/-- Close a component with every allowed host. -/
def Component.under (s : Component P I Q R O) (A : Interface I Q R) :
    Semantics P A.Input (Trace Q R × O) where
  admissible := s.admissible
  possible p x y := s.accepts p x.1.1 y.1 y.2 ∧ Follows x.1.2 [] y.1
  honest p x y := s.honest p x.1.1 x.1.2 y
  honest_possible h := ⟨s.honest_accepts h, s.honest_follows h⟩

/-- Refinement of open programs: the same traces and outcomes against every allowed host. -/
abbrev Refines (A : Interface I Q R) (s : Component P I Q R O) (t : Component P' I Q R O)
    (a : P) (b : P') : Prop := Preserves (s.under A) (t.under A) a b

variable {A : Interface I Q R} {s : Component P I Q R O} {t : Component P' I Q R O}
  {a : P} {b : P'} {rel : I → K → K → Prop}

/-- An accepted target behaviour whose replies meet the interface is a source behaviour. -/
theorem Refines.reflect_trace (h : Refines A s t a b) {i : I} {tr : Trace Q R} {o : O}
    (c : A.Conforms i [] tr) (run : t.accepts b i tr o) : s.accepts a i tr o := by
  obtain ⟨e, m, f⟩ := Interface.cover c
  exact (h.reflect ⟨(i, e), m⟩ (tr, o) ⟨run, f⟩).1

/-- A source behaviour is reached by an honest target run against some allowed host. -/
theorem Refines.realize_trace (h : Refines A s t a b) {i : I} {tr : Trace Q R} {o : O}
    (c : A.Conforms i [] tr) (run : s.accepts a i tr o) :
    ∃ e, A.Meets i e ∧ t.honest b i e (some (tr, o)) := by
  obtain ⟨e, m, f⟩ := Interface.cover c
  exact ⟨e, m, h.realize ⟨(i, e), m⟩ (tr, o) ⟨run, f⟩⟩

/-- A theorem under weak assumptions serves every better environment. -/
theorem Refines.strengthen {B : Interface I Q R} (h : Refines A s t a b) (one : Nonempty I)
    (le : ∀ i h q r, B.ok i h q r → A.ok i h q r) : Refines B s t a b := by
  let up (x : B.Input) : A.Input := ⟨x.1, fun h q => le _ _ _ _ (x.2 h q)⟩
  obtain ⟨i⟩ := one
  exact ⟨⟨⟨⟨(i, B.answer i), B.answer_ok i⟩⟩, h.source.legal,
    fun x => h.source.total (up x), fun x => h.source.safe (up x)⟩, h.legal,
    fun x => h.safe (up x), fun x => h.reflect (up x), fun x => h.realize (up x)⟩

/-- An unwanted target behaviour with allowed replies refutes refinement. -/
theorem Refines.refuse {i : I} {tr : Trace Q R} {o : O} (c : A.Conforms i [] tr)
    (run : t.accepts b i tr o) (no : ¬ s.accepts a i tr o) : ¬ Refines A s t a b :=
  fun h => no (h.reflect_trace c run)

/-! ## Resources that a program cannot read -/

/-- A cost for each accepted run. Gas does not belong here, because a program can branch on it:
it is part of requests, replies and outcomes. -/
structure Meter (s : Component P I Q R O) (K : Type) where
  /-- Some accepting witness shows this behaviour at this cost. -/
  cost : P → I → Trace Q R → O → K → Prop
  /-- Metering neither adds nor removes a behaviour. -/
  exact : ∀ {p i t o}, s.accepts p i t o ↔ ∃ k, cost p i t o k

/-- Every target cost is allowed by a source cost of the same behaviour. Everywhere in this
directory the target cost is the first argument of `rel`. -/
def Bounded (rel : I → K → K → Prop) (A : Interface I Q R) {s : Component P I Q R O}
    {t : Component P' I Q R O} (m : Meter s K) (n : Meter t K) (a : P) (b : P') : Prop :=
  ∀ i tr o k, A.Conforms i [] tr → n.cost b i tr o k → ∃ j, m.cost a i tr o j ∧ rel i k j

/-- Cost bounds compose. The two passes may use different relations. -/
theorem Bounded.trans {up low : I → K → K → Prop}
    (le : ∀ i x y z, low i x y → up i y z → rel i x z)
    {u : Component P'' I Q R O} {c : P''} {m : Meter s K} {n : Meter t K} {l : Meter u K}
    (h : Bounded up A m n a b) (g : Bounded low A n l b c) : Bounded rel A m l a c := by
  intro i x o k conf run
  obtain ⟨j, mid, r⟩ := g i x o k conf run
  obtain ⟨j', src, r'⟩ := h i x o j conf mid
  exact ⟨j', src, le _ _ _ _ r r'⟩

/-- A pass between two metered representations: the same behaviours against every allowed host,
at related costs. This is the full relation that earlier passes must prove. -/
structure Pass (A : Interface I Q R) (rel : I → K → K → Prop) {s : Component P I Q R O}
    {t : Component P' I Q R O} (m : Meter s K) (n : Meter t K) (a : P) (b : P') : Prop where
  /-- Behaviours, in both directions, with progress. -/
  observe : Refines A s t a b
  /-- Costs. -/
  resources : Bounded rel A m n a b

/-- Vertical composition of passes. Behaviour and progress compose by `Preserves.trans`. -/
theorem Pass.trans {up low : I → K → K → Prop}
    (le : ∀ i x y z, low i x y → up i y z → rel i x z)
    {u : Component P'' I Q R O} {c : P''} {m : Meter s K} {n : Meter t K} {l : Meter u K}
    (h : Pass A up m n a b) (g : Pass A low n l b c) : Pass A rel m l a c :=
  ⟨Preserves.trans h.observe g.observe, h.resources.trans le g.resources⟩

/-! ## An executable source meaning -/

/-- A program as a function of the replies it receives. Every path is finite, while the depth
may grow with the replies. -/
inductive Tree (Q R O : Type) where
  /-- Finished. -/
  | done (o : O)
  /-- Ask the host and continue with its reply. -/
  | ask (q : Q) (k : R → Tree Q R O)
  /-- An ill-typed or unprovable state. It is never an outcome. -/
  | stuck

/-- The behaviours of a tree. -/
def Tree.takes : Tree Q R O → Trace Q R → O → Prop
  | .done o, [], o' => o' = o
  | .ask q k, x :: t, o => x.request = q ∧ (k x.response).takes t o
  | _, _, _ => False

/-- Run a tree against a host, after some history. -/
def Tree.run (e : Env Q R) : Tree Q R O → Trace Q R → Option (Trace Q R × O)
  | .done o, _ => some ([], o)
  | .stuck, _ => none
  | .ask q k, h => ((k (e h q)).run e (h ++ [⟨q, e h q⟩])).map fun y => (⟨q, e h q⟩ :: y.1, y.2)

/-- What the evaluator returns is an accepted behaviour of the tree. -/
theorem Tree.run_sound (e : Env Q R) (p : Tree Q R O) : ∀ {h t o}, p.run e h = some (t, o) →
    p.takes t o ∧ Follows e h t := by
  induction p with
  | done => intro h t o r; cases r; exact ⟨rfl, trivial⟩
  | stuck => intro h t o r; cases r
  | ask q k ih =>
    intro h t o r
    simp only [run, Option.map_eq_some_iff] at r
    obtain ⟨⟨u, z⟩, r, eq⟩ := r
    cases eq
    have := ih _ r
    exact ⟨⟨rfl, this.1⟩, rfl, this.2⟩

/-- Conversely every accepted behaviour is found by the evaluator. -/
theorem Tree.takes_run (e : Env Q R) (p : Tree Q R O) : ∀ {h t o}, p.takes t o →
    Follows e h t → p.run e h = some (t, o) := by
  induction p with
  | done => intro h t o r _; cases t <;> simp_all [takes, run]
  | stuck => intro h t o r; cases t <;> cases r
  | ask q k ih =>
    intro h t o r f
    cases t with
    | nil => cases r
    | cons x t =>
      obtain ⟨rq, rs⟩ := x
      obtain ⟨rfl, r⟩ := r
      obtain ⟨a, f⟩ := f
      simp only at a r
      simp only [run, ← a, ih _ r f, Option.map_some]

/-- Programs given by one tree per invocation. -/
def trees (I Q R O : Type) : Component (I → Tree Q R O) I Q R O where
  admissible _ := True
  accepts p i := (p i).takes
  honest p i e y := y = (p i).run e []
  honest_accepts h := (Tree.run_sound _ _ h.symm).1
  honest_follows h := (Tree.run_sound _ _ h.symm).2

/-- A tree has one behaviour against each host. -/
theorem trees_unique {p : I → Tree Q R O} {x : A.Input} {y z : Trace Q R × O}
    (hy : ((trees I Q R O).under A).possible p x y)
    (hz : ((trees I Q R O).under A).possible p x z) : y = z :=
  Option.some.inj ((Tree.takes_run _ _ hy.1 hy.2).symm.trans (Tree.takes_run _ _ hz.1 hz.2))

/-- A tree is defined exactly when no allowed host drives it into `stuck`. -/
theorem trees_defined {p : I → Tree Q R O} (one : Nonempty I)
    (safe : ∀ i e, A.Meets i e → ((p i).run e []).isSome) :
    Defined ((trees I Q R O).under A) p := by
  refine ⟨one.elim fun i => ⟨⟨(i, A.answer i), A.answer_ok i⟩⟩, trivial, ?_, ?_⟩
  · intro x
    obtain ⟨y, h⟩ := Option.isSome_iff_exists.mp (safe _ _ x.2)
    exact ⟨y, h.symm⟩
  · intro x h
    have := safe _ _ x.2
    rw [← (show none = (p x.1.1).run x.1.2 [] from h)] at this
    cases this

end HairyCairoSpec.EndToEnd
