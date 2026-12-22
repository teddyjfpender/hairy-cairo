import HairyCairoSpec.EndToEnd.Open

/-!
# Programs that ask nothing

An existing receipt proves `Preserves` for a program without host requests. `closed` views such
a meaning as an open component whose only trace is empty, and `closed_iff` shows that nothing is
gained or lost. The cost of a source comes from a printed tariff, because Cairo source has none.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Source

variable {P P' I Q R O K : Type}

/-- The same meaning with an empty trace. -/
def closed (s : Semantics P I O) : Component P I Q R O where
  admissible := s.admissible
  accepts p i t o := t = [] ∧ s.possible p i o
  honest p i _ y := match y with
    | some (t, o) => t = [] ∧ s.honest p i (some o)
    | none => s.honest p i none
  honest_accepts h := ⟨h.1, s.honest_possible h.2⟩
  honest_follows := by
    rintro _ _ _ _ _ ⟨rfl, _⟩
    trivial

/-- **The embedding is exact.** Against any interface, refinement of closed programs is the
existing contract. -/
theorem closed_iff {s : Semantics P I O} {t : Semantics P' I O} (A : Interface I Q R) {a : P}
    {b : P'} : Refines A (closed s) (closed t) a b ↔ Preserves s t a b := by
  let up (i : I) : A.Input := ⟨(i, A.answer i), A.answer_ok i⟩
  constructor
  · intro h
    refine ⟨⟨h.source.inhabited.elim fun x => ⟨x.1.1⟩, h.source.legal, ?_,
      fun i => h.source.safe (up i)⟩, h.legal, fun i => h.safe (up i), ?_, ?_⟩
    · intro i
      obtain ⟨⟨_, o⟩, -, run⟩ := h.source.total (up i)
      exact ⟨o, run⟩
    · exact fun i o run => (h.reflect (up i) ([], o) ⟨⟨rfl, run⟩, trivial⟩).1.2
    · exact fun i o run => (h.realize (up i) ([], o) ⟨⟨rfl, run⟩, trivial⟩).2
  · intro h
    refine ⟨⟨h.source.inhabited.elim fun i => ⟨up i⟩, h.source.legal, ?_,
      fun x => h.source.safe x.1.1⟩, h.legal, fun x => h.safe x.1.1, ?_, ?_⟩
    · intro x
      obtain ⟨o, run⟩ := h.source.total x.1.1
      exact ⟨([], o), rfl, run⟩
    · exact fun x y run => ⟨⟨run.1.1, h.reflect _ _ run.1.2⟩, run.2⟩
    · exact fun x y run => ⟨run.1.1, h.realize _ _ run.1.2⟩

/-- A printed tariff: the cost of an answer depends only on the invocation and the answer. -/
def tariff (s : Semantics P I O) (price : I → O → K) :
    Meter (closed s : Component P I Q R O) K where
  cost p i t o k := (t = [] ∧ s.possible p i o) ∧ k = price i o
  exact := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- An existing receipt is a pass when both sides use the same tariff. The tariff is printed, so
this says nothing about the cost of any execution. -/
theorem closed_pass {s : Semantics P I O} {t : Semantics P' I O} (A : Interface I Q R) {a : P}
    {b : P'} (h : Preserves s t a b) {rel : I → K → K → Prop} (refl : ∀ i k, rel i k k)
    (price : I → O → K) : Pass A rel (tariff s price) (tariff t price) a b := by
  refine ⟨(closed_iff A).mpr h, ?_⟩
  rintro i t o k - ⟨⟨rfl, run⟩, rfl⟩
  exact ⟨_, ⟨⟨rfl, h.reflect i o run⟩, rfl⟩, refl _ _⟩

end HairyCairoSpec.EndToEnd
