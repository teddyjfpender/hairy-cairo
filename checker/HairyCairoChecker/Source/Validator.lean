import HairyCairoSpec.Source.Contract

/-!
# Composable validators for source-level preservation

Each validator is executable and comes with a theorem for every input artifact and
candidate witness. Consumers choose the validator. Only artifacts and witnesses
come from producers. This is a library interface, independent of receipt formats.
-/

namespace HairyCairoChecker.Source

open HairyCairoSpec.Source

variable {A B C I O W V : Type}

/-- A checker for one edge of a translation chain. The policy is fixed in its type. -/
structure Validator (s : Semantics A I O) (t : Semantics B I O) (Evidence : Type) where
  /-- Run on the actual endpoints and the proposed witness. -/
  check : A → B → Evidence → Bool
  /-- Every success establishes all obligations, including admission and progress. -/
  sound : ∀ {a b w}, check a b w = true → Preserves s t a b

variable {s : Semantics A I O} {t : Semantics B I O} {u : Semantics C I O}

/-- Supply one intermediate artifact to both validators. No independent receipt or
equality claim about a second copy can substitute for checking this value. -/
def Validator.compose (first : Validator s t W) (second : Validator t u V) :
    Validator s u (B × W × V) where
  check a c proof :=
    first.check a proof.1 proof.2.1 && second.check proof.1 c proof.2.2
  sound h := by
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    exact (first.sound left).trans (second.sound right)

/-- A single impossible target observation rules out acceptance for every witness. -/
theorem Validator.reject_disagreement (v : Validator s t W) {a : A} {b : B}
    {i : I} {o : O} (target : t.possible b i o) (forbidden : ¬ s.possible a i o)
    (w : W) : v.check a b w = false := by
  cases h : v.check a b w with
  | false => rfl
  | true => exact (forbidden ((v.sound h).reflect i o target)).elim

/-- Even a correct guessed value cannot legalize an inadmissible source. -/
theorem Validator.reject_illegal (v : Validator s t W) {a : A}
    (illegal : ¬ s.admissible a) (b : B) (w : W) : v.check a b w = false := by
  cases h : v.check a b w with
  | false => rfl
  | true => exact (illegal (v.sound h).source.legal).elim

/-- Coverage is a separate positive obligation. Every source in the declared
domain has a certified translation. A checker that always rejects has no such
proof on an inhabited domain. -/
def Validator.Covers (v : Validator s t W) (domain : A → Prop) : Prop :=
  ∀ a, domain a → ∃ b w, v.check a b w = true

/-- To compose coverage, the second pass must cover the first pass's outputs. -/
theorem Validator.Covers.compose {first : Validator s t W} {second : Validator t u V}
    {left : A → Prop} {right : B → Prop}
    (h : first.Covers left) (k : second.Covers right)
    (closed : ∀ a b w, left a → first.check a b w = true → right b) :
    (first.compose second).Covers left := by
  intro a domain
  obtain ⟨b, w, l⟩ := h a domain
  obtain ⟨c, v, r⟩ := k b (closed a b w domain l)
  exact ⟨c, (b, w, v), Bool.and_eq_true_iff.mpr ⟨l, r⟩⟩

variable {R P : Type} {source : Semantics R I O} {execution : Semantics P I O}

/-- The verifier owns both readers. To extend a theorem to an external source
and an external artifact, supply proofs about their actual semantics. Merely
recovering the two internal representations does not establish either proof. -/
structure Boundary (source : Semantics R I O) (s : Semantics A I O)
    (t : Semantics B I O) (execution : Semantics P I O) where
  /-- Interpret the exact source closure and policy. -/
  readSource : R → Option A
  /-- Decode the exact artifact to be handed to the consumer. -/
  readArtifact : P → Option B
  /-- Prove source legality, resolution, and agreement on all inputs. -/
  elaborate : ∀ {r a}, readSource r = some a → Defined s a → Preserves source s r a
  /-- Connect every real accepting execution and every required honest run. -/
  execute : ∀ {p b}, readArtifact p = some b → Defined t b → Preserves t execution b p

/-- Check the endpoints directly. Any failed read rejects the candidate. -/
def Validator.bindEndpoints (v : Validator s t W) (d : Boundary source s t execution) :
    Validator source execution W where
  check r p w :=
    match d.readSource r, d.readArtifact p with
    | some a, some b => v.check a b w
    | _, _ => false
  sound := by
    intro r p w h
    cases hr : d.readSource r <;> cases hp : d.readArtifact p <;> simp [hr, hp] at h
    have middle := v.sound h
    exact ((d.elaborate hr middle.source).trans middle).trans (d.execute hp middle.target)

/-- Pure publication decision. The returned value is the exact checked candidate.
The caller must still bind its file I/O to this decision. -/
def Validator.authorize (v : Validator s t W) (a : A) (b : B) (w : W) : Option B :=
  if v.check a b w then some b else none

/-- No successful decision can substitute another artifact, leave the semantics
unproved, or rely on evidence for a different source. -/
theorem Validator.authorize_iff (v : Validator s t W) (a : A) (b actual : B) (w : W) :
    v.authorize a b w = some actual ↔
      actual = b ∧ v.check a b w = true ∧ Preserves s t a actual := by
  constructor
  · intro accepted
    unfold authorize at accepted
    split at accepted
    next ok =>
      cases accepted
      exact ⟨rfl, ok, v.sound ok⟩
    next => contradiction
  · rintro ⟨rfl, ok, _⟩
    simp [authorize, ok]

/-- A single bad execution rules out publication for every candidate witness,
including when the honest execution gives the right result. -/
theorem Validator.withhold (v : Validator s t W) {a : A} {b : B} {i : I} {o : O}
    (run : t.possible b i o) (forbidden : ¬ s.possible a i o) (w : W) :
    v.authorize a b w = none := by
  simp [authorize, v.reject_disagreement run forbidden w]

end HairyCairoChecker.Source
