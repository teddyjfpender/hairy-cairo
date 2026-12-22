import HairyCairoChecker.Math.Layout
import HairyCairoChecker.SierraCasm.Executable

/-! # Fixed-layout families over directly lowered builders

The template for every family whose builder has a direct lowering (no
helper call and fixed accounting). A `Rule` names the generic IDs, the
version, a layout recovered from the declaration and the builder context,
a decidable nominal check and an arithmetic side condition. It supplies a
handful of small facts about the selected Sierra relation: determinism,
the exact input domain, totality of the executable evaluator on that
domain and a mathematical reading of every outcome.

`family` turns a rule into a `Layout.Family`. Its `agree` theorem is proved
once here for every rule and every layout. The builder's refinement comes
from `Impl.direct_sound`, which already quantifies over every list of
input references, every relative target and therefore every FP/AP offset,
range-check cell and displacement. Per site the checker only evaluates
`Declared`: the nominal check, the side condition and agreement with the
real registry.

A row makes no claim about the provenance of its operands, about
deferred or external settlement, or about cells written outside the
Sierra outputs (for example the consumed range-check words).
-/

namespace HairyCairoChecker.Math.Direct

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- One fixed-layout rule. Adding a family is filling in this record. -/
structure Rule where
  /-- Stable key for withholding in tests. -/
  key : String
  /-- Exact generic Sierra names. -/
  names : List String
  /-- Reported rules version. -/
  version : String
  /-- Layout parameters. -/
  L : Type
  /-- Layouts are compared exactly. -/
  deq : DecidableEq L
  /-- Recover the layout. -/
  specialize : V1.Sierra → V1.Decl → V1.ImplCtx → Option L
  /-- Nominal declaration check. -/
  Nominal : V1.Sierra → V1.Decl → L → Prop
  /-- The checker evaluates it. -/
  nominal : ∀ p d l, Decidable (Nominal p d l)
  /-- Arithmetic side condition on the layout. -/
  Legal : L → Prop
  /-- The checker evaluates it. -/
  legal : ∀ l, Decidable (Legal l)
  /-- The registry implementation for the layout. -/
  impl : L → Impl
  /-- Its heap-independent Sierra relation. -/
  sem : L → LibfuncSem
  /-- The registry relation at every run context. -/
  sem_eq : ∀ l R, (impl l).sem R = sem l
  /-- Direct lowering: no helper. -/
  helper : ∀ l, (impl l).helper = none
  /-- Direct lowering: fixed accounting. -/
  account : ∀ l, (impl l).account = none
  /-- Whether the relation fixes every output. A raw witness producer
  (`exact := false`) leaves cells open until a later verifier. -/
  exact : Bool
  /-- An exact relation is a function of its admitted inputs. -/
  det : ∀ l, Legal l → exact = true → (sem l).Deterministic
  /-- Mathematical input domain. -/
  Dom : L → List Value → Prop
  /-- Every admitted input with a Sierra outcome lies in the domain. -/
  dom : ∀ l, Legal l → ∀ xs b ys, (sem l).pre xs → (sem l).rel b xs ys → Dom l xs
  /-- The domain is inhabited for every legal layout. -/
  inhabited : ∀ l, Legal l → ∃ xs, Dom l xs
  /-- The executable evaluator is total on the domain. -/
  total : ∀ l, Legal l → ∀ R fresh xs, Dom l xs → (Executable.run R fresh (impl l) xs).isSome
  /-- Mathematical reading of an outcome. -/
  Law : L → List Value → Nat → List Value → Prop
  /-- Every outcome on the domain satisfies it. -/
  law : ∀ l, Legal l → ∀ xs b ys, Dom l xs → (sem l).rel b xs ys → Law l xs b ys

variable (D : Rule)

/-- Per-site admission: nominal declaration, side condition and the real registry. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : D.L) : Prop :=
  D.Nominal p d l ∧ D.Legal l ∧ p.implFor d ctx = some (D.impl l)

instance (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : D.L) :
    Decidable (Declared D p d ctx l) :=
  have := D.nominal p d l
  have := D.legal l
  by unfold Declared; infer_instance

/-- What a covered row means, for every layout of the builder. -/
structure Meaning (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : D.L) : Prop where
  /-- The nominal declaration. -/
  nominal : D.Nominal p d l
  /-- The arithmetic side condition. -/
  legal : D.Legal l
  /-- The registry selects exactly this implementation. -/
  selected : p.implFor d ctx = some (D.impl l)
  /-- Every built fragment, at every input reference list and target, refines the relation. -/
  refines : ∀ T ins c, (D.impl l).build T ins = some c → c.Implements (D.sem l) ins
  /-- For an exact rule, hints cannot change the branch or any output value. -/
  hints : D.exact = true → ∀ T ins c, (D.impl l).build T ins = some c →
    c.HintsConstrained (D.sem l) ins
  /-- The domain is inhabited. -/
  inhabited : ∃ xs, D.Dom l xs
  /-- Every admitted input with an outcome is in the domain. -/
  domain : ∀ xs b ys, (D.sem l).pre xs → (D.sem l).rel b xs ys → D.Dom l xs
  /-- Every domain input has an executable answer with its mathematical reading.
  For an exact rule it is the only outcome. -/
  total : ∀ R fresh xs, D.Dom l xs → ∃ b ys,
    Executable.run R fresh (D.impl l) xs = some (b, ys) ∧ (D.sem l).pre xs ∧ (D.sem l).rel b xs ys ∧
      (D.exact = true → ∀ b' ys', (D.sem l).rel b' xs ys' → b' = b ∧ ys' = ys) ∧ D.Law l xs b ys

variable {D} {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : D.L}

/-- The builder's refinement at the rule's relation. -/
theorem refines {T : Int} {ins : List RefExpr} {c : Compiled}
    (built : (D.impl l).build T ins = some c) : c.Implements (D.sem l) ins := by
  have proof := Impl.direct_sound (D.helper l) (D.account l) built 0
  have same : (fun H => (D.impl l).sem ⟨H, 0⟩) = fun _ => D.sem l := funext fun _ => D.sem_eq l _
  rw [same] at proof
  exact proof

/-- One proof for every rule and every layout. -/
theorem agree (h : Declared D p d ctx l) : Meaning D p d ctx l := by
  obtain ⟨nominal, legal, selected⟩ := h
  refine ⟨nominal, legal, selected, fun _ _ _ b => refines b,
    fun e _ _ _ b => hintsConstrained (D.det l legal e) (refines b),
    D.inhabited l legal, D.dom l legal, ?_⟩
  intro R fresh xs inside
  obtain ⟨⟨b, ys⟩, run⟩ := Option.isSome_iff_exists.mp (D.total l legal R fresh xs inside)
  obtain ⟨pre, rel⟩ := Executable.run_sound run
  rw [D.sem_eq] at pre rel
  exact ⟨b, ys, run, pre, rel, fun ex b' ys' rel' =>
    let e := D.det l legal ex xs b b' ys ys' pre rel rel'
    ⟨e.1.symm, e.2.symm⟩, D.law l legal xs b ys inside rel⟩

/-- The layout family of a rule. -/
def family (D : Rule) : Layout.Family where
  key := D.key
  names := D.names
  version := fun _ => D.version
  L := D.L
  deq := D.deq
  specialize := D.specialize
  Declared := Declared D
  decidable := fun _ _ _ _ => inferInstance
  Meaning := Meaning D
  agree := agree

end HairyCairoChecker.Math.Direct
