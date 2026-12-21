import HairyCairoChecker.Math.Layout
import HairyCairoChecker.SierraCasm.Executable
import HairyCairoChecker.Source.Construct

/-! # Fixed-layout families whose relation reads the heap

The template of `Direct` for directly lowered builders whose Sierra
relation reads the run's write-once memory, such as `unbox` and
`into_box`. A `Rule` fills in the same small facts, stated per heap: the
input domain, totality of the executable evaluator, determinism where it
holds and a reading of every outcome. `family` turns a rule into a
`Layout.Family`; `agree` is proved once here for every rule and layout.

The refinement comes from `Impl.direct_sound`, which already quantifies
over every input reference list and relative target. The heap the
relation reads is the run's own memory (`Compiled.ImplementsH`). A row
makes no claim about how the heap cells were produced or who owns them.
-/

namespace HairyCairoChecker.Math.HeapDirect

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- One fixed-layout rule over a heap-reading relation. -/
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
  /-- Its Sierra relation, reading the heap. -/
  sem : L → HeapSem
  /-- The registry relation at every run context reads only the heap. -/
  sem_eq : ∀ l R, (impl l).sem R = sem l R.heap
  /-- Direct lowering: no helper. -/
  helper : ∀ l, (impl l).helper = none
  /-- Direct lowering: fixed accounting. -/
  account : ∀ l, (impl l).account = none
  /-- Whether the relation fixes every output in a given heap. -/
  exact : Bool
  /-- An exact relation is a function of its admitted inputs in each heap. -/
  det : ∀ l, Legal l → exact = true → ∀ H, (sem l H).Deterministic
  /-- Mathematical input domain in a heap. -/
  Dom : L → Heap → List Value → Prop
  /-- Every admitted input with a Sierra outcome lies in the domain. -/
  dom : ∀ l, Legal l → ∀ H xs b ys, (sem l H).pre xs → (sem l H).rel b xs ys → Dom l H xs
  /-- The domain is inhabited for every legal layout. -/
  inhabited : ∀ l, Legal l → ∃ H xs, Dom l H xs
  /-- The executable evaluator has an answer on the domain, for some
  allocation choice. -/
  total : ∀ l, Legal l → ∀ R xs, Dom l R.heap xs →
    ∃ fresh, (Executable.run R fresh (impl l) xs).isSome
  /-- Mathematical reading of an outcome. -/
  Law : L → Heap → List Value → Nat → List Value → Prop
  /-- Every outcome on the domain satisfies it. -/
  law : ∀ l, Legal l → ∀ H xs b ys, Dom l H xs → (sem l H).rel b xs ys → Law l H xs b ys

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
  /-- Every built fragment refines the relation in the run's own memory. -/
  refines : ∀ T ins c, (D.impl l).build T ins = some c → c.ImplementsH (D.sem l) ins
  /-- An exact relation is deterministic in every heap. -/
  deterministic : D.exact = true → ∀ H, (D.sem l H).Deterministic
  /-- The domain is inhabited. -/
  inhabited : ∃ H xs, D.Dom l H xs
  /-- Every admitted input with an outcome is in the domain. -/
  domain : ∀ H xs b ys, (D.sem l H).pre xs → (D.sem l H).rel b xs ys → D.Dom l H xs
  /-- Every domain input has an executable answer with its reading. -/
  total : ∀ R xs, D.Dom l R.heap xs → ∃ fresh b ys,
    Executable.run R fresh (D.impl l) xs = some (b, ys) ∧ (D.sem l R.heap).pre xs ∧
      (D.sem l R.heap).rel b xs ys ∧ D.Law l R.heap xs b ys

variable {D} {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : D.L}

/-- The builder's refinement at the rule's heap relation. -/
theorem refines {T : Int} {ins : List RefExpr} {c : Compiled}
    (built : (D.impl l).build T ins = some c) : c.ImplementsH (D.sem l) ins := by
  have proof := Impl.direct_sound (D.helper l) (D.account l) built 0
  have same : (fun H => (D.impl l).sem ⟨H, 0⟩) = D.sem l := funext fun H => D.sem_eq l ⟨H, 0⟩
  rw [same] at proof
  exact proof

/-- One proof for every rule and every layout. -/
theorem agree (h : Declared D p d ctx l) : Meaning D p d ctx l := by
  obtain ⟨nominal, legal, selected⟩ := h
  refine ⟨nominal, legal, selected, fun _ _ _ b => refines b, D.det l legal,
    D.inhabited l legal, D.dom l legal, ?_⟩
  intro R xs inside
  obtain ⟨fresh, some⟩ := D.total l legal R xs inside
  obtain ⟨⟨b, ys⟩, run⟩ := Option.isSome_iff_exists.mp some
  obtain ⟨pre, rel⟩ := Executable.run_sound run
  rw [D.sem_eq] at pre rel
  exact ⟨fresh, b, ys, run, pre, rel, D.law l legal R.heap xs b ys inside rel⟩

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

/-- A complete standalone execution in its own memory, with its exact
outcome and law. -/
def Realized (D : Rule) (l : D.L) (xs : List Value) : Prop :=
  ∃ T rs c mem s t n, (D.impl l).build T rs = some c ∧ c.Setting (D.sem l mem) rs mem s xs ∧
    RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∃ b ys, c.Outcome (D.sem l mem) mem s t n xs b ys ∧ D.Law l mem xs b ys

/-- The outcome and law of a constructed run follow from the generic proof. -/
theorem realized (legal : D.Legal l) {T : Int} {rs : List RefExpr} {c : Compiled} {mem : Memory}
    {s t : Registers} {n : Nat} {xs : List Value}
    (built : (D.impl l).build T rs = some c) (setting : c.Setting (D.sem l mem) rs mem s xs)
    (run : RunS mem (fun r => InRange s.pc c.size r.pc) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Realized D l xs := by
  have run' := run.toRunIn (P := InRange s.pc c.size) fun _ h => h
  obtain ⟨b, ys, out⟩ := refines built mem s t n xs setting run' exit
  have rel : (D.sem l mem).rel b xs ys := by
    obtain ⟨_, _, _, _, _, _, _, r⟩ := out
    exact r
  exact ⟨T, rs, c, mem, s, t, n, built, setting, run', exit, b, ys, out,
    D.law l legal mem xs b ys (D.dom l legal mem xs b ys setting.typed rel) rel⟩

end HairyCairoChecker.Math.HeapDirect
