import HairyCairoChecker.Math.DirectRun

/-! # Rules whose mathematical reading is the Sierra relation itself

Many operations are already specified by a deterministic relation over
explicit values: a difference of integers, a point negation, a zero test.
For them the catalogue entry and the compiled rule meet at that relation.
A `Relation` record names the declaration, the registry implementation and
three facts: determinism, one admitted input with an outcome, and an
evaluator that answers every admitted input with an outcome. `rule` derives
the domain (the inputs with an outcome), the inhabitation and the law of a
`Direct.Rule`, so the refinement, hint independence and uniqueness of
`Direct.agree` apply to every such family without another proof.

The domain is defined by the relation and not by the evaluator, so an
evaluator that gives up on some input fails `total` and cannot shrink the
claim.
-/

namespace HairyCairoChecker.Math.Direct

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- A deterministic heap-independent operation read as its own relation. -/
structure Relation where
  /-- Stable key for withholding in tests. -/
  key : String
  /-- Reported rules version. -/
  version : String
  /-- Layout parameters. -/
  L : Type
  /-- Layouts are compared exactly. -/
  deq : DecidableEq L
  /-- Every generic name of the family. -/
  inventory : List String
  /-- Generic names admitted at one layout. -/
  names : L → List String
  /-- Number of generic arguments of the declaration. -/
  arity : L → Nat
  /-- Further check of the generic arguments that the registry does not make. -/
  typed : V1.Sierra → V1.Decl → L → Bool := fun _ _ _ => true
  /-- The layout of a registry selection, given the generic name. -/
  select : String → Impl → Option L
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
  /-- The relation is a function of its admitted inputs. -/
  det : ∀ l, Legal l → (sem l).Deterministic
  /-- Some admitted input has an outcome. -/
  sample : ∀ l, Legal l → ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys
  /-- The evaluator answers every admitted input that has an outcome. -/
  total : ∀ l, Legal l → ∀ R fresh xs b ys, (sem l).pre xs → (sem l).rel b xs ys →
    (Executable.step R fresh (impl l) xs).isSome

/-- Recover the layout from the registry's own selection. -/
def Relation.specialize (D : Relation) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option D.L :=
  p.implFor d ctx >>= D.select d.generic

/-- The fixed-layout rule of a relation. -/
def Relation.rule (D : Relation) : Rule where
  key := D.key
  names := D.inventory
  version := D.version
  L := D.L
  deq := D.deq
  specialize := D.specialize
  Nominal := fun p d l => (d.generic ∈ D.names l ∧ d.args.length = D.arity l) ∧ D.typed p d l = true
  nominal := fun _ _ _ => inferInstance
  Legal := D.Legal
  legal := D.legal
  impl := D.impl
  sem := D.sem
  sem_eq := D.sem_eq
  helper := D.helper
  account := D.account
  exact := true
  det := fun l legal _ => D.det l legal
  Dom := fun l xs => (D.sem l).pre xs ∧ ∃ b ys, (D.sem l).rel b xs ys
  dom := fun _ _ _ b ys pre rel => ⟨pre, b, ys, rel⟩
  inhabited := fun l legal =>
    let ⟨xs, b, ys, pre, rel⟩ := D.sample l legal
    ⟨xs, pre, b, ys, rel⟩
  total := fun l legal R fresh xs ⟨pre, b, ys, rel⟩ => by
    rw [Executable.run, Option.isSome_map]
    exact D.total l legal R fresh xs b ys pre rel
  Law := fun l xs b ys => (D.sem l).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- An admitted declaration has one of the names of its own layout, so an
execution at that layout cannot stand for another operation. -/
theorem Relation.named {D : Relation} {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : D.L}
    (h : (family D.rule).Admits p d ctx l) : d.generic ∈ D.names l ∧ d.args.length = D.arity l :=
  h.2.2.1.1

/-! ## Standalone frames

One executable test covers a whole concrete frame, so that a witness only
lists its cells, its end state and its steps.
-/

/-- Every range-check cell the fragment may read is below `2^128`. -/
def checkedCells (mem : Memory) (s : Registers) (c : Compiled) : Bool :=
  match c.rcBase with
  | none => true
  | some (cell, k) =>
    match cell.read mem s with
    | none => true
    | some p => (List.range (k + c.rcUses.eval mem s)).all fun j =>
        (mem (p.val + j)).all fun v => decide (v.val < 2 ^ 128)

theorem checkedCells_sound {mem : Memory} {s : Registers} {c : Compiled}
    (ok : checkedCells mem s c = true) : RcHyp mem s c := by
  intro cell k base p read j hj v hv
  unfold checkedCells at ok
  simp only [base, read] at ok
  have at_j := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  rw [hv] at at_j
  simpa using at_j

/-- A concrete frame: the built code from word one, explicit cells and the
run between two register states. -/
theorem frame {D : Rule} {l : D.L} (legal : D.Legal l) {T : Int} {rs : List RefExpr} {c : Compiled}
    {cells : List (Nat × Felt)} {ap fp : Nat} {t : Registers} {n : Nat} {xs : List Value}
    (built : (D.impl l).build T rs = some c) (loaded : Loaded (image c.code cells) 1 (wordsOf c.code))
    (small : ap < 2 ^ 64)
    (outside : ∀ br ∈ c.branches, ¬ InRange 1 c.size (br.exit.pc 1 c.size))
    (inputs : evalRefs (image c.code cells) ⟨1, ap, fp⟩ rs = some xs) (typed : (D.sem l).pre xs)
    (rc : checkedCells (image c.code cells) ⟨1, ap, fp⟩ c = true)
    (run : RunS (image c.code cells) (fun r => InRange 1 c.size r.pc) n ⟨1, ap, fp⟩ t)
    (exit : ¬ InRange 1 c.size t.pc) : Realized D l xs :=
  realized (s := ⟨1, ap, fp⟩) legal built
    ⟨loaded, by change 1 < 2 ^ 64; decide, small, outside, inputs, typed, checkedCells_sound rc, fun _ => rfl⟩ run exit

/-- The builder's code at the target 1000, as a closed term. -/
def codeOf (i : Impl) (rs : List RefExpr) : List Instr := ((i.build 1000 rs).map (·.code)).getD []

/-- One frame cell. -/
abbrev slot (n : Int) : RefExpr := [.deref ⟨.fp, n⟩]

/-- Two consecutive frame cells. -/
abbrev slots (n : Int) : RefExpr := [.deref ⟨.fp, n⟩, .deref ⟨.fp, n + 1⟩]

/-- The executable premises of a frame for the code built at the target 1000:
the cells lie behind the code, the exits leave it, the operands read `xs`, the range-check
cells are in range, and `n` instructions lead from `s` out of the code to `t`. -/
def replays (i : Impl) (rs : List RefExpr) (cells : List (Nat × Felt)) (s t : Registers) (n : Nat)
    (xs : List Value) : Bool :=
  (i.build 1000 rs).any fun c =>
    let mem := image c.code cells
    cells.all (fun c' => decide ((wordsOf c.code).length < c'.1)) && decide (s.ap < 2 ^ 64) &&
      decide (∀ br ∈ c.branches, ¬ InRange 1 c.size (br.exit.pc 1 c.size)) &&
      evalRefs mem s rs == some xs && checkedCells mem s c &&
      reaches mem (fun r => InRange 1 c.size r.pc) n s t && decide (¬ InRange 1 c.size t.pc)

/-- A frame whose test succeeds is a complete execution. The entry registers
are `ap = 60` and `fp = 50` unless a longer fragment needs more room. -/
theorem executed {D : Rule} {l : D.L} {i : Impl} (impl : D.impl l = i) {rs : List RefExpr}
    {cells : List (Nat × Felt)} {t : Registers} {n : Nat} {xs : List Value} (legal : D.Legal l)
    (typed : (D.sem l).pre xs) (ap : Nat := 60) (fp : Nat := 50)
    (ok : replays i rs cells ⟨1, ap, fp⟩ t n xs = true := by decide) : Realized D l xs := by
  subst impl
  obtain ⟨c, built, ok⟩ := (Option.any_eq_true ..).mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨behind, small⟩, outside⟩, inputs⟩, rc⟩, run⟩, exit⟩ := ok
  exact frame legal built (image_loaded behind) small outside inputs typed rc (followed run) exit

/-- Test a frame of the built code with explicit cells. -/
macro "derive_frame " i:term:max &" on " rs:term:max &" cells " m:term:max &" to " t:term:max
    &" steps " n:term:max &" legal " legal:term:max &" typed " typed:term:max : tactic => `(tactic|
  exact executed (i := $i) (rs := $rs) (cells := $m) (t := $t) (n := $n) rfl $legal $typed)

end HairyCairoChecker.Math.Direct
