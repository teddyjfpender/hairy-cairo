import HairyCairoChecker.Math.HeapDirect
import HairyCairoChecker.Math.Relation

/-! # Rules read as a relation over the write-once memory

The heap counterpart of `Direct.Relation`, for direct builders that read or
check memory cells: builtin records, dictionary accesses, boxed matches and
the curve accumulator. A `HeapRelation` names the declaration, the registry
implementation and an evaluator that only reads the given memory. The
evaluator returns the proof of the relation with its answer and must answer
every admitted input that has an outcome. `family` proves the rest once.

An outcome here states what the cells of the run contain. What an external
segment owes in those cells (a hash, a bitwise result, a consistent access
history, a fresh allocation) is a premise of `Law` where it is used at all.
It is never discharged by a row: the checker lists the matching indexed
obligation for the same statement separately.
-/

namespace HairyCairoChecker.Math

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- An operation read as its own relation in each heap. -/
structure HeapRelation where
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
  /-- The layout of a registry selection, given the generic name. -/
  select : String → Impl → Option L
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
  /-- Some admitted input has an outcome in some memory. -/
  sample : ∀ l, Legal l → ∃ H xs b ys, (sem l H).pre xs ∧ (sem l H).rel b xs ys
  /-- What a run chooses beyond its operands, usually the address of an allocation. -/
  Choice : Type := Felt
  /-- Evaluate in a memory for one choice. -/
  answer : ∀ l H, Choice → (xs : List Value) → Option (Executable.Witness (sem l H) xs)
  /-- The evaluator answers every admitted input that has an outcome. -/
  total : ∀ l, Legal l → ∀ H xs b ys, (sem l H).pre xs → (sem l H).rel b xs ys →
    ∃ fresh, (answer l H fresh xs).isSome
  /-- Mathematical reading of an outcome. -/
  Law : L → Heap → List Value → Nat → List Value → Prop
  /-- Every admitted outcome satisfies it. -/
  law : ∀ l H xs b ys, (sem l H).pre xs → (sem l H).rel b xs ys → Law l H xs b ys

namespace HeapRelation

variable (D : HeapRelation)

/-- Per-site admission: the exact name and arity, the side condition and the real registry. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : D.L) : Prop :=
  (d.generic ∈ D.names l ∧ d.args.length = D.arity l) ∧ D.Legal l ∧ p.implFor d ctx = some (D.impl l)

instance (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : D.L) :
    Decidable (Declared D p d ctx l) :=
  have := D.legal l
  by unfold Declared; infer_instance

/-- What a covered row means, for every layout of the builder. -/
structure Meaning (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : D.L) : Prop where
  /-- One of the names of this layout, with its number of arguments. -/
  nominal : d.generic ∈ D.names l ∧ d.args.length = D.arity l
  /-- The arithmetic side condition. -/
  legal : D.Legal l
  /-- The registry selects exactly this implementation. -/
  selected : p.implFor d ctx = some (D.impl l)
  /-- Every built fragment refines the relation in the run's own memory. -/
  refines : ∀ T ins c, (D.impl l).build T ins = some c → c.ImplementsH (D.sem l) ins
  /-- The relation has an outcome. -/
  inhabited : ∃ H xs b ys, (D.sem l H).pre xs ∧ (D.sem l H).rel b xs ys
  /-- The evaluator answers wherever an outcome exists, and correctly. -/
  total : ∀ H xs b ys, (D.sem l H).pre xs → (D.sem l H).rel b xs ys →
    ∃ fresh w, D.answer l H fresh xs = some w ∧ D.Law l H xs w.branch w.outputs
  /-- Every outcome has the mathematical reading. -/
  reading : ∀ H xs b ys, (D.sem l H).pre xs → (D.sem l H).rel b xs ys → D.Law l H xs b ys

variable {D} {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : D.L}

/-- The builder's refinement at the heap relation. -/
theorem refines {T : Int} {ins : List RefExpr} {c : Compiled}
    (built : (D.impl l).build T ins = some c) : c.ImplementsH (D.sem l) ins :=
  Impl.refines (D.helper l) (D.account l) (D.sem_eq l) built

/-- One proof for every relation and every layout. -/
theorem agree (h : Declared D p d ctx l) : Meaning D p d ctx l := by
  obtain ⟨nominal, legal, selected⟩ := h
  refine ⟨nominal, legal, selected, fun _ _ _ b => refines b, D.sample l legal, ?_, D.law l⟩
  intro H xs b ys pre rel
  obtain ⟨fresh, some⟩ := D.total l legal H xs b ys pre rel
  obtain ⟨w, eq⟩ := Option.isSome_iff_exists.mp some
  exact ⟨fresh, w, eq, D.law l H xs _ _ w.typed w.valid⟩

/-- The layout family of a relation. -/
def family (D : HeapRelation) : Layout.Family where
  key := D.key
  names := D.inventory
  version := fun _ => D.version
  L := D.L
  deq := D.deq
  specialize := fun p d ctx => p.implFor d ctx >>= D.select d.generic
  Declared := Declared D
  decidable := fun _ _ _ _ => inferInstance
  Meaning := Meaning D
  agree := agree

/-- An admitted declaration has one of the names of its own layout. -/
theorem named (h : (family D).Admits p d ctx l) :
    d.generic ∈ D.names l ∧ d.args.length = D.arity l := h.2.2.1

/-- A complete standalone execution in its own memory, with its exact
outcome and law. -/
def Realized (D : HeapRelation) (l : D.L) (xs : List Value) : Prop :=
  ∃ T rs c mem s t n, (D.impl l).build T rs = some c ∧ c.Setting (D.sem l mem) rs mem s xs ∧
    RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∃ b ys, c.Outcome (D.sem l mem) mem s t n xs b ys ∧ D.Law l mem xs b ys

/-- A concrete frame: the built code from word one, explicit cells and the
run between two register states. -/
theorem frame {T : Int} {rs : List RefExpr} {c : Compiled} {cells : List (Nat × Felt)}
    {ap fp : Nat} {t : Registers} {n : Nat} {xs : List Value}
    (built : (D.impl l).build T rs = some c)
    (loaded : Loaded (Direct.image c.code cells) 1 (wordsOf c.code)) (small : ap < 2 ^ 64)
    (outside : ∀ br ∈ c.branches, ¬ InRange 1 c.size (br.exit.pc 1 c.size))
    (inputs : evalRefs (Direct.image c.code cells) ⟨1, ap, fp⟩ rs = some xs)
    (typed : (D.sem l (Direct.image c.code cells)).pre xs)
    (rc : Direct.checkedCells (Direct.image c.code cells) ⟨1, ap, fp⟩ c = true)
    (run : RunS (Direct.image c.code cells) (fun r => InRange 1 c.size r.pc) n ⟨1, ap, fp⟩ t)
    (exit : ¬ InRange 1 c.size t.pc) : Realized D l xs := by
  have setting : c.Setting (D.sem l (Direct.image c.code cells)) rs (Direct.image c.code cells)
      ⟨1, ap, fp⟩ xs :=
    ⟨loaded, by change 1 < 2 ^ 64; decide, small, outside, inputs, typed,
      Direct.checkedCells_sound rc, fun _ => rfl⟩
  have run' := run.toRunIn (P := InRange 1 c.size) fun _ h => h
  obtain ⟨b, ys, out⟩ := refines built _ _ t n xs setting run' exit
  exact ⟨T, rs, c, _, _, t, n, built, setting, run', exit, b, ys, out, D.law l _ xs b ys typed out.rel⟩

/-- The heap version of `Direct.executed`. The operands are typed in the frame's own memory. -/
theorem executed {i : Impl} (impl : D.impl l = i) {rs : List RefExpr} {cells : List (Nat × Felt)}
    {t : Registers} {n : Nat} {xs : List Value}
    (typed : (D.sem l (Direct.image (Direct.codeOf i rs) cells)).pre xs) (ap : Nat := 60) (fp : Nat := 50)
    (ok : Direct.replays i rs cells ⟨1, ap, fp⟩ t n xs = true := by decide) : Realized D l xs := by
  subst impl
  obtain ⟨c, built, ok⟩ := (Option.any_eq_true ..).mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨behind, small⟩, outside⟩, inputs⟩, rc⟩, run⟩, exit⟩ := ok
  have code : Direct.codeOf (D.impl l) rs = c.code := by unfold Direct.codeOf; rw [built]; rfl
  exact frame built (Direct.image_loaded behind) small outside inputs (code ▸ typed) rc
    (Direct.followed run) exit

/-- The heap version of `derive_frame`. -/
macro "derive_heap_frame " i:term:max &" on " rs:term:max &" cells " m:term:max &" to " t:term:max
    &" steps " n:term:max &" typed " typed:term:max : tactic => `(tactic|
  exact HeapRelation.executed (i := $i) (rs := $rs) (cells := $m) (t := $t) (n := $n) rfl $typed
   )

/-- `derive_heap_frame` with the frame moved behind the longest fragments. -/
macro "derive_far_frame " i:term:max &" on " rs:term:max &" cells " m:term:max &" to " t:term:max
    &" steps " n:term:max &" typed " typed:term:max : tactic => `(tactic|
  exact HeapRelation.executed (i := $i) (rs := $rs) (cells := $m) (t := $t) (n := $n) rfl $typed
    (ap := 160) (fp := 150))

end HeapRelation

/-! ## Reading cells

A pointer is a field element while memory is indexed by natural numbers. A
fragment adds small offsets without reduction, so a pointer below `2^15`
can also stand for the address `PRIME` higher. The evaluators try both.
-/

namespace Cells

/-- Both natural addresses of a pointer. -/
def either {α : Type} (p : Felt) (f : Nat → Option α) : Option α := f p.val <|> f (PRIME + p.val)

theorem either_total {α : Type} {p : Felt} {f : Nat → Option α} {a : Nat}
    (at_a : Dictionary.Address p a) (some : (f a).isSome) : (either p f).isSome := by
  have cases : a = p.val ∨ a = PRIME + p.val := by
    obtain ⟨eq, small⟩ := at_a
    by_cases h : a < PRIME
    · exact .inl (by rw [eq, Nat.mod_eq_of_lt h])
    · have low : a - PRIME < PRIME := by rw [PRIME_eq] at *; omega
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt low] at eq
      omega
  unfold either
  rcases cases with rfl | rfl <;> simp [some]

/-- Consecutive cells from an address, with the proof that they are there. -/
def fetch (H : Heap) : (a n : Nat) → Option {ys : Value // ys.length = n ∧ H.Cells a ys}
  | _, 0 => some ⟨[], rfl, trivial⟩
  | a, n + 1 =>
    match h : H a with
    | none => none
    | some x => (fetch H (a + 1) n).map fun ys =>
        ⟨x :: ys.val, congrArg (· + 1) ys.property.1, h, ys.property.2⟩

theorem cells_unique {H : Heap} : ∀ {xs ys : Value} {a : Nat}, xs.length = ys.length →
    H.Cells a xs → H.Cells a ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, _, len, h, g => by
    cases h.1.symm.trans g.1
    rw [cells_unique (Nat.succ.inj len) h.2 g.2]

theorem fetch_total {H : Heap} : ∀ {ys : Value} {a n : Nat}, ys.length = n → H.Cells a ys →
    ∃ w, fetch H a n = some w ∧ w.val = ys
  | [], _, 0, _, _ => ⟨_, rfl, rfl⟩
  | y :: ys, a, n + 1, len, h => by
    obtain ⟨w, eq, _⟩ := fetch_total (Nat.succ.inj len) h.2
    have some : (fetch H a (n + 1)).isSome := by
      unfold fetch
      split
      · next none => cases h.1.symm.trans none
      · rw [eq]; rfl
    obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp some
    exact ⟨v, found, cells_unique (v.property.1.trans len.symm) v.property.2 h⟩

instance decidableCells (H : Heap) : (a : Nat) → (xs : Value) → Decidable (H.Cells a xs)
  | _, [] => .isTrue trivial
  | a, x :: xs =>
    have := decidableCells H (a + 1) xs
    inferInstanceAs (Decidable (H a = some x ∧ H.Cells (a + 1) xs))

/-- `n` cells can start at the address itself or, for a small pointer, one modulus higher. -/
def Near (n : Nat) (p : Felt) (a : Nat) : Prop :=
  a = p.val ∨ a = PRIME + p.val ∧ p.val + 1 + n ≤ 2 ^ 15

instance (n : Nat) (p : Felt) (a : Nat) : Decidable (Near n p a) := by
  unfold Near; infer_instance

theorem Near.split {n : Nat} {p : Felt} {a : Nat} (wide : n ≤ 2 ^ 15) (h : Near n p a) :
    ∃ (base : Felt) (k : Nat), k + n ≤ 2 ^ 15 ∧ p = base + Felt.ofInt k ∧ a = base.val + k := by
  rcases h with rfl | ⟨rfl, small⟩
  · refine ⟨p, 0, by omega, ?_, rfl⟩
    exact Fin.ext (by
      rw [Felt.val_add, show (Felt.ofInt (0 : Nat)).val = 0 by decide, Nat.add_zero,
        Nat.mod_eq_of_lt p.isLt])
  · have last : (Felt.ofInt (-1)).val = PRIME - 1 := by decide
    have pos : 0 < PRIME := by decide
    refine ⟨Felt.ofInt (-1), p.val + 1, small, ?_, by rw [last]; omega⟩
    apply Fin.ext
    have fits : p.val + 1 < PRIME := Nat.lt_of_le_of_lt (m := 2 ^ 15) (by omega) (by decide)
    rw [Felt.val_add, last, Felt.val_ofInt_of_nonneg (Int.natCast_nonneg _) (by omega),
      Int.toNat_natCast, show PRIME - 1 + (p.val + 1) = p.val + PRIME by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt p.isLt]

theorem Near.of {n : Nat} {p base : Felt} {k : Nat} (small : k + n ≤ 2 ^ 15) (wide : 0 < n)
    (eq : p = base + Felt.ofInt k) : Near n p (base.val + k) ∧ Dictionary.Address p (base.val + k) := by
  have fits : k < PRIME := by rw [PRIME_eq]; omega
  have val : p.val = (base.val + k) % PRIME := by
    rw [eq, Felt.val_add, Felt.val_ofInt_of_nonneg (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
  have lt := base.isLt
  refine ⟨?_, val, by omega⟩
  by_cases h : base.val + k < PRIME
  · exact .inl (by rw [val, Nat.mod_eq_of_lt h])
  · right
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega)] at val
    omega

/-- The place of one builtin record. -/
abbrev Placed (op : Builtin) (p : Felt) (a : Nat) : Prop := Near op.width p a

theorem Placed.split {op : Builtin} {p : Felt} {a : Nat} (h : Placed op p a) :
    ∃ (base : Felt) (k : Nat), k + op.width ≤ 2 ^ 15 ∧ p = base + Felt.ofInt k ∧ a = base.val + k :=
  Near.split (by cases op <;> decide) h

theorem Placed.of {op : Builtin} {p base : Felt} {k : Nat} (small : k + op.width ≤ 2 ^ 15)
    (eq : p = base + Felt.ofInt k) :
    Placed op p (base.val + k) ∧ Dictionary.Address p (base.val + k) :=
  Near.of small (by cases op <;> decide) eq

/-- Read the outputs of the builtin record that holds these inputs. -/
def record (op : Builtin) (H : Heap) (p : Felt) (xs : Value) :
    Option {ys : Value // op.Record H p xs ys} :=
  either p fun a =>
    if h : xs.length = op.inputs ∧ Placed op p a ∧ H.Cells a xs then
      (fetch H (a + op.inputs) op.outputs).map fun ys =>
        ⟨ys.val, h.1, ys.property.1, by
          obtain ⟨base, k, small, eq, rfl⟩ := h.2.1.split
          exact ⟨base, k, small, eq, h.2.2, ys.property.2⟩⟩
    else none

theorem record_total {op : Builtin} {H : Heap} {p : Felt} {xs ys : Value}
    (h : op.Record H p xs ys) : (record op H p xs).isSome := by
  obtain ⟨len, out, base, k, small, eq, before, after⟩ := h
  obtain ⟨placed, address⟩ := Placed.of small eq
  apply either_total address
  rw [dite_eq_left_of_eq_true (eq_true ⟨len, placed, before⟩)]
  obtain ⟨w, found, _⟩ := fetch_total out after
  rw [found]
  rfl

end Cells

end HairyCairoChecker.Math
