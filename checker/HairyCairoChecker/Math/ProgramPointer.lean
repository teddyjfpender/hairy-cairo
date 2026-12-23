import HairyCairoChecker.Math.Relation
import HairyCairoChecker.Math.CircuitData

/-! # Pointers obtained through a return in the loaded program

Four operations call a `ret` at a fixed distance, inside a constant segment
or right after the program, and compute a pointer from what the call saved:

* `get_builtin_costs` returns the word after the runner's `ret`, the pointer
  to the builtin price table;
* `local_into_box<T>` returns the address of the `n` local cells it was given,
  taken from the saved frame pointer;
* `const_as_box<C>` returns the address of the cells of the constant `C`;
* `get_circuit_descriptor<C>` returns the address of the serialized gate table
  with the number of additions and multiplications.

Their proof is `Compiled.Realizes` and not `ImplementsH`: the local run
includes the call and the return, and for a constant the words must be in the
loaded bytecode at the place the registry computed. The meaning below states
exactly that contract for every distance, width, constant, circuit and
operand reference.

The contents of the price table are the runner's: the checker keeps the
`runtime_table` obligation of the statement. No claim is made about who owns
a boxed cell.
-/

namespace HairyCairoChecker.Math.ProgramPointer

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/program-pointer/v1"

/-- The operation with the distance to its `ret` and its data. -/
inductive Shape where
  /-- Price table. -/
  | costs (delta : Nat)
  /-- Box of `n` local cells. -/
  | local_ (delta n : Nat)
  /-- Box of a constant, `skip` words after the `ret` of its segment. -/
  | constant (delta skip : Nat) (cells : List Int)
  /-- Gate table of a circuit. -/
  | circuit (delta : Nat) (l : Circuit.Layout)
  deriving DecidableEq

/-- Generic names of every shape. -/
def inventory := ["get_builtin_costs", "local_into_box", "const_as_box", "get_circuit_descriptor"]

/-- Generic name and number of arguments. -/
def name : Shape → String × Nat
  | .costs _ => ("get_builtin_costs", 0)
  | .local_ .. => ("local_into_box", 1)
  | .constant .. => ("const_as_box", 2)
  | .circuit .. => ("get_circuit_descriptor", 1)

/-- Registry implementation. -/
def impl : Shape → Impl
  | .costs d => .getBuiltinCosts d
  | .local_ d n => .localBox d n
  | .constant d k cs => .staticBox d k cs
  | .circuit d l => .circuitDesc d l

/-- The Sierra relation at the memory and program end of a run. -/
def sem : Shape → ExecSem
  | .costs _ => getBuiltinCosts
  | .local_ _ n => (intoBox n).atRun
  | .constant _ _ cs => (constBox cs).atRun
  | .circuit _ l => (Circuit.descriptor l).atRun

/-- The `ret` the operation calls. -/
def anchor : Shape → RetSite
  | .costs d | .local_ d _ => ⟨d, .runtime⟩
  | .constant d k cs => ⟨d, .constant k cs⟩
  | .circuit d l => ⟨d, .constant 0 l.words⟩

/-- The layout behind a registry selection. -/
def select : Impl → Option Shape
  | .getBuiltinCosts d => some (.costs d)
  | .localBox d n => some (.local_ d n)
  | .staticBox d k cs => some (.constant d k cs)
  | .circuitDesc d l => some (.circuit d l)
  | _ => none

/-- A boxed local has at least one cell. -/
def Legal : Shape → Prop
  | .local_ _ n => 0 < n
  | _ => True

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> unfold Legal <;> infer_instance

private def stores (H : Heap) : (a : Nat) → (xs : Sierra.Value) → Decidable (H.Cells a xs)
  | _, [] => .isTrue trivial
  | a, x :: xs =>
    have : Decidable (H.Cells (a+1) xs) := stores H (a+1) xs
    inferInstanceAs (Decidable (H a = some x ∧ H.Cells (a+1) xs))

private instance (H : Heap) (a : Nat) (xs : Sierra.Value) : Decidable (H.Cells a xs) := stores H a xs

/-- Evaluate with a proof of the relation. The extra value is the address. -/
def answer (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Sierra.Value) :
    Option (Executable.Witness (sem l R) xs) :=
  match l with
  | .costs _ => if h : xs = [] then some ⟨0, [[R.priceTable]], h, ⟨rfl, h, rfl⟩⟩ else none
  | .local_ _ n =>
    match xs with
    | [v] => if h : v.length = n ∧ R.heap.read fresh n = some v ∧ (n = 0 → fresh = 1) then
        some ⟨0, [[fresh]], ⟨v, rfl, h.1⟩, ⟨rfl, v, fresh, rfl, rfl, h.2⟩⟩ else none
    | _ => none
  | .constant _ _ cs =>
    if h : xs = [] ∧ R.heap.read fresh cs.length = some (cs.map Felt.ofInt) then
      some ⟨0, [[fresh]], h.1, ⟨rfl, h.1, fresh, rfl, h.2⟩⟩ else none
  | .circuit _ l =>
    if h : xs = [] ∧ R.heap.Cells fresh.val (l.words.map Felt.ofInt) then
      some ⟨0, [l.header fresh], h.1, ⟨rfl, h.1, fresh, rfl, h.2⟩⟩ else none

private theorem total (l : Shape) (R : RunContext) (xs : List Sierra.Value) (b : Nat)
    (ys : List Sierra.Value) (pre : (sem l R).pre xs) (rel : (sem l R).rel b xs ys) :
    ∃ fresh, (answer l R fresh xs).isSome := by
  cases l with
  | costs d =>
    refine ⟨0, ?_⟩
    have e : xs = [] := pre
    simp [answer, e]
  | local_ d n =>
    obtain ⟨_, v, p, rfl, _, read, one⟩ := rel
    obtain ⟨w, e, len⟩ := pre
    simp only [List.cons.injEq, and_true] at e
    subst e
    refine ⟨p, ?_⟩
    show Option.isSome (if h : v.length = n ∧ R.heap.read p n = some v ∧ (n = 0 → p = 1) then some _
      else none) = true
    split
    · rfl
    · next no => exact absurd ⟨len, read, one⟩ no
  | constant d k cs =>
    obtain ⟨_, e, p, _, read⟩ := rel
    refine ⟨p, ?_⟩
    unfold answer
    rw [dite_eq_left_of_eq_true (eq_true ⟨e, read⟩)]
    rfl
  | circuit d l =>
    obtain ⟨_, e, p, _, cells⟩ := rel
    refine ⟨p, ?_⟩
    unfold answer
    rw [dite_eq_left_of_eq_true (eq_true ⟨e, cells⟩)]
    rfl

private theorem listed (xs : Sierra.Value) : ∀ pre : Sierra.Value,
    Heap.Cells (fun a => (pre ++ xs)[a]?) pre.length xs := by
  induction xs with
  | nil => exact fun _ => trivial
  | cons x xs ih =>
    intro pre
    refine ⟨by simp, ?_⟩
    have := ih (pre ++ [x])
    simpa using this

private theorem sample (l : Shape) (legal : Legal l) :
    ∃ R xs b ys, (sem l R).pre xs ∧ (sem l R).rel b xs ys := by
  cases l with
  | costs d => exact ⟨⟨fun _ => none, 0⟩, [], 0, _, rfl, rfl, rfl, rfl⟩
  | local_ d n =>
    have cells := (listed (List.replicate n 0) []).readFrom
    refine ⟨⟨fun a => (List.replicate n (0 : Felt))[a]?, 0⟩, [List.replicate n 0], 0, [[0]],
      ⟨_, rfl, by simp⟩, rfl, _, 0, rfl, rfl, ?_, fun z => absurd z (Nat.ne_of_gt legal)⟩
    simpa [Heap.read] using cells
  | constant d k cs =>
    have cells := (listed (cs.map Felt.ofInt) []).readFrom
    refine ⟨⟨fun a => (cs.map Felt.ofInt)[a]?, 0⟩, [], 0, [[0]], rfl, rfl, rfl, 0, rfl, ?_⟩
    simpa [Heap.read] using cells
  | circuit d l =>
    exact ⟨⟨fun a => (l.words.map Felt.ofInt)[a]?, 0⟩, [], 0, _, rfl, rfl, rfl, 0, rfl,
      listed (l.words.map Felt.ofInt) []⟩

/-- Exact name and arity, the side condition and the real registry. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : Shape) : Prop :=
  (d.generic, d.args.length) = name l ∧ Legal l ∧ p.implFor d ctx = some (impl l)

instance (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : Shape) :
    Decidable (Declared p d ctx l) := by
  unfold Declared
  infer_instance

/-- What a covered row means, for every distance and payload. -/
structure Meaning (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (l : Shape) : Prop where
  /-- The generic name with its number of arguments. -/
  nominal : (d.generic, d.args.length) = name l
  /-- The registry selects exactly this implementation. -/
  selected : p.implFor d ctx = some (impl l)
  /-- Every built fragment refines the relation in a run through this `ret`,
  whose data are the declared words of the loaded program. -/
  refines : ∀ T ins c, (impl l).build T ins = some c → c.Realizes (some (anchor l)) (sem l) ins
  /-- The relation has an outcome. -/
  inhabited : ∃ R xs b ys, (sem l R).pre xs ∧ (sem l R).rel b xs ys
  /-- The evaluator answers wherever an outcome exists, by a proof of the relation. -/
  total : ∀ R xs b ys, (sem l R).pre xs → (sem l R).rel b xs ys →
    ∃ fresh w, answer l R fresh xs = some w

theorem refines {l : Shape} {T : Int} {ins : List RefExpr} {c : Compiled}
    (built : (impl l).build T ins = some c) : c.Realizes (some (anchor l)) (sem l) ins := by
  have proof := Impl.build_sound built
  cases l <;> exact proof

theorem agree {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : Shape}
    (h : Declared p d ctx l) : Meaning p d ctx l :=
  ⟨h.1, h.2.2, fun _ _ _ => refines, sample l h.2.1, fun R xs b ys pre rel =>
    let ⟨fresh, found⟩ := total l R xs b ys pre rel
    let ⟨w, eq⟩ := Option.isSome_iff_exists.mp found
    ⟨fresh, w, eq⟩⟩

/-- The layout family. -/
def family : Layout.Family where
  key := "programPointer"
  names := inventory
  version := fun _ => version
  L := Shape
  deq := inferInstance
  specialize := fun p d ctx => p.implFor d ctx >>= select
  Declared := Declared
  decidable := fun _ _ _ _ => inferInstance
  Meaning := Meaning
  agree := agree

/-! ## Standalone executions through the return -/

/-- A complete execution of the built fragment, its call, the `ret` at the
declared distance and the tail, with its exact outcome. -/
def Realized (l : Shape) (xs : List Sierra.Value) : Prop :=
  ∃ T rs c mem s t n, (impl l).build T rs = some c ∧
    c.Setting (sem l ⟨mem, s.pc + (anchor l).delta⟩) rs mem s xs ∧
    (anchor l).kind.cells mem (s.pc + (anchor l).delta) ∧
    RunIn mem (helperPc mem s.pc c.size (anchor l).delta) n s t ∧
    ¬ fragmentPc (some (anchor l)) s.pc c.size t.pc ∧
    ∃ b ys, c.Outcome (sem l ⟨mem, s.pc + (anchor l).delta⟩) mem s t n xs b ys

/-- The fragment, a gap of one word, then the called `ret`. -/
def padded (i : Impl) (rs : List RefExpr) : List Instr := Direct.codeOf i rs ++ [retInstr, retInstr]

/-- Assemble a frame at word one from its cells and the replayed run. The
outcome follows from the generic refinement. -/
theorem realized {l : Shape} {rs : List RefExpr} {c : Compiled} {cells : List (Nat × Felt)}
    {t : Registers} {n : Nat} {xs : List Sierra.Value} (built : (impl l).build 1000 rs = some c)
    (setting : c.Setting (sem l ⟨Direct.image (padded (impl l) rs) cells, 1 + (anchor l).delta⟩) rs
      (Direct.image (padded (impl l) rs) cells) ⟨1, 60, 50⟩ xs)
    (data : (anchor l).kind.cells (Direct.image (padded (impl l) rs) cells) (1 + (anchor l).delta))
    (near : 1 + (anchor l).delta < 2 ^ 64)
    (ret : Loaded (Direct.image (padded (impl l) rs) cells) (1 + (anchor l).delta) retInstr.words)
    (valid : (callInstr (anchor l).delta).valid = true)
    (call : Loaded (Direct.image (padded (impl l) rs) cells) 1 (callInstr (anchor l).delta).words)
    (run : RunS (Direct.image (padded (impl l) rs) cells)
      (fun r => InRange 1 c.size r.pc ∨ r.pc = 1 + (anchor l).delta) n ⟨1, 60, 50⟩ t)
    (exit : ¬ (InRange 1 c.size t.pc ∨ t.pc = 1 + (anchor l).delta)) : Realized l xs := by
  have run' := run.toRunIn (P := helperPc (Direct.image (padded (impl l) rs) cells) 1 c.size
    (anchor l).delta) fun r h => h.imp id fun e => ⟨e, e ▸ ret⟩
  have out : ¬ fragmentPc (some (anchor l)) 1 c.size t.pc := by
    rintro (h | ⟨k, e, h⟩)
    · exact exit (.inl h)
    · cases e; exact exit (.inr h)
  refine ⟨1000, rs, c, _, ⟨1, 60, 50⟩, t, n, built, setting, data, run', out, ?_⟩
  have stack : ∀ v, Step (Direct.image (padded (impl l) rs) cells) ⟨1, 60, 50⟩ v → v.ap < 2 ^ 64 := by
    intro v step
    obtain ⟨_, _, _, ap, _⟩ := call_step valid call step
    rw [ap]
    decide
  have proof := refines built
  cases l with
  | costs | local_ => exact proof _ _ _ _ _ setting data near (by decide) (fun _ => stack) run' out
  | constant | circuit => exact proof 0 _ _ _ _ _ setting data near (by decide) (fun _ => stack) run' out

open Direct (slots)

/-- Close the premises of `realized` and follow the call, the `ret` and the tail. -/
local macro "through " i:term:max " on " rs:term:max " cells " cs:term:max " to " t:term:max " steps " n:term:max
    " typed " ty:term:max " data " da:term:max : tactic => `(tactic| (
  refine realized (rs := $rs) (cells := $cs) (t := $t) (n := $n) rfl
    ⟨by unfold Loaded; decide +kernel, by decide, by decide, by decide +kernel, rfl, $ty,
      Direct.checkedCells_sound (by decide +kernel), fun _ => rfl⟩ $da (by decide)
      (by unfold Loaded; decide +kernel) (by decide +kernel) (by unfold Loaded; decide +kernel) ?_
      (by decide +kernel)
  derive_family (padded $i $rs)))

/-- The price pointer 77 is stored after the `ret`. -/
theorem witness_costs : Realized (.costs 5) [] := by
  through (.getBuiltinCosts 5) on [] cells [(7, 77), (60, 50), (61, 3), (62, 7)]
    to ⟨5, 63, 50⟩ steps 3 typed rfl data trivial

/-- Two locals at `fp+3` are boxed at address 53. -/
theorem witness_local : Realized (.local_ 3 2) [[7, 8]] := by
  through (.localBox 3 2) on [[.deref ⟨.fp, 3⟩, .deref ⟨.fp, 4⟩]]
    cells [(53, 7), (54, 8), (60, 50), (61, 3)] to ⟨3, 62, 50⟩ steps 2
    typed ⟨_, rfl, rfl⟩ data trivial

/-- The constant `(7, 8)` one word into its segment is boxed at address 8. -/
theorem witness_constant : Realized (.constant 5 1 [7, 8]) [] := by
  through (.staticBox 5 1 [7, 8]) on []
    cells [(8, 7), (9, 8), (60, 50), (61, 3), (62, 8)] to ⟨5, 63, 50⟩ steps 3
    typed rfl data ⟨by decide, by unfold Loaded; decide +kernel⟩

/-- The table of one addition and one multiplication gate starts at address 13. -/
theorem witness_circuit : Realized (.circuit 11 CircuitData.doubling) [] := by
  through (.circuitDesc 11 CircuitData.doubling) on []
    cells [(13, 8), (14, 8), (15, 12), (16, 0), (17, 4), (18, 8),
      (60, 50), (61, 3), (62, 13), (63, 1), (64, 16), (65, 1)]
    to ⟨11, 66, 50⟩ steps 6 typed rfl data ⟨by decide, by unfold Loaded; decide +kernel⟩

end HairyCairoChecker.Math.ProgramPointer
