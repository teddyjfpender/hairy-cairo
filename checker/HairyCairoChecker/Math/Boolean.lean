import HairyCairoSpec.Refine.MathBoolean
import HairyCairoChecker.SierraCasm.AutomaticRegistry
import HairyCairoChecker.SierraCasm.Executable

/-! # Checked Boolean specializations

The mathematical operation is chosen by its entire declaration. Check the
actual Boolean type, field destination, registry implementation and executable
rule before admitting a candidate. Display names never identify a type.
-/

namespace HairyCairoChecker.Math.Boolean

open HairyCairoSpec HairyCairoSpec.Math.Boolean HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open MathBoolean MathUnsigned TypedFlow

/-- Distinct generic declarations with a checked mathematical bridge. -/
def inventory : List Op := [.conj, .disj, .xor, .negate, .toField]

/-- Exact Sierra generic id, specialized with no arguments. -/
def name : Op → String
  | .conj => "bool_and_impl"
  | .disj => "bool_or_impl"
  | .xor => "bool_xor_impl"
  | .negate => "bool_not_impl"
  | .toField => "bool_to_felt252"

/-- All five specializations have empty generic argument lists. -/
def decl (k : Op) : V1.Decl := ⟨name k, []⟩

/-- Expected implementation, checked against the actual registry. -/
def impl : Op → Impl
  | .conj => .boolBinary .conj
  | .disj => .boolBinary .disj
  | .xor => .boolBinary .xor
  | .negate => .boolNot
  | .toField => .passthrough

theorem inventory_unique : (inventory.map name).Nodup := by decide

theorem selected (p : V1.Sierra) (ctx : V1.ImplCtx) (k : Op) :
    p.implFor (decl k) ctx = some (impl k) := by cases k <;> rfl

private def singleTag (a : Lean.Json) : Bool :=
  a.getObj?.toOption.any fun obj => obj.size == 1

/-- Compare the canonical UserType key, ignoring only auxiliary display data. -/
def matchesUserType (key : List Nat) (a : Lean.Json) : Bool :=
  singleTag a && ((a.getObjVal? "UserType").bind fun u => u.getObjValAs? (List Nat) "id").toOption == some key

/-- Nominal core::bool identifier common to both pinned releases. -/
def boolKey : List Nat :=
  [813480306, 3301943960, 3129481326, 2959812592, 2420049613, 1538456759, 1268401617, 52989273]

/-- Nominal Tuple identifier used by the empty payload type. -/
def tupleKey : List Nat :=
  [1380714691, 777545161, 640624565, 3564344830, 2506258596, 2515665124, 462026948, 49159723]

/-- Require the unique core::bool enum, whose two variants carry the same
empty Tuple. The conversion also needs the actual scalar felt252 type.
Identifiers may be sparse and declared properties may be inferred. -/
def nominal (p : V1.Sierra) (k : Op) : Option Nat := do
  guard (p.types.map Prod.fst).Nodup
  guard (p.declared.map Prod.fst).Nodup
  let [(n, d)] := p.types.filter fun (_, d) =>
    d.generic == "Enum" && d.args.head?.any (matchesUserType boolKey) | none
  let [_, a, b] := d.args | none
  guard (n < 2^64 && singleTag a && singleTag b)
  let u ← V1.typeArg a
  guard (V1.typeArg b == some u)
  let unit ← p.types.lookup u
  let [tag] := unit.args | none
  guard (unit.generic == "Struct" && matchesUserType tupleKey tag)
  guard (V1.Automatic.domain p u == some (Ty.mk (some u) []) &&
    V1.Automatic.domain p n == some (Ty.mk (some n) [.bit]) &&
    V1.Automatic.propertiesMatch p u && V1.Automatic.propertiesMatch p n)
  if k = .toField then
    let [(f, _)] := p.types.filter fun (_, t) => t.generic == "felt252" && t.args.isEmpty | none
    guard (f < 2^64 && V1.Automatic.domain p f == some (scalar .field) &&
      V1.Automatic.propertiesMatch p f)
  return n

private def lookup (d : V1.Decl) : Option Op :=
  if d.args.isEmpty then inventory.find? (fun k => name k == d.generic) else none

private theorem lookup_iff (d : V1.Decl) (k : Op) : lookup d = some k ↔ d = decl k := by
  constructor
  · rcases d with ⟨id, _ | args⟩
    · intro h
      change inventory.find? (fun j => name j == id) = some k at h
      have hit := List.find?_some h
      have eq : name k = id := eq_of_beq hit
      rw [← eq]
      rfl
    · intro h
      contradiction
  · rintro rfl
    cases k <;> rfl

/-- Require the actual typed rule and the independently expected signature. -/
def signature (p : V1.Sierra) (k : Op) (n : Nat) : Bool :=
  (V1.Automatic.ruleFor p (decl k) (impl k)).any fun r =>
    decide (r.inputs = argumentTypes k n ∧ r.outputs = [[resultType k n]])

/-- Resolve the exact specialization, refusing any mismatch with either
the backend dispatch table or the executable typing rule. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option (Op × Nat) := do
  let k ← lookup d
  let n ← nominal p k
  guard (signature p k n)
  guard (p.implFor d ctx = some (impl k))
  return (k, n)

variable {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {k : Op} {n : Nat}

private theorem guard_ok {q : Prop} [Decidable q] {v : Unit} :
    (guard q : Option Unit) = some v ↔ q := by
  cases v
  by_cases h : q <;> simp [guard, h]

private theorem uniqueMatch {α : Type} {f : α → Bool} {xs : List α} {x : α}
    (h : xs.filter f = [x]) : x ∈ xs ∧ f x = true :=
  List.mem_filter.mp (by rw [h]; exact List.mem_singleton_self _)

/-- A declared, well-typed scalar destination for the field conversion. -/
def FieldTarget (p : V1.Sierra) : Prop :=
  ∃ f d, (f, d) ∈ p.types ∧ d.generic = "felt252" ∧ d.args = [] ∧
    V1.Automatic.domain p f = some (scalar .field) ∧ V1.Automatic.propertiesMatch p f = true

/-- Recover the actual declarations, payload references, nominal keys and
type properties checked by the specialization, including the field target. -/
theorem nominal_shape (ok : nominal p k = some n) :
    (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    (k = .toField → FieldTarget p) ∧
    ∃ d tag a b u unit tag',
      (n, d) ∈ p.types ∧ d.generic = "Enum" ∧ d.args = [tag, a, b] ∧
      matchesUserType boolKey tag = true ∧ V1.typeArg a = some u ∧ V1.typeArg b = some u ∧
      p.types.lookup u = some unit ∧ unit.generic = "Struct" ∧ unit.args = [tag'] ∧
      matchesUserType tupleKey tag' = true ∧ V1.Automatic.domain p n = some (Ty.mk (some n) [.bit]) ∧
      V1.Automatic.domain p u = some (Ty.mk (some u) []) ∧ V1.Automatic.propertiesMatch p n = true ∧
      V1.Automatic.propertiesMatch p u = true := by
  simp only [nominal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    guard_ok, exists_const] at ok
  obtain ⟨names, flags, ok⟩ := ok
  split at ok <;> try contradiction
  rename_i j d found
  split at ok <;> try contradiction
  rename_i tag a b args
  simp only [Option.bind_eq_some_iff, guard_ok, exists_const, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨_, u, ha, hb, unit, hu, ok⟩ := ok
  split at ok <;> try contradiction
  rename_i tag' payload
  simp only [Option.bind_eq_some_iff, guard_ok, exists_const] at ok
  obtain ⟨⟨structName, tuple⟩, ⟨⟨⟨domU, domN⟩, propU⟩, propN⟩, finish⟩ := ok
  have enum := uniqueMatch found
  simp only [Bool.and_eq_true, beq_iff_eq, args, List.head?_cons, Option.any_some] at enum
  refine ⟨names, flags, ?_⟩
  suffices j = n ∧ (k = .toField → FieldTarget p) by
    obtain ⟨rfl, field⟩ := this
    exact ⟨field, d, tag, a, b, u, unit, tag', enum.1, enum.2.1, args, enum.2.2, ha, hb,
      hu, structName, payload, tuple, domN, domU, propN, propU⟩
  split at finish
  · split at finish <;> try contradiction
    rename_i f g fg
    simp only [Option.bind_eq_some_iff, guard_ok, exists_const, Option.some.injEq] at finish
    have matchField := uniqueMatch fg
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at matchField
    exact ⟨finish.2, fun _ => ⟨f, g, matchField.1, matchField.2.1, matchField.2.2,
      finish.1.1.2, finish.1.2⟩⟩
  · exact ⟨Option.some.inj finish, by intro; contradiction⟩

theorem resolve_iff : resolve p d ctx = some (k, n) ↔
    d = decl k ∧ nominal p k = some n ∧ signature p k n = true := by
  simp only [resolve, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, lookup_iff]
  constructor
  · rintro ⟨op, hd, id, nom, _, sig, _, _, rfl, rfl⟩
    by_cases h : signature p op id
    · exact ⟨hd, nom, h⟩
    · simp [guard, h] at sig
  · rintro ⟨rfl, nom, sig⟩
    exact ⟨k, rfl, n, nom, (), by simp [guard, sig], (), by simp [guard, selected], rfl, rfl⟩

variable {xs : List Sierra.Value} {a : Answer} {rules : String}

/-- The answer comes from the independent table after checking the declaration. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) : Option Answer := do
  let (k, _) ← resolve p d ctx
  if rules = version then predict k xs else none

/-- Bind a claimed branch and all claimed outputs to the entire specialization. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) (a : Answer) : Bool :=
  decide (expected rules p d ctx xs = some a)

private theorem sem_eq (k : Op) (R : RunContext) : (impl k).sem R = sem k := by
  cases k <;> rfl

private theorem checked : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ k n, resolve p d ctx = some (k, n) ∧ predict k xs = some a := by
  simp only [check, decide_eq_true_eq, expected, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨k,n⟩, resolved, pred⟩
    split at pred
    · exact ⟨by assumption, k, n, resolved, pred⟩
    · contradiction
  · rintro ⟨rfl, k, n, resolved, pred⟩
    exact ⟨(k,n), resolved, by simp [pred]⟩

/-- Both directions of the actual registry relation, including the complete
typed domain for the otherwise unconstrained passthrough implementation. -/
theorem check_iff (R : RunContext) : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ k n, d = decl k ∧ nominal p k = some n ∧ signature p k n = true ∧
      p.implFor d ctx = some (impl k) ∧ Typed (argumentTypes k n) xs ∧
      ((impl k).sem R).rel a.branch xs a.outputs := by
  rw [checked]
  constructor
  · rintro ⟨v, k, n, resolved, pred⟩
    obtain ⟨rfl, nom, sig⟩ := resolve_iff.mp resolved
    rw [typed_iff k n] at pred
    exact ⟨v, k, n, rfl, nom, sig, selected .., pred.1, by rw [sem_eq]; exact pred.2⟩
  · rintro ⟨v, k, n, hd, nom, sig, _, args, rel⟩
    rw [sem_eq] at rel
    exact ⟨v, k, n, resolve_iff.mpr ⟨hd, nom, sig⟩, (typed_iff k n ..).mpr ⟨args, rel⟩⟩

/-- Exact registry answer and total execution of its ordinary evaluator. -/
theorem evaluator (k : Op) (x y : Bool) (R : RunContext) (fresh : Felt) :
    let a := answer k x y
    Exact ((impl k).sem R) (inputs k x y) a ∧
    Executable.run R fresh (impl k) (inputs k x y) = some (a.branch, a.outputs) := by
  refine ⟨by rw [sem_eq]; exact exact_result k x y, ?_⟩
  cases k <;> cases x <;> cases y <;> rfl

/-- The real typed interpreter computes the same result, at this exact
nominal input type, and its result inhabits the required output domain. -/
theorem typed_execution (sig : signature p k n) (pred : predict k xs = some a) :
    ∃ r, V1.Automatic.ruleFor p (decl k) (impl k) = some r ∧ r.inputs = argumentTypes k n ∧
      r.outputs = [[resultType k n]] ∧ r.eval xs = (a.branch, a.outputs) ∧
      Typed [resultType k n] a.outputs := by
  obtain ⟨r, used, shape⟩ := (Option.any_eq_true ..).mp sig
  obtain ⟨args, results⟩ := of_decide_eq_true shape
  obtain ⟨x, y, rfl, rfl⟩ := (predict_iff ..).mp pred
  obtain ⟨ts, hit, good, valid⟩ := r.valid _ (args.symm ▸ typed k n x y)
  let R : RunContext := ⟨fun _ => none, 0⟩
  have rel := (valid R).2.2
  rw [sem_eq] at rel
  obtain ⟨b, ys⟩ := ((exact_result k x y).iff _ _).mp rel
  rw [results, b] at hit
  cases hit
  exact ⟨r, used, args, results, Prod.ext b ys, ys ▸ good⟩

private theorem outcome {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (pred : predict k xs = some a) (built : (impl k).build T rs = some c)
    (setting : c.Setting ((impl k).sem ⟨mem, limit⟩) rs mem s xs)
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome ((impl k).sem ⟨mem, limit⟩) mem s t steps xs a.branch a.outputs := by
  obtain ⟨x, y, rfl, rfl⟩ := (predict_iff ..).mp pred
  obtain ⟨b, ys, result⟩ := Impl.direct_sound (i := impl k) (by cases k <;> rfl)
    (by cases k <;> rfl) built limit mem s t steps _ setting run exit
  have rel : ((impl k).sem ⟨mem, limit⟩).rel b (inputs k x y) ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := result
    exact h
  obtain ⟨rfl, rfl⟩ := ((evaluator k x y ⟨mem, limit⟩ 0).1.iff _ _).mp rel
  exact result

/-- Any exiting execution of the selected lowering agrees on the exact
branch and output references, for arbitrary admitted memory. -/
theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (ok : check rules p d ctx xs a) (chosen : p.implFor d ctx = some i)
    (built : i.build T rs = some c) (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem s xs)
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome (i.sem ⟨mem, limit⟩) mem s t steps xs a.branch a.outputs := by
  obtain ⟨_, k, _, resolved, pred⟩ := checked.mp ok
  obtain ⟨rfl, _, _⟩ := resolve_iff.mp resolved
  cases Option.some.inj (chosen.symm.trans (selected p ctx k))
  exact outcome pred built setting run exit

/-- A full standalone trace for the actual builder, with disjoint code and
data and a total memory. Reading the branch outputs is part of the outcome. -/
def Realized (k : Op) (xs : List Sierra.Value) (a : Answer) : Prop :=
  let s := LocalWitness.plain
  ∃ c mem t j, (impl k).build 1000 (refs k) = some c ∧
    RunIn mem (InRange s.pc c.size) j s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∀ limit, c.Setting ((impl k).sem ⟨mem, limit⟩) (refs k) mem s xs ∧
      c.Outcome ((impl k).sem ⟨mem, limit⟩) mem s t j xs a.branch a.outputs

theorem realized (pred : predict k xs = some a) : Realized k xs a := by
  obtain ⟨x, y, rfl, rfl⟩ := (predict_iff ..).mp pred
  obtain ⟨c, built, mem, t, j, run, exit, ready⟩ := constructed k x y
  have same : (impl k).build 1000 = builder k := by cases k <;> rfl
  rw [← same] at built
  refine ⟨c, mem, t, j, built, run, exit, fun limit => ?_⟩
  have setting := ready _ (evaluator k x y ⟨mem, limit⟩ 0).1.typed
  exact ⟨setting, outcome pred built setting run exit⟩

/-- Acceptance supplies both evaluator results, the exact Sierra semantics,
the nominally typed output and a complete local trace for the selected builder. -/
theorem check_sound (ok : check rules p d ctx xs a) :
    ∃ k n, d = decl k ∧ nominal p k = some n ∧ p.implFor d ctx = some (impl k) ∧
      Typed (argumentTypes k n) xs ∧ Realized k xs a ∧
      (∀ R fresh, Exact ((impl k).sem R) xs a ∧
        Executable.run R fresh (impl k) xs = some (a.branch, a.outputs)) ∧
      ∃ r, V1.Automatic.ruleFor p d (impl k) = some r ∧ r.inputs = argumentTypes k n ∧
        r.outputs = [[resultType k n]] ∧ r.eval xs = (a.branch, a.outputs) ∧
        Typed [resultType k n] a.outputs := by
  obtain ⟨_, k, n, resolved, pred⟩ := checked.mp ok
  obtain ⟨rfl, nom, sig⟩ := resolve_iff.mp resolved
  obtain ⟨x, y, rfl, rfl⟩ := (predict_iff ..).mp pred
  exact ⟨k, n, rfl, nom, selected .., typed k n x y, realized pred, evaluator k x y,
    typed_execution sig pred⟩

/-- For each checked declaration and every legal tag tuple, the independent
answer is accepted and can actually be executed at the standalone frame. -/
theorem complete (ctx : V1.ImplCtx) (nom : nominal p k = some n) (sig : signature p k n)
    (x y : Bool) :
    check version p (decl k) ctx (inputs k x y) (answer k x y) ∧
      Realized k (inputs k x y) (answer k x y) := by
  have pred := (predict_iff k (inputs k x y) (answer k x y)).mpr ⟨x, y, rfl, rfl⟩
  exact ⟨checked.mpr ⟨rfl, k, n, resolve_iff.mpr ⟨rfl, nom, sig⟩, pred⟩, realized pred⟩

/-- No legal input of the checked signature is skipped. -/
theorem check_total (ctx : V1.ImplCtx) (nom : nominal p k = some n) (sig : signature p k n)
    (args : Typed (argumentTypes k n) xs) :
    ∃ a, check version p (decl k) ctx xs a ∧ Realized k xs a := by
  obtain ⟨x, y, rfl⟩ := MathBoolean.total args
  exact ⟨_, complete ctx nom sig x y⟩

end HairyCairoChecker.Math.Boolean
