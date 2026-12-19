import HairyCairoSpec.Refine.MathScalarConstant
import HairyCairoChecker.Math.BoundedArithmetic
import HairyCairoChecker.Math.Literal

/-! # Immediate scalar Const declarations

Resolve the exact chain of type IDs and raw arguments before asking which
builder a declaration selects. Const<T, n> and Const<NonZero<T>, Const<T, n>>
are distinct. The literal bridge supplies the deferred scalar execution.
Aggregate constants and boxed constants have a different contract.
-/

namespace HairyCairoChecker.Math.ScalarConstant

open HairyCairoSpec HairyCairoSpec.Math.ScalarConstant HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open MathScalarConstant MathUnsigned

/-- Exact nominal name, including the sign and width of an integer. -/
def name : Kind → String
  | .field => "felt252"
  | .word signed bits => (if signed then "i" else "u") ++ toString bits
  | .bounded .. => "BoundedInt"
  | .bytes31 => "bytes31"
  | .contract => "ContractAddress"
  | .classHash => "ClassHash"

private def single (a : Lean.Json) : Bool :=
  a.getObj?.toOption.any fun obj => obj.size == 1

private def unary : List Lean.Json → Option Nat
  | [a] => if single a then V1.typeArg a else none
  | _ => none

private def arguments (k : Kind) (args : List Lean.Json) : Bool :=
  match k with
  | .bounded l h => args.mapM V1.valueArg == some [l, h]
  | _ => args.isEmpty

/-- One uniquely identified scalar with no alternative interpretation
of the arguments and the exact underlying storage properties. -/
def Scalar (p : V1.Sierra) (id : Nat) (k : Kind) : Prop :=
  Bounded.ScalarAt p id (name k) true (arguments k) ∧
    (p.types.lookup id).any (fun d => d.generic == name k &&
      arguments k d.args && d.args.all single) = true

instance (p : V1.Sierra) (id : Nat) (k : Kind) : Decidable (Scalar p id k) := by
  unfold Scalar Bounded.ScalarAt
  infer_instance

/-- A wrapped result must name the exact base type, even where two bases
have identical ranges, sizes or field representations. -/
def Wrapper (p : V1.Sierra) (id base : Nat) : Prop :=
  Bounded.ScalarAt p id "NonZero" true (fun xs => xs.mapM V1.typeArg == some [base]) ∧
    (p.types.lookup id).any (fun d => d.generic == "NonZero" && unary d.args == some base) = true

instance (p : V1.Sierra) (id base : Nat) : Decidable (Wrapper p id base) := by
  unfold Wrapper Bounded.ScalarAt
  infer_instance

/-- The second argument of the scalar Const type. -/
inductive Payload where
  /-- Direct mathematical integer. -/
  | literal (n : Int)
  /-- A concrete nested Const type ID. -/
  | nested (id : Nat)
  deriving DecidableEq, Repr

private def payload (a : Lean.Json) : Option Payload :=
  match V1.valueArg a, V1.typeArg a with
  | some n, none => some (.literal n)
  | none, some id => some (.nested id)
  | _, _ => none

private def read (t : V1.Decl) : Option (Nat × Payload) := do
  let [a, b] := t.args | none
  guard (t.generic == "Const" && single a && single b)
  return (← V1.typeArg a, ← payload b)

private def atId (p : V1.Sierra) (id : Nat) := (p.types.lookup id).bind read

/-- Exact Const metadata. Const is non-storable and has no runtime layout. -/
def Constant (p : V1.Sierra) (id target : Nat) (v : Payload) : Prop :=
  atId p id = some (target, v) ∧
    (p.types.filter fun (_, t) => read t == some (target, v)).map Prod.fst = [id] ∧
    id < 2^64 ∧ p.typeSize id = none ∧
    (p.declared.lookup id).all (· == [false, false, false, false]) = true

instance (p : V1.Sierra) (id target : Nat) (v : Payload) : Decidable (Constant p id target v) := by
  unfold Constant
  infer_instance

/-- The raw payload and every type ID needed to resolve it. -/
structure Signature where
  /-- Outer Const used as the declaration's single argument. -/
  outer : Nat
  /-- Runtime result, possibly NonZero. -/
  result : Nat
  /-- Inner Const if the result is wrapped. -/
  inner : Option Nat
  /-- Base scalar type ID. -/
  base : Nat
  /-- Mathematical scalar domain. -/
  kind : Kind
  /-- The original, unreduced integer. -/
  raw : Int
  deriving DecidableEq, Repr

/-- Base constant followed by the optional, single nominal nonzero wrapper. -/
def Chain (p : V1.Sierra) (s : Signature) : Prop :=
  match s.inner with
  | none => s.result = s.base ∧ Constant p s.outer s.base (.literal s.raw)
  | some id => Constant p id s.base (.literal s.raw) ∧ Wrapper p s.result s.base ∧
      Constant p s.outer s.result (.nested id)

instance (p : V1.Sierra) (s : Signature) : Decidable (Chain p s) := by
  unfold Chain
  split <;> infer_instance

/-- Exact admissibility before consulting the Sierra implementation table. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Prop :=
  d.generic = "const_as_immediate" ∧ unary d.args = some s.outer ∧
    (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    Valid s.kind s.inner.isSome s.raw ∧ Scalar p s.base s.kind ∧ Chain p s

instance (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Decidable (Declared p d s) := by
  unfold Declared
  infer_instance

private def classify (t : V1.Decl) : Option Kind := do
  match t.generic with
  | "felt252" => return .field
  | "bytes31" => return .bytes31
  | "ContractAddress" => return .contract
  | "ClassHash" => return .classHash
  | "BoundedInt" =>
    let [l, h] ← t.args.mapM V1.valueArg | none
    return .bounded l h
  | tag =>
    let w ← BoundedArithmetic.machineOf tag
    return .word w.signed w.width.bits

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let outer ← unary d.args
  let (result, data) ← atId p outer
  match data with
  | .literal n => return ⟨outer, result, none, result, ← classify (← p.types.lookup result), n⟩
  | .nested id =>
    let (base, .literal n) ← atId p id | none
    return ⟨outer, result, some id, base, ← classify (← p.types.lookup base), n⟩

variable {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {s : Signature}
  {id target : Nat} {k : Kind} {n : Int}

private theorem base_info (h : Scalar p id k) :
    ∃ t, p.types.lookup id = some t ∧ t.generic = name k ∧ arguments k t.args = true := by
  obtain ⟨t, lookup, ok⟩ := (Option.any_eq_true ..).mp h.2
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨t, lookup, ok.1.1, ok.1.2⟩

private theorem scalar_found (h : Scalar p id k) (known : supported k) :
    (p.types.lookup id).bind classify = some k := by
  obtain ⟨⟨tag, args⟩, lookup, rfl, good⟩ := base_info h
  rw [lookup, Option.bind_some]
  cases k with
  | field | bytes31 | contract | classHash => rfl
  | bounded l u =>
    have exactArgs : args.mapM V1.valueArg = some [l, u] := eq_of_beq good
    simp [classify, name, exactArgs]
  | word sign bits =>
    simp [supported] at known
    rcases known with rfl | rfl | rfl | rfl | rfl <;> cases sign <;> rfl

/-- Parse a scalar type at its actual declaration, independently of the consumer. -/
def kindAt (p : V1.Sierra) (id : Nat) : Option Kind :=
  (p.types.lookup id).bind classify

theorem kindAt_scalar (h : Scalar p id k) (known : supported k) :
    kindAt p id = some k := scalar_found h known

theorem kindAt_struct {t : V1.Decl} (lookup : p.types.lookup id = some t)
    (tag : t.generic = "Struct") : kindAt p id = none := by
  obtain ⟨_, args⟩ := t
  cases tag
  rw [kindAt, lookup]
  rfl

private theorem found (hd : Declared p d s) : candidate p d = some s := by
  rcases s with ⟨outer, result, inner, base, k, raw⟩
  obtain ⟨_, arg, _, _, valid, scalar, chain⟩ := hd
  simp only at arg valid scalar
  obtain ⟨t, lookup, known⟩ := Option.bind_eq_some_iff.mp (scalar_found scalar valid.1.1)
  cases inner with
  | none =>
    change result = base ∧ Constant p outer base (.literal raw) at chain
    obtain ⟨rfl, leaf⟩ := chain
    simp only [candidate, arg, leaf.1, lookup, known, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | some i =>
    change Constant p i base (.literal raw) ∧ Wrapper p result base ∧
      Constant p outer result (.nested i) at chain
    simp only [candidate, arg, chain.2.2.1, chain.1.1, lookup, known,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem unary_parts {args : List Lean.Json} (h : unary args = some id) :
    ∃ a, args = [a] ∧ V1.typeArg a = some id := by
  unfold unary at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact ⟨_, rfl, h⟩

private theorem parts {v : Payload} (h : Constant p id target v) :
    ∃ a b, p.types.lookup id = some ⟨"Const", [a, b]⟩ ∧ V1.typeArg a = some target ∧
      payload b = some v := by
  obtain ⟨⟨tag, args⟩, lookup, ok⟩ := Option.bind_eq_some_iff.mp h.1
  simp only [read] at ok
  split at ok <;> try contradiction
  rename_i a b
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨u, guard, ty, kind, data, item, rfl, rfl⟩ := ok
  have tag_eq : tag = "Const" := by
    by_cases test : tag == "Const"
    · exact eq_of_beq test
    · simp [test, _root_.guard] at guard
  subst tag
  exact ⟨a, b, lookup, kind, item⟩

private theorem literal_data {arg : Lean.Json} (h : payload arg = some (.literal n)) :
    V1.valueArg arg = some n ∧ V1.typeArg arg = none := by
  unfold payload at h
  split at h <;> cases h <;> exact ⟨by assumption, by assumption⟩

private theorem nested_data {arg : Lean.Json} (h : payload arg = some (.nested id)) :
    V1.valueArg arg = none ∧ V1.typeArg arg = some id := by
  unfold payload at h
  split at h <;> cases h <;> exact ⟨by assumption, by assumption⟩

/-- Exact source arguments of a stored scalar payload. -/
theorem literal_node (h : Constant p id target (.literal n)) :
    ∃ a b, p.types.lookup id = some ⟨"Const", [a, b]⟩ ∧ V1.typeArg a = some target ∧
      V1.valueArg b = some n ∧ V1.typeArg b = none := by
  obtain ⟨a, b, lookup, ty, data⟩ := parts h
  exact ⟨a, b, lookup, ty, literal_data data⟩

/-- Exact source arguments of a reference to a nested constant. -/
theorem nested_node {inner : Nat} (h : Constant p id target (.nested inner)) :
    ∃ a b, p.types.lookup id = some ⟨"Const", [a, b]⟩ ∧ V1.typeArg a = some target ∧
      V1.valueArg b = none ∧ V1.typeArg b = some inner := by
  obtain ⟨a, b, lookup, ty, data⟩ := parts h
  exact ⟨a, b, lookup, ty, nested_data data⟩

-- Shape of the primitive scalar-literal guard after resolving a base
-- name. The registry leaves field and explicit BoundedInt bounds to the
-- caller. Their stronger raw interval obligations are enforced above.
private def primitiveGuard (k : Kind) (a : Lean.Json) : Bool :=
  match k with
  | .field | .bounded .. => true
  | _ =>
    match [a].mapM V1.valueArg with
    | some [n] => (interval PRIME k).1 ≤ n && n < (interval PRIME k).2 + 1
    | _ => false

private theorem scalar_value {wrapped : Bool} (fuel : Nat) (h : Valid k wrapped n)
    (base : Scalar p target k) (leaf : Constant p id target (.literal n)) :
    p.constValue (fuel + 1) id = some (target, n) := by
  obtain ⟨a, b, lookup, ty, raw⟩ := parts leaf
  obtain ⟨value, kind⟩ := literal_data raw
  obtain ⟨t, atBase, tag, _⟩ := base_info base
  simp [V1.Sierra.constValue, lookup, ty, value, kind, atBase, tag, guard]
  rw [ite_eq_left]
  · rfl
  have ready : primitiveGuard k b = true := by
    have low := h.2.1
    have high := h.2.2.1
    cases k <;> simp [primitiveGuard, value] <;> omega
  have known := h.1.1
  cases k with
  | word signed bits =>
    simp [supported] at known
    rcases known with rfl | rfl | rfl | rfl | rfl <;> cases signed <;> exact ⟨by decide, ready⟩
  | bounded => exact ⟨by change "BoundedInt" ≠ "NonZero"; decide, ready⟩
  | field | bytes31 | classHash | contract => exact ⟨by decide, ready⟩

private theorem wrapped_value {inner base : Nat} (h : Valid k true n)
    (scalar : Scalar p base k) (leaf : Constant p inner base (.literal n))
    (out : Wrapper p target base) (root : Constant p id target (.nested inner)) :
    p.constValue 2 id = some (target, n) := by
  obtain ⟨a, b, lookup, ty, raw⟩ := parts root
  obtain ⟨value, kind⟩ := nested_data raw
  obtain ⟨⟨tag, args⟩, atTarget, shape⟩ := (Option.any_eq_true ..).mp out.2
  simp only [Bool.and_eq_true, beq_iff_eq] at shape
  obtain ⟨rfl, singleArg⟩ := shape
  obtain ⟨arg, rfl, actual⟩ := unary_parts singleArg
  have body := scalar_value 0 h scalar leaf
  rw [V1.Sierra.constValue]
  simp [lookup, ty, value, kind, atTarget, actual, body, guard, encoded_nonzero h]

/-- Resolve the exact scalar path before the aggregate fallback is available. -/
theorem decoded (hd : Declared p d s) :
    p.constValue 2 s.outer = some (s.result, s.raw) ∧ p.typeSize s.result = some 1 := by
  rcases s with ⟨outer, result, inner, base, k, n⟩
  obtain ⟨_, _, _, _, valid, scalar, chain⟩ := hd
  simp only at valid scalar ⊢
  cases inner with
  | none =>
    change result = base ∧ Constant p outer base (.literal n) at chain
    obtain ⟨rfl, leaf⟩ := chain
    exact ⟨scalar_value 1 valid scalar leaf, scalar.1.2.2.1⟩
  | some i =>
    change Constant p i base (.literal n) ∧ Wrapper p result base ∧
      Constant p outer result (.nested i) at chain
    exact ⟨wrapped_value valid scalar chain.1 chain.2.1 chain.2.2, chain.2.1.1.2.2.1⟩

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d s) :
    p.implFor d ctx = some (.const s.raw) := by
  obtain ⟨payload, sized⟩ := decoded hd
  rcases d with ⟨tag, args⟩
  obtain ⟨rfl, singleArg, _⟩ := hd
  obtain ⟨a, rfl, ty⟩ := unary_parts singleArg
  change (do
    let c ← [a].head? >>= V1.typeArg
    (do
      let (target, n) ← p.constValue 2 c
      guard (p.typeSize target == some 1)
      pure (Impl.const n)) <|> (Impl.constCells <$> p.constCells 8 c)) = some (.const s.raw)
  simp [ty, payload, sized, guard]

/-- Require both the independent domain and the registry's exact raw literal. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Signature := do
  let s ← candidate p d
  if Declared p d s ∧ p.implFor d ctx = some (.const s.raw) then some s else none

theorem resolve_iff : resolve p d ctx = some s ↔ Declared p d s := by
  constructor
  · intro h
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp h
    split at ok
    next valid => cases ok; exact valid.1
    next => contradiction
  · intro hd
    simp [resolve, found hd, hd, selected ctx hd]

/-- The unreduced payload and the entire type chain are unique at the
chosen declaration, including when the field residue has two raw names. -/
theorem unique {other : Signature} (hd : Declared p d s) (hd' : Declared p d other) :
    s = other := Option.some.inj ((found hd).symm.trans (found hd'))

variable {rules : String} {xs : List Sierra.Value} {a : Answer}

/-- Immediate constants take no operands. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) : Option Answer :=
  if rules = version ∧ xs = [] then (resolve p d ctx).map fun s => answer s.raw else none

/-- Compare the complete declared result with a proposed branch and cell tuple. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) (a : Answer) : Bool :=
  decide (expected rules p d ctx xs = some a)

theorem binding : check rules p d ctx xs a = true ↔
    rules = version ∧ xs = [] ∧ ∃ s, Declared p d s ∧ a = answer s.raw := by
  rw [check, decide_eq_true_iff, expected]
  split
  next h =>
    simp only [Option.map_eq_some_iff, resolve_iff]
    exact ⟨fun ⟨s, hd, eq⟩ => ⟨h.1, h.2, s, hd, eq.symm⟩,
      fun ⟨_, _, s, hd, eq⟩ => ⟨s, hd, eq.symm⟩⟩
  next h =>
    exact ⟨fun impossible => by contradiction, fun ⟨v, args, _⟩ => False.elim (h ⟨v, args⟩)⟩

/-- Exact two-way relation at the declared nominal type. -/
theorem check_iff (R : RunContext) : check rules p d ctx xs a = true ↔
    rules = version ∧ xs = [] ∧ ∃ s, Declared p d s ∧ p.implFor d ctx = some (.const s.raw) ∧
      ((Impl.const s.raw).sem R).rel a.branch xs a.outputs := by
  rw [binding]
  constructor
  · rintro ⟨v, rfl, s, hd, rfl⟩
    exact ⟨v, rfl, s, hd, selected ctx hd, (Literal.exact_result _).valid⟩
  · rintro ⟨v, rfl, s, hd, _, rel⟩
    obtain ⟨b, out⟩ := ((Literal.exact_result s.raw).iff _ _).mp rel
    exact ⟨v, rfl, s, hd, congr (congrArg Answer.mk b) out⟩

/-- The output cell encodes the validated source integer. A wrapped constant
is nonzero and every non-field base admits exact signed recovery. -/
def Encoded (s : Signature) (a : Answer) : Prop :=
  a.branch = 0 ∧ ∃ z, a.outputs = [[z]] ∧ (z.val : Int) = residue PRIME s.raw ∧
    (s.inner.isSome = true → z ≠ 0) ∧ (s.kind ≠ .field → decode PRIME s.kind z.val = s.raw)

theorem check_output (ok : check rules p d ctx xs a) :
    ∃ s, Declared p d s ∧ Encoded s a := by
  obtain ⟨_, _, s, hd, rfl⟩ := binding.mp ok
  exact ⟨s, hd, rfl, output hd.2.2.2.2.1⟩

theorem evaluator (n : Int) (R : RunContext) (fresh : Felt) :
    Executable.run R fresh (.const n) [] = some ((answer n).branch, (answer n).outputs) := by
  simp only [answer, MathField.constant_eq]
  rfl

/-- Any exiting execution of the selected implementation has the exact
declared answer, including for a context with a different branch target. -/
theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {start finish : Registers}
    (ok : check rules p d ctx xs a) (chosen : p.implFor d ctx = some i)
    (built : i.build T rs = some c) (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem start xs)
    (run : RunIn mem (InRange start.pc c.size) steps start finish)
    (exit : ¬ InRange start.pc c.size finish.pc) :
    c.Outcome (i.sem ⟨mem, limit⟩) mem start finish steps xs a.branch a.outputs := by
  obtain ⟨_, rfl, s, hd, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  obtain ⟨b, ys, result⟩ := Impl.direct_sound (i := .const s.raw) rfl rfl
    built limit mem start finish steps _ setting run exit
  have rel : (felt252Const s.raw).rel b [] ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := result
    exact h
  obtain ⟨rfl, rfl⟩ := ((Literal.exact_result s.raw).iff _ _).mp rel
  exact result

open LocalWitness

/-- The immediate reference is defined without executing an instruction. -/
def Realized (n : Int) : Prop :=
  ∃ c mem, (Impl.const n).build 1000 [] = some c ∧
    c.Setting (felt252Const n) [] mem plain [] ∧
    RunIn mem (InRange 0 c.size) 0 plain plain ∧ ¬ InRange 0 c.size plain.pc ∧
    c.Outcome (felt252Const n) mem plain plain 0 [] (answer n).branch (answer n).outputs

/-- Existence at every declaration requires no argument or type hypothesis
beyond validation of that declaration. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d s) :
    p.implFor d ctx = some (.const s.raw) ∧ check version p d ctx [] (answer s.raw) ∧
    Encoded s (answer s.raw) ∧ (∀ R fresh, Executable.run R fresh (.const s.raw) [] =
      some ((answer s.raw).branch, (answer s.raw).outputs)) ∧ Realized s.raw :=
  ⟨selected ctx hd, binding.mpr ⟨rfl, rfl, s, hd, rfl⟩, ⟨rfl, output hd.2.2.2.2.1⟩,
    evaluator _, Literal.realized _⟩

/-- Check the actual automatic dispatch separately from local coverage. -/
def automatic (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Bool :=
  (V1.Automatic.ruleFor p d (.const s.raw)).any fun r => decide (r.inputs = [])

/-- Agreement when the independent automatic registry has its own rule.
This theorem adds no nominal case to that registry. -/
theorem automatic_complete (ctx : V1.ImplCtx) (hd : Declared p d s)
    (matched : automatic p d s) :
    let a := answer s.raw
    p.implFor d ctx = some (.const s.raw) ∧
    ∃ r, V1.Automatic.ruleFor p d (.const s.raw) = some r ∧ r.eval [] = (a.branch, a.outputs) ∧
      ∃ ts, r.outputs[a.branch]? = some ts ∧ TypedFlow.Typed ts a.outputs := by
  obtain ⟨r, actual, validArgs⟩ := (Option.any_eq_true ..).mp matched
  have empty := of_decide_eq_true validArgs
  have input : TypedFlow.Typed r.inputs [] := empty.symm ▸ TypedFlow.Aligned.nil
  obtain ⟨ts, branch, good, valid⟩ := r.valid _ input
  let R : RunContext := ⟨fun _ => none, 0⟩
  obtain ⟨b, ys⟩ := ((Literal.exact_result s.raw).iff _ _).mp (valid R).2.2
  exact ⟨selected ctx hd, r, actual, Prod.ext b ys, ts, b ▸ branch, ys ▸ good⟩

end HairyCairoChecker.Math.ScalarConstant
