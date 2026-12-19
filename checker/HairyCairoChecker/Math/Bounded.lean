import HairyCairoSpec.Refine.MathBounded
import HairyCairoChecker.SierraCasm.AutomaticRegistry
import HairyCairoChecker.SierraCasm.Executable

/-! # Exact bounded integer declarations and their local executions

Only the BoundedInt specializations of the two unary declarations count
here. The single guarantee verifier is independent of how its input was
produced. The deferred producer has no standalone exact result.
-/

namespace HairyCairoChecker.Math.Bounded

open HairyCairoSpec HairyCairoSpec.Math.Bounded HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open MathBounded MathUnsigned

/-- Generic names are kept distinct even for shared field implementations. -/
def name : Op → String
  | .zero .. => "bounded_int_is_zero"
  | .wrap .. => "bounded_int_wrap_non_zero"
  | .verify => "bounded_int_guarantee_verify"

/-- One representative per generic ID for the coverage ledger. -/
def inventory : List Op := [.zero (-5) 5, .wrap 1 42, .verify]

theorem inventory_unique : (inventory.map name).Nodup := by decide

theorem covers (k : Op) : name k ∈ inventory.map name := by cases k <;> simp [name, inventory]

/-- Implementation required for the exact specialization. -/
def impl : Op → Impl
  | .zero .. => .feltIsZero
  | .wrap .. => .passthrough
  | .verify => .verifyU32

private def unambiguous (args : List Lean.Json) : Bool :=
  args.all fun a => a.getObj?.toOption.any fun obj => obj.size == 1

-- Match exactly one declaration by its full list of semantic arguments.
-- Any supplied properties must agree with the role of the type.
private def scalar (p : V1.Sierra) (kind : String) (copy : Bool)
    (args : List Lean.Json → Bool) : Option Nat := do
  let [(id, d)] := p.types.filter fun (_, t) => t.generic == kind && args t.args | none
  guard (id < 2^64 && unambiguous d.args && p.typeSize id == some 1)
  guard ((p.declared.lookup id).all (· == [true, copy, copy, false]))
  return id

/-- Unique type IDs of the operand and its NonZero wrapper, or of the
non-copyable u32 guarantee and the linear RangeCheck builtin. -/
def types (p : V1.Sierra) (k : Op) : Option (Nat × Nat) := do
  guard (p.types.map Prod.fst).Nodup
  guard (p.declared.map Prod.fst).Nodup
  let interval := fun args : List Lean.Json => args.mapM V1.valueArg == some [k.lo, k.hi]
  if k = .verify then
    return (← scalar p "BoundedIntGuarantee" false interval, ← scalar p "RangeCheck" false List.isEmpty)
  let id ← scalar p "BoundedInt" true interval
  let nz ← scalar p "NonZero" true fun args => args.mapM V1.typeArg == some [id]
  return (id, nz)

private def bounds (p : V1.Sierra) (d : V1.Decl) : Option (List Int) := do
  let [id] ← d.args.mapM V1.typeArg | none
  let source ← p.types.lookup id
  source.args.mapM V1.valueArg

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Op := do
  if d.generic == "bounded_int_guarantee_verify" then return .verify
  let [lo, hi] ← bounds p d | none
  return if d.generic == "bounded_int_is_zero" then .zero lo hi else .wrap lo hi

/-- Both literal arguments of verification are exact. Both unary declarations
refer to the concrete BoundedInt itself, never its NonZero wrapper. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (k : Op) : Prop :=
  d.generic = name k ∧ unambiguous d.args = true ∧ Valid k ∧ (types p k).isSome = true ∧
    if k = .verify then d.args.mapM V1.valueArg = some [0, 2^32 - 1]
    else bounds p d = some [k.lo, k.hi] ∧ d.args.mapM V1.typeArg = (types p k).map fun t => [t.1]

instance (p : V1.Sierra) (d : V1.Decl) (k : Op) : Decidable (Declared p d k) := by
  unfold Declared
  split <;> infer_instance

variable {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {k : Op}

private theorem guard_ok {q : Prop} [Decidable q] {v : Unit} :
    (guard q : Option Unit) = some v ↔ q := by
  cases v
  by_cases h : q <;> simp [guard, h]

/-- The unique declaration at the required generic id and semantic arguments.
A declared flag vector must agree with its storage and linearity properties. -/
def ScalarAt (p : V1.Sierra) (id : Nat) (kind : String) (copy : Bool)
    (test : List Lean.Json → Bool) : Prop :=
  (p.types.filter fun (_, t) => t.generic == kind && test t.args).map Prod.fst = [id] ∧
    id < 2^64 ∧ p.typeSize id = some 1 ∧
    (p.declared.lookup id).all (· == [true, copy, copy, false]) = true

private theorem scalar_at {id : Nat} {kind : String} {copy : Bool} {test : List Lean.Json → Bool}
    (h : scalar p kind copy test = some id) : ScalarAt p id kind copy test := by
  unfold scalar at h
  split at h <;> try contradiction
  rename_i n d found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    guard_ok, exists_const, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨small, _⟩, size⟩, flags, rfl⟩ := h
  exact ⟨by rw [found]; rfl, small, size, flags⟩

/-- The exact input type and its wrapper, or the exact linear guarantee and
builtin types. The flags of ordinary integers cannot be used for a token. -/
theorem types_sound {i j : Nat} (h : types p k = some (i, j)) :
    let range := fun args : List Lean.Json => args.mapM V1.valueArg == some [k.lo, k.hi]
    if k = .verify then
      ScalarAt p i "BoundedIntGuarantee" false range ∧ ScalarAt p j "RangeCheck" false List.isEmpty
    else
      ScalarAt p i "BoundedInt" true range ∧
        ScalarAt p j "NonZero" true fun args => args.mapM V1.typeArg == some [i] := by
  simp only [types, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    guard_ok, exists_const] at h
  obtain ⟨_, _, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    obtain ⟨_, source, _, target, rfl, rfl⟩ := h
    first
    | rw [ite_eq_left (by assumption)]
    | rw [ite_eq_right (by assumption)]
    exact ⟨scalar_at source, scalar_at target⟩

private theorem found (h : Declared p d k) : candidate p d = some k := by
  obtain ⟨id, _, _, _, args⟩ := h
  cases k with
  | verify => simp [candidate, id, name]
  | zero lo hi | wrap lo hi =>
    rw [ite_eq_right (by intro h; cases h)] at args
    simp [candidate, id, name, args.1, Op.lo, Op.hi]

/-- Reduction of the actual Sierra registry, for every admissible type,
generic argument list and surrounding layout. -/
theorem selected (ctx : V1.ImplCtx) (h : Declared p d k) :
    p.implFor d ctx = some (impl k) := by
  rcases d with ⟨id, args⟩
  obtain ⟨rfl, _, _, _, legal⟩ := h
  cases k with
  | zero | wrap => rfl
  | verify =>
    rw [ite_eq_left rfl] at legal
    change args.mapM V1.valueArg = some [0, 2^32 - 1] at legal
    change (do
      let [lo, hi] ← args.mapM V1.valueArg | none
      guard (lo == 0 && hi == 2^32 - 1)
      pure Impl.verifyU32) = some Impl.verifyU32
    rw [legal]
    rfl

/-- Require the named declaration, legal interval, nominal types and registry agreement. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Op := do
  let k ← candidate p d
  if Declared p d k ∧ p.implFor d ctx = some (impl k) then some k else none

theorem resolve_iff : resolve p d ctx = some k ↔ Declared p d k := by
  constructor
  · intro h
    obtain ⟨op, _, ok⟩ := Option.bind_eq_some_iff.mp h
    split at ok
    next valid => cases ok; exact valid.1
    next => contradiction
  · intro h
    simp [resolve, found h, h, selected ctx h]

variable {xs : List Sierra.Value} {a : Answer} {rules : String} {z : Int}

/-- Versioned declaration-scoped answer. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) : Option Answer := do
  let k ← resolve p d ctx
  if rules = version then predict k xs else none

/-- Require the entire claimed answer, including its branch. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) (a : Answer) : Bool :=
  decide (expected rules p d ctx xs = some a)

theorem binding : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ k, Declared p d k ∧ predict k xs = some a := by
  unfold check
  rw [decide_eq_true_iff]
  simp only [expected, Option.bind_eq_bind, Option.bind_eq_some_iff, resolve_iff]
  constructor
  · rintro ⟨k, hd, pred⟩
    split at pred
    · exact ⟨by assumption, k, hd, pred⟩
    · contradiction
  · rintro ⟨rfl, k, hd, pred⟩
    exact ⟨k, hd, by simp [pred]⟩

private theorem sem_eq (k : Op) (R : RunContext) : (impl k).sem R = sem k := by
  cases k <;> rfl

/-- The full selected relation and the mathematical answer coincide on the
exact domain. In particular, the shared passthrough cannot relax the bounds. -/
theorem check_iff (R : RunContext) : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ k, Declared p d k ∧ p.implFor d ctx = some (impl k) ∧
      (∃ rc z, Admits k z ∧ xs = inputs k rc z) ∧ ((impl k).sem R).rel a.branch xs a.outputs := by
  rw [binding]
  constructor
  · rintro ⟨v, k, hd, pred⟩
    obtain ⟨_, actual, rel⟩ := (relation_iff ..).mp pred
    exact ⟨v, k, hd, selected ctx hd, actual, by rw [sem_eq]; exact rel⟩
  · rintro ⟨v, k, hd, _, actual, rel⟩
    rw [sem_eq] at rel
    exact ⟨v, k, hd, (relation_iff ..).mpr ⟨hd.2.2.1, actual, rel⟩⟩

private theorem zeroRun (R : RunContext) (fresh x : Felt) :
    Executable.run R fresh .feltIsZero [[x]] =
      if x = 0 then some (0, []) else some (1, [[x]]) := by
  have code : Executable.step R fresh .feltIsZero [[x]] =
      if h : x = 0 then some ⟨0, [], ⟨x, rfl⟩, ⟨x, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
      else some ⟨1, [[x]], ⟨x, rfl⟩, ⟨x, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩ := rfl
  rw [Executable.run, code]
  split <;> rfl

private theorem verifyRun (R : RunContext) (fresh p x : Felt) :
    Executable.run R fresh .verifyU32 [[p], [x]] =
      if x.val < 2^32 then some (0, [[p + Felt.ofNat' 2]]) else none := by
  have code : Executable.step R fresh .verifyU32 [[p], [x]] =
      if h : x.val < 2^32 then
        some ⟨0, [[p + Felt.ofNat' 2]], ⟨[p], x, rfl⟩, ⟨rfl, p, x, rfl, rfl, h⟩⟩
      else none := rfl
  rw [Executable.run, code]
  split <;> rfl

/-- Every accepted mathematical row gives an actual executable Sierra result. -/
theorem evaluator (legal : Valid k) (inside : Admits k z) (rc : Felt) (R : RunContext) (fresh : Felt) :
    let a := answer k rc z
    Exact ((impl k).sem R) (inputs k rc z) a ∧
    Executable.run R fresh (impl k) (inputs k rc z) = some (a.branch, a.outputs) := by
  refine ⟨by rw [sem_eq]; exact exact_result legal rc inside, ?_⟩
  cases k with
  | zero l h =>
    by_cases hz : z = 0
    · subst z; rfl
    · have nz : Felt.ofInt z ≠ 0 := fun eq => hz ((zero_iff legal inside).mp eq)
      simp [zeroRun, impl, inputs, nz, answer, result, hz]
  | wrap => rfl
  | verify =>
    have good := (word_value inside).2
    have eq : answer .verify rc z = ⟨0, [[rc + Felt.ofNat' 2]]⟩ :=
      congrArg (fun t => Answer.mk 0 [[t]]) (next_pointer rc)
    simp [eq, verifyRun, impl, inputs, good]

/-- Applies to every executable typing rule for the selected implementation.
The automatic registry currently admits a narrower collection of intervals
than the standalone mathematical rule. This theorem does not extend it. -/
theorem typed_execution {i : Impl} (ok : check rules p d ctx xs a)
    (chosen : p.implFor d ctx = some i) (r : TypedFlow.Rule i.sem)
    (args : TypedFlow.Typed r.inputs xs) :
    r.eval xs = (a.branch, a.outputs) ∧
      ∃ ts, r.outputs[a.branch]? = some ts ∧ TypedFlow.Typed ts a.outputs := by
  obtain ⟨_, k, hd, pred⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  obtain ⟨legal, rc, z, inside, rfl, rfl⟩ := (predict_iff ..).mp pred
  obtain ⟨ts, hit, good, valid⟩ := r.valid _ args
  let R : RunContext := ⟨fun _ => none, 0⟩
  obtain ⟨b, ys⟩ := ((evaluator legal inside rc R 0).1.iff _ _).mp (valid R).2.2
  exact ⟨Prod.ext b ys, ts, b ▸ hit, ys ▸ good⟩

private theorem outcome {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (pred : predict k xs = some a) (built : (impl k).build T rs = some c)
    (setting : c.Setting ((impl k).sem ⟨mem, limit⟩) rs mem s xs)
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome ((impl k).sem ⟨mem, limit⟩) mem s t steps xs a.branch a.outputs := by
  obtain ⟨legal, rc, z, inside, rfl, rfl⟩ := (predict_iff ..).mp pred
  obtain ⟨b, ys, result⟩ := Impl.direct_sound (i := impl k) (by cases k <;> rfl)
    (by cases k <;> rfl) built limit mem s t steps _ setting run exit
  have rel : ((impl k).sem ⟨mem, limit⟩).rel b (inputs k rc z) ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := result
    exact h
  obtain ⟨rfl, rfl⟩ := ((evaluator legal inside rc ⟨mem, limit⟩ 0).1.iff _ _).mp rel
  exact result

/-- Every exiting run of the selected builder agrees on the whole answer. -/
theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (ok : check rules p d ctx xs a) (chosen : p.implFor d ctx = some i)
    (built : i.build T rs = some c) (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem s xs)
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome (i.sem ⟨mem, limit⟩) mem s t steps xs a.branch a.outputs := by
  obtain ⟨_, k, hd, pred⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  exact outcome pred built setting run exit

open LocalWitness

/-- One scalar input. Verification also takes a separate range-check pointer. -/
def refs (k : Op) := if k = .verify then unary else unary.take 1

/-- The standalone runner supplies its own disjoint range-check segment. -/
def initial (k : Op) := if k = .verify then start else plain

private theorem built (inside : Admits k z) :
    ∃ c, (impl k).build 1000 (refs k) = some c ∧
      ConstructedAt (initial k) c (refs k) (inputs k pointer z) := by
  cases k with
  | zero => exact ScalarWitness.zero_constructed _
  | wrap => exact ScalarWitness.passthrough_constructed _
  | verify => exact verify_constructed (word_value inside).2

/-- Complete local execution of the actual fragment for a raw admitted integer. -/
def Realized (k : Op) (z : Int) : Prop :=
  let s := initial k
  let xs := inputs k pointer z
  let a := answer k pointer z
  ∃ c mem t j, (impl k).build 1000 (refs k) = some c ∧
    RunIn mem (InRange s.pc c.size) j s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∀ limit, c.Setting ((impl k).sem ⟨mem, limit⟩) (refs k) mem s xs ∧
      c.Outcome ((impl k).sem ⟨mem, limit⟩) mem s t j xs a.branch a.outputs

theorem realized (legal : Valid k) (inside : Admits k z) : Realized k z := by
  obtain ⟨c, build, mem, t, j, run, exit, ready⟩ := built inside
  refine ⟨c, mem, t, j, build, run, exit, fun limit => ?_⟩
  have setting := ready _ (evaluator legal inside pointer ⟨mem, limit⟩ 0).1.typed
  exact ⟨setting, outcome (total legal pointer inside) build setting run exit⟩

/-- Genuine totality on every admitted interval. The prediction allows an
arbitrary pointer and the execution witness supplies the standalone address. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d k) (inside : Admits k z) (rc : Felt) :
    p.implFor d ctx = some (impl k) ∧
    check version p d ctx (inputs k rc z) (answer k rc z) ∧ Realized k z := by
  have legal := hd.2.2.1
  exact ⟨selected ctx hd, binding.mpr ⟨rfl, k, hd, total legal rc inside⟩, realized legal inside⟩

/-- Input and branch types recognized by the existing automatic rules.
Scalar tags here are interval-indexed. The verifier retains its token id. -/
def signature (k : Op) (id : Nat) : Option (List TypedFlow.Ty × List (List TypedFlow.Ty)) :=
  match k with
  | .zero lo hi =>
    if h : -(2^127) ≤ lo ∧ lo < 0 ∧ 0 < hi ∧ hi < 2^127 then
      some ([TypedFlow.scalar (.crossing lo hi h false)],
        [[], [TypedFlow.scalar (.crossing lo hi h true)]])
    else none
  | .wrap lo hi =>
    if h : 0 < lo ∧ lo ≤ hi ∧ hi < PRIME then
      some ([TypedFlow.scalar (.positive lo hi h false)], [[TypedFlow.scalar (.positive lo hi h true)]])
    else none
  | .verify => some ([TypedFlow.scalar .rc, .mk (some id) [.word 32]], [[TypedFlow.scalar .rc]])

private theorem typed_inputs {id : Nat} {ins : List TypedFlow.Ty} {outs : List (List TypedFlow.Ty)}
    (shape : signature k id = some (ins, outs)) (inside : Admits k z) (rc : Felt) :
    TypedFlow.Typed ins (inputs k rc z) := by
  cases k with
  | zero l h =>
    simp only [signature] at shape
    split at shape <;> try contradiction
    rename_i within
    cases shape
    change l ≤ z ∧ z ≤ h at inside
    have hz : asInt (Felt.ofInt z) = z := asInt_ofInt (by omega) (by omega)
    exact .cons (.cons ⟨by omega, by omega, by simp⟩ .nil) .nil
  | wrap l h =>
    simp only [signature] at shape
    split at shape <;> try contradiction
    rename_i within
    cases shape
    change l ≤ z ∧ z ≤ h at inside
    have hz : ((Felt.ofInt z).val : Int) = z := by
      rw [Felt.val_ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
    exact .cons (.cons ⟨by omega, by omega⟩ .nil) .nil
  | verify =>
    cases shape
    exact .cons (.cons trivial .nil) (.cons (.cons (word_value inside).2 .nil) .nil)

/-- Check the actual automatic dispatch separately from the standalone one. -/
def automatic (p : V1.Sierra) (d : V1.Decl) (k : Op) : Bool :=
  (types p k).any fun ids => (V1.Automatic.ruleFor p d (impl k)).any fun r =>
    decide (signature k ids.1 = some (r.inputs, r.outputs))

/-- No typed-input premise is left to the caller for a matched automatic rule. -/
theorem automatic_complete (hd : Declared p d k) (matched : automatic p d k)
    (inside : Admits k z) (rc : Felt) :
    let a := answer k rc z
    ∃ r, V1.Automatic.ruleFor p d (impl k) = some r ∧
      TypedFlow.Typed r.inputs (inputs k rc z) ∧ r.eval (inputs k rc z) = (a.branch, a.outputs) ∧
      ∃ ts, r.outputs[a.branch]? = some ts ∧ TypedFlow.Typed ts a.outputs := by
  obtain ⟨_, _, hit⟩ := (Option.any_eq_true ..).mp matched
  obtain ⟨r, actual, shape⟩ := (Option.any_eq_true ..).mp hit
  have typed := typed_inputs (of_decide_eq_true shape) inside rc
  let layout : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }
  obtain ⟨chosen, ok, _⟩ := complete layout hd inside rc
  exact ⟨r, actual, typed, typed_execution ok chosen r typed⟩

end HairyCairoChecker.Math.Bounded
