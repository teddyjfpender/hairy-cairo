import HairyCairoChecker.Math.PairConstant
import HairyCairoSpec.Refine.MathCast

/-! # Nominal integer upcasts and removal of NonZero

A one-cell identity operation alone cannot license a conversion. Check the
declared endpoints, the whole source interval, any required nonzero proof
in the input, and the precise output type before erasing names.
-/

namespace HairyCairoChecker.Math.Cast

open HairyCairoSpec HairyCairoSpec.Math.Cast HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Math.Structural (Packet Effect)
open MathCast

/-- The two generic operations with this arithmetic interpretation. -/
def name : Op → String
  | .upcast => "upcast"
  | .unwrap => "unwrap_non_zero"

/-- Exact concrete endpoint IDs. For an unwrap the source is the wrapper. -/
structure Signature where
  /-- Operand type ID. -/
  source : Nat
  /-- Output type ID. -/
  target : Nat
  /-- Underlying numerical domains. -/
  rule : Rule
  deriving DecidableEq, Repr

private def member (p : V1.Sierra) (id : Nat) : Option Nat :=
  (p.types.lookup id).bind fun t => t.args[1]? >>= V1.typeArg

/-- Resolve an ordinary base type, including both u128 members for u256. -/
def Nominal (p : V1.Sierra) (id : Nat) : Kind → Prop
  | .scalar k => ScalarConstant.Scalar p id k
  | .pair =>
    match member p id with
    | some word => PairConstant.Pair p id word ∧ ScalarConstant.Scalar p word (.word false 128)
    | none => False

instance (p : V1.Sierra) (id : Nat) (k : Kind) : Decidable (Nominal p id k) := by
  cases k with
  | scalar _ => unfold Nominal; infer_instance
  | pair => simp only [Nominal]; split <;> infer_instance

/-- The unique wrapper must name the output type and match its layout. -/
def Wrapper (p : V1.Sierra) (id base : Nat) : Kind → Prop
  | .scalar _ => ScalarConstant.Wrapper p id base
  | .pair => PairConstant.Wrapper p id base

instance (p : V1.Sierra) (id base : Nat) (k : Kind) : Decidable (Wrapper p id base k) := by
  cases k <;> unfold Wrapper <;> infer_instance

/-- Relate every raw type argument to the claimed input and output. -/
def Arguments (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Prop :=
  match s.rule.op with
  | .upcast => d.args.mapM V1.typeArg = some [s.source, s.target] ∧ Nominal p s.source s.rule.source
  | .unwrap => d.args.mapM V1.typeArg = some [s.target] ∧ Wrapper p s.source s.target s.rule.target

instance (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Decidable (Arguments p d s) := by
  unfold Arguments
  split <;> infer_instance

/-- Independent admission. A numeric inclusion cannot substitute for
matching the exact nominal type of a wrapper or either endpoint. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Prop :=
  d.generic = name s.rule.op ∧ (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    d.args.all (fun a => a.getObj?.toOption.any fun obj => obj.size == 1) = true ∧
    Legal PRIME s.rule ∧ Nominal p s.target s.rule.target ∧ Arguments p d s

instance (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Decidable (Declared p d s) := by
  unfold Declared
  infer_instance

private def kind (p : V1.Sierra) (id : Nat) : Option Kind :=
  (Kind.scalar <$> ScalarConstant.kindAt p id) <|> do
    guard ((← p.types.lookup id).generic == "Struct")
    return .pair

private def wrappers (p : V1.Sierra) (base : Nat) : List Nat :=
  (p.types.filter fun (_, t) =>
    t.generic == "NonZero" && t.args.mapM V1.typeArg == some [base]).map Prod.fst

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let args ← d.args.mapM V1.typeArg
  match d.generic, args with
  | "upcast", [a, b] => return ⟨a, b, ⟨.upcast, ← kind p a, ← kind p b⟩⟩
  | "unwrap_non_zero", [base] =>
    let [wrapper] := wrappers p base | none
    let k ← kind p base
    return ⟨wrapper, base, ⟨.unwrap, k, k⟩⟩
  | _, _ => none

variable {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {s : Signature}
  {k : Kind} {id base : Nat} {z : Int}

private theorem nominal (h : Nominal p id k) (supported : Supported PRIME k) :
    kind p id = some k := by
  cases k with
  | scalar k => simp [kind, ScalarConstant.kindAt_scalar h supported.1.1]
  | pair =>
    simp only [Nominal] at h
    split at h <;> try contradiction
    obtain ⟨t, lookup, hit⟩ := (Option.any_eq_true ..).mp h.1.1.2.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    have tag := hit.1.1
    simp [kind, ScalarConstant.kindAt_struct lookup tag, lookup, tag, guard]

private theorem wrapper (h : Wrapper p id base k) : wrappers p base = [id] := by
  cases k with
  | scalar _ => exact h.1.1
  | pair => exact h.1.2.1

private theorem found (hd : Declared p d s) : candidate p d = some s := by
  obtain ⟨a, b, op, src, dst⟩ := s
  obtain ⟨tag, _, _, _, legal, target, args⟩ := hd
  have right := nominal target legal.2.2.1
  cases op with
  | upcast =>
    obtain ⟨raw, source⟩ := args
    have left := nominal source legal.2.1
    simp [candidate, raw, tag, name, left, right]
  | unwrap =>
    obtain ⟨raw, wrapped⟩ := args
    have same : src = dst := (legal.2.2.2.2.2 rfl).1
    simp [candidate, raw, tag, name, wrapper wrapped, right, same]

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d s) :
    p.implFor d ctx = some .passthrough := by
  obtain ⟨tag, args⟩ := d
  have eq : tag = name s.rule.op := hd.1
  subst tag
  cases s.rule.op <;> rfl

/-- Resolve the type arguments and require the actual implementation. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Signature := do
  let s ← candidate p d
  if Declared p d s ∧ p.implFor d ctx = some .passthrough then some s else none

theorem resolve_iff : resolve p d ctx = some s ↔ Declared p d s := by
  constructor
  · intro h
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp h
    split at ok
    next valid => cases ok; exact valid.1
    next => contradiction
  · intro hd
    simp [resolve, found hd, hd, selected ctx hd]

theorem unique {other : Signature} (hd : Declared p d s) (hd' : Declared p d other) :
    s = other := Option.some.inj ((found hd).symm.trans (found hd'))

/-- Exactly one input with its original concrete type. -/
def inputs (s : Signature) (z : Int) : List (Packet Felt) := [(s.source, cells s.rule.source z)]

/-- One branch and exactly one result with the declared destination ID. -/
def effect (s : Signature) (z : Int) : Effect Felt := ⟨0, [(s.target, cells s.rule.target z)]⟩

private def recover (s : Signature) : List (Packet Felt) → Option Int
  | [(id, v)] => if id = s.source then argument s.rule v else none
  | _ => none

variable {rules : String} {xs : List (Packet Felt)} {a : Effect Felt}

private theorem recover_iff (h : Legal PRIME s.rule) :
    recover s xs = some z ↔ Input PRIME s.rule z ∧ xs = inputs s z := by
  match xs with
  | [(id, v)] =>
    by_cases sameId : id = s.source
    · simp only [recover, ↓reduceIte, argument_iff h, inputs, sameId, List.cons.injEq,
        Prod.mk.injEq, true_and, and_true]
    · simp [recover, sameId, inputs]
  | [] | _ :: _ :: _ => simp [recover, inputs]

/-- Predict the typed effect from a declaration and a canonical input. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List (Packet Felt)) : Option (Effect Felt) := do
  guard (rules = version)
  let s ← resolve p d ctx
  return effect s (← recover s xs)

/-- Check names, bounds, nonzero status, branch, count and all output cells. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List (Packet Felt)) (a : Effect Felt) : Bool :=
  decide (expected rules p d ctx xs = some a)

theorem binding : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ s z, Declared p d s ∧ Input PRIME s.rule z ∧
      xs = inputs s z ∧ a = effect s z := by
  rw [check, decide_eq_true_iff]
  by_cases ver : rules = version
  · simp only [expected, guard, ver, ↓reduceIte, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, resolve_iff, true_and]
    constructor
    · rintro ⟨s, hd, z, raw, eq⟩
      obtain ⟨inside, args⟩ := (recover_iff hd.2.2.2.2.1).mp raw
      exact ⟨s, z, hd, inside, args, eq.symm⟩
    · rintro ⟨s, z, hd, inside, args, rfl⟩
      exact ⟨s, hd, z, (recover_iff hd.2.2.2.2.1).mpr ⟨inside, args⟩, rfl⟩
  · simp [expected, guard, ver, failure]

private theorem singleton {ys : List (Packet Felt)} {id : Nat} {v : Sierra.Value}
    (ids : ys.map Prod.fst = [id]) (values : ys.map Prod.snd = [v]) : ys = [(id, v)] := by
  match ys with
  | [(a, b)] => simp_all
  | [] | _ :: _ :: _ => simp at ids

theorem check_iff (R : RunContext) : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ s z, Declared p d s ∧ Input PRIME s.rule z ∧ xs = inputs s z ∧
      p.implFor d ctx = some .passthrough ∧ a.outputs.map Prod.fst = [s.target] ∧
      (Impl.passthrough.sem R).rel a.branch (xs.map Prod.snd) (a.outputs.map Prod.snd) := by
  rw [binding]
  constructor
  · rintro ⟨ver, s, z, hd, inside, rfl, rfl⟩
    exact ⟨ver, s, z, hd, inside, rfl, selected ctx hd, rfl, (exact_result hd.2.2.2.2.1).valid⟩
  · rintro ⟨ver, s, z, hd, inside, rfl, _, ids, rel⟩
    obtain ⟨b, ys⟩ := ((exact_result (z := z) hd.2.2.2.2.1).iff _ _).mp rel
    exact ⟨ver, s, z, hd, inside, rfl, congr (congrArg Effect.mk b) (singleton ids ys)⟩

theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {start finish : Registers}
    (ok : check rules p d ctx xs a) (chosen : p.implFor d ctx = some i)
    (built : i.build T rs = some c)
    (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem start (xs.map Prod.snd))
    (run : RunIn mem (InRange start.pc c.size) steps start finish)
    (exit : ¬ InRange start.pc c.size finish.pc) :
    c.Outcome (i.sem ⟨mem, limit⟩) mem start finish steps (xs.map Prod.snd)
      a.branch (a.outputs.map Prod.snd) := by
  obtain ⟨_, s, z, hd, _, rfl, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  exact conditional hd.2.2.2.2.1 (z := z) (rs := rs) built setting run exit

theorem complete (ctx : V1.ImplCtx) (hd : Declared p d s) (inside : Input PRIME s.rule z) :
    let v := cells s.rule.source z
    let a := answer s.rule z
    p.implFor d ctx = some .passthrough ∧
    check version p d ctx (inputs s z) (effect s z) ∧ Preserved s.rule z v a ∧
    (∀ R fresh, Executable.run R fresh .passthrough [v] = some (a.branch, a.outputs)) ∧
    Realized s.rule z := by
  have h := hd.2.2.2.2.1
  refine ⟨selected ctx hd, binding.mpr ⟨rfl, s, z, hd, inside, rfl, rfl⟩,
    preserved h inside, ?_, realized h z⟩
  intro R fresh
  unfold answer
  rw [same h]
  rfl

/-- Only report automatic agreement after checking the actual rule and
both of its endpoint domains. The mathematical check is independent. -/
def automatic (p : V1.Sierra) (d : V1.Decl) (s : Signature) (z : Int) : Bool :=
  decide (Input PRIME s.rule z) && (V1.Automatic.ruleFor p d .passthrough).any fun r =>
    (V1.Automatic.domain p s.source).any fun t =>
    (V1.Automatic.domain p s.target).any fun u =>
      decide (r.inputs = [t] ∧ r.outputs = [[u]] ∧ t.Valid (cells s.rule.source z))

theorem automatic_complete (hd : Declared p d s) (matched : automatic p d s z) :
    let v := cells s.rule.source z
    let a := answer s.rule z
    Input PRIME s.rule z ∧ ∃ r t u, V1.Automatic.ruleFor p d .passthrough = some r ∧
      V1.Automatic.domain p s.source = some t ∧ V1.Automatic.domain p s.target = some u ∧
      r.inputs = [t] ∧ r.outputs = [[u]] ∧ t.Valid v ∧ r.eval [v] = (a.branch, a.outputs) ∧
      u.Valid (cells s.rule.target z) := by
  obtain ⟨inside, found⟩ := Bool.and_eq_true_iff.mp matched
  refine ⟨of_decide_eq_true inside, ?_⟩
  obtain ⟨r, hit, rest⟩ := (Option.any_eq_true ..).mp found
  obtain ⟨t, src, rest⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨u, dst, rest⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨args, outs, typed⟩ := of_decide_eq_true rest
  have inputsOk : TypedFlow.Typed r.inputs [cells s.rule.source z] := args.symm ▸ .cons typed .nil
  obtain ⟨ts, branch, good, valid⟩ := r.valid _ inputsOk
  let R : RunContext := ⟨fun _ => none, 0⟩
  obtain ⟨b, ys⟩ := ((exact_result (z := z) hd.2.2.2.2.1).iff _ _).mp (valid R).2.2
  rw [outs, b] at branch
  rw [ys] at good
  cases branch
  cases good with
  | cons h _ => exact ⟨r, t, u, hit, src, dst, args, outs, typed, Prod.ext b ys, h⟩

end HairyCairoChecker.Math.Cast
