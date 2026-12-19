import HairyCairoSpec.Refine.MathPairConstant
import HairyCairoChecker.Math.ScalarConstant

/-! # Nominal two-limb immediate constants

The struct tag is the serialized core::integer::u256 user type ID. Both
members are the same unique u128 declaration. Each member's Const is
checked separately, and the optional NonZero wrapper names this exact
struct. Shape-compatible structs and arbitrary aggregate layouts are
outside this rule.
-/

namespace HairyCairoChecker.Math.PairConstant

open HairyCairoSpec HairyCairoSpec.Math.PairConstant HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open MathPairConstant MathUnsigned

/-- The joint inventory version for the scalar and nominal pair declarations. -/
def familyVersion := "hc-math/const-immediate/v2"

/-- Canonical little-endian u32 limbs, independent of any debug name. -/
def userType : List Nat :=
  [1436093362, 3199161217, 137809529, 1090733744, 1992983881, 3635953396, 3091818690, 39726244]

private def single (a : Lean.Json) : Bool :=
  a.getObj?.toOption.any fun obj => obj.size == 1

/-- Exact unambiguous type lookup, including reverse lookup by semantic arguments. -/
def Named (p : V1.Sierra) (id : Nat) (kind : String) (test : V1.Decl → Bool) : Prop :=
  id < 2^64 ∧ (p.types.filter fun (_, t) => t.generic == kind && test t).map Prod.fst = [id] ∧
    (p.types.lookup id).any (fun t => t.generic == kind && test t && t.args.all single) = true

instance (p : V1.Sierra) (id : Nat) (kind : String) (test : V1.Decl → Bool) :
    Decidable (Named p id kind test) := by
  unfold Named
  infer_instance

/-- Both runtime types occupy two scalar cells with ordinary copy permissions. -/
abbrev Runtime (p : V1.Sierra) (id : Nat) :=
  p.typeSize id = some 2 ∧ (p.declared.lookup id).all (· == [true, true, true, false]) = true

/-- A unique u256 nominal struct with two fields of this exact word type. -/
abbrev Pair (p : V1.Sierra) (id word : Nat) :=
  Named p id "Struct" (fun t => V1.Automatic.userId t == some userType) ∧
    (p.types.lookup id).any (fun t => (t.args.drop 1).mapM V1.typeArg == some [word, word]) = true ∧
    Runtime p id

/-- A nonzero result must wrap the actual pair type. -/
abbrev Wrapper (p : V1.Sierra) (id pair : Nat) :=
  Named p id "NonZero" (fun t => t.args.mapM V1.typeArg == some [pair]) ∧ Runtime p id

/-- Ordered references to the low and high constants. The Const type
itself has no runtime layout or storage permissions. -/
abbrev Aggregate (p : V1.Sierra) (id pair low high : Nat) :=
  Named p id "Const" (fun t => t.args.mapM V1.typeArg == some [pair, low, high]) ∧
    p.typeSize id = none ∧ (p.declared.lookup id).all (· == [false, false, false, false]) = true

/-- Every nominal ID and both raw mathematical limbs of the declaration. -/
structure Signature where
  /-- The declaration's sole type argument. -/
  outer : Nat
  /-- Output type, possibly NonZero. -/
  result : Nat
  /-- Inner aggregate Const ID for a wrapped result. -/
  inner : Option Nat
  /-- The nominal two-limb struct ID. -/
  pair : Nat
  /-- Shared u128 type of both members. -/
  word : Nat
  /-- Low limb Const ID. -/
  low : Nat
  /-- High limb Const ID. Equal limbs can share one Const ID. -/
  high : Nat
  /-- Unreduced low limb. -/
  lo : Int
  /-- Unreduced high limb. -/
  hi : Int
  deriving DecidableEq, Repr

/-- Only one legal nonzero layer can intervene above the aggregate. -/
def Chain (p : V1.Sierra) (s : Signature) : Prop :=
  match s.inner with
  | none => s.result = s.pair ∧ Aggregate p s.outer s.pair s.low s.high
  | some id => Aggregate p id s.pair s.low s.high ∧ Wrapper p s.result s.pair ∧
      ScalarConstant.Constant p s.outer s.result (.nested id)

instance (p : V1.Sierra) (s : Signature) : Decidable (Chain p s) := by
  unfold Chain
  split <;> infer_instance

/-- Nominal and mathematical validity, independent of the selected lowering. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Prop :=
  d.generic = "const_as_immediate" ∧ d.args.mapM V1.typeArg = some [s.outer] ∧
    d.args.all single = true ∧ (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    Admits s.inner.isSome s.lo s.hi ∧ ScalarConstant.Scalar p s.word (.word false 128) ∧
    Pair p s.pair s.word ∧ ScalarConstant.Constant p s.low s.word (.literal s.lo) ∧
    ScalarConstant.Constant p s.high s.word (.literal s.hi) ∧ Chain p s

instance (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Decidable (Declared p d s) := by
  unfold Declared
  infer_instance

private def ids (p : V1.Sierra) (id : Nat) : Option (List Nat) := do
  (← p.types.lookup id).args.mapM V1.typeArg

private def raw (p : V1.Sierra) (id : Nat) : Option (Nat × Int) := do
  let [a, b] := (← p.types.lookup id).args | none
  return (← V1.typeArg a, ← V1.valueArg b)

private def shape (p : V1.Sierra) (outer : Nat) : Option (Nat × Option Nat × Nat × Nat × Nat) := do
  match ← ids p outer with
  | [pair, low, high] => return (pair, none, pair, low, high)
  | [result, inner] =>
    let [pair, low, high] ← ids p inner | none
    return (result, some inner, pair, low, high)
  | _ => none

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let [outer] ← d.args.mapM V1.typeArg | none
  let (result, inner, pair, low, high) ← shape p outer
  let (word, lo) ← raw p low
  let (_, hi) ← raw p high
  return ⟨outer, result, inner, pair, word, low, high, lo, hi⟩

variable {p : V1.Sierra} {d : V1.Decl} {s : Signature} {ctx : V1.ImplCtx}
  {id pair word low high : Nat} {lo hi : Int}

private theorem named {kind : String} {test : V1.Decl → Bool} (h : Named p id kind test) :
    ∃ t, p.types.lookup id = some t ∧ t.generic = kind ∧ test t = true := by
  obtain ⟨t, lookup, hit⟩ := (Option.any_eq_true ..).mp h.2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  exact ⟨t, lookup, hit.1⟩

private theorem raw_ok {n : Int} (h : ScalarConstant.Constant p id word (.literal n)) :
    raw p id = some (word, n) := by
  obtain ⟨_, _, lookup, ty, value, _⟩ := ScalarConstant.literal_node h
  simp [raw, lookup, ty, value]

private theorem ids_ok (h : Aggregate p id pair low high) :
    ids p id = some [pair, low, high] := by
  obtain ⟨_, lookup, _, args⟩ := named h.1
  simp [ids, lookup, eq_of_beq args]

private theorem shape_ok (h : Chain p s) :
    shape p s.outer = some (s.result, s.inner, s.pair, s.low, s.high) := by
  unfold Chain at h
  split at h
  next eq =>
    rw [eq]
    simp [shape, ids_ok h.2, h.1]
  next inner eq =>
    obtain ⟨a, b, lookup, target, _, nested⟩ := ScalarConstant.nested_node h.2.2
    have outer : ids p s.outer = some [s.result, inner] := by
      simp [ids, lookup, target, nested]
    rw [eq]
    simp [shape, outer, ids_ok h.1]

private theorem found (h : Declared p d s) : candidate p d = some s := by
  obtain ⟨_, arg, _, _, _, _, _, _, first, second, chain⟩ := h
  simp [candidate, arg, shape_ok chain, raw_ok first, raw_ok second]

private theorem uncons {xs : List Lean.Json} {rest : List Nat}
    (h : xs.mapM V1.typeArg = some (id :: rest)) :
    ∃ x tail, xs = x :: tail ∧ V1.typeArg x = some id ∧ tail.mapM V1.typeArg = some rest := by
  cases xs with
  | nil => simp at h
  | cons x tail =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h
    exact ⟨x, tail, rfl, h⟩

private theorem head_type {xs : List Lean.Json} (h : xs.mapM V1.typeArg = some [id]) :
    xs.head?.bind V1.typeArg = some id := by
  obtain ⟨_, _, rfl, head, _⟩ := uncons h
  exact head

private theorem aggregate_parts (h : Aggregate p id pair low high) :
    ∃ a b c, p.types.lookup id = some ⟨"Const", [a, b, c]⟩ ∧
      V1.typeArg a = some pair ∧ V1.typeArg b = some low ∧ V1.typeArg c = some high := by
  obtain ⟨⟨tag, args⟩, lookup, rfl, hit⟩ := named h.1
  obtain ⟨a, tail, rfl, first, one⟩ := uncons (eq_of_beq hit)
  obtain ⟨b, rest, rfl, second, two⟩ := uncons one
  obtain ⟨c, last, rfl, third, final⟩ := uncons two
  cases last with
  | nil => exact ⟨a, b, c, lookup, first, second, third⟩
  | cons => simp [List.mapM_cons, Option.bind_eq_some_iff] at final

private def wordGuard (arg : Lean.Json) : Bool :=
  match [arg].mapM V1.valueArg with
  | some [n] => 0 ≤ n && n < 2^128
  | _ => false

private theorem word_cells {n : Int} (fuel : Nat) (h : Limb n)
    (scalar : ScalarConstant.Scalar p word (.word false 128))
    (leaf : ScalarConstant.Constant p id word (.literal n)) :
    p.constCells (fuel + 1) id = some [n] := by
  obtain ⟨_, b, lookup, ty, val, _⟩ := ScalarConstant.literal_node leaf
  obtain ⟨t, target, shape⟩ := (Option.any_eq_true ..).mp scalar.2
  simp only [Bool.and_eq_true, beq_iff_eq] at shape
  have name : t.generic = "u128" := shape.1.1
  rw [V1.Sierra.constCells]
  simp [lookup, ty, val, target, name, scalar.1.2.2.1, guard]
  rw [ite_eq_left]
  · rfl
  change wordGuard b = true
  simp [wordGuard, val, h.1]
  exact h.2

private theorem aggregate_empty (fuel : Nat) (h : Aggregate p id pair low high) :
    p.constValue (fuel + 1) id = none := by
  obtain ⟨_, _, _, lookup, ty, _⟩ := aggregate_parts h
  rw [V1.Sierra.constValue]
  simp [lookup, ty, guard]

private theorem aggregate_cells (fuel : Nat) (loBound : Limb lo) (hiBound : Limb hi)
    (scalar : ScalarConstant.Scalar p word (.word false 128)) (target : Pair p pair word)
    (first : ScalarConstant.Constant p low word (.literal lo))
    (second : ScalarConstant.Constant p high word (.literal hi))
    (aggregate : Aggregate p id pair low high) : p.constCells (fuel + 2) id = some [lo, hi] := by
  obtain ⟨_, _, _, lookup, ty, a, b⟩ := aggregate_parts aggregate
  obtain ⟨_, pairInfo, tag, _⟩ := named target.1
  have one := word_cells fuel loBound scalar first
  have two := word_cells fuel hiBound scalar second
  rw [V1.Sierra.constCells]
  simp [lookup, ty, a, b, pairInfo, tag, one, two, target.2.2.1, guard]

private theorem wrapper_cells {root out : Nat} (valid : Admits true lo hi)
    (body : Aggregate p id pair low high) (value : p.constCells 7 id = some [lo, hi])
    (target : Wrapper p out pair) (node : ScalarConstant.Constant p root out (.nested id)) :
    p.constValue 2 root = none ∧ p.constCells 8 root = some [lo, hi] := by
  obtain ⟨_, _, lookup, ty, raw, inner⟩ := ScalarConstant.nested_node node
  obtain ⟨_, outInfo, tag, wrap⟩ := named target.1
  have arg := head_type (eq_of_beq wrap)
  obtain ⟨_, _, _, pairInfo, member, _⟩ := aggregate_parts body
  have empty := aggregate_empty 0 body
  constructor
  · rw [V1.Sierra.constValue]
    simp [lookup, ty, raw, inner, empty, guard]
  · rw [V1.Sierra.constCells]
    simp [lookup, ty, inner, outInfo, tag, pairInfo, arg, member, value, target.2.1, guard]
    rw [ite_eq_left (limbs_nonzero valid)]
    rfl

/-- The one-cell path necessarily fails. The actual aggregate decoder
returns these two independently validated raw limbs, in order. -/
theorem decoded (hd : Declared p d s) :
    p.constValue 2 s.outer = none ∧ p.constCells 8 s.outer = some [s.lo, s.hi] := by
  obtain ⟨_, _, _, _, _, valid, scalar, target, first, second, chain⟩ := hd
  unfold Chain at chain
  split at chain
  · exact ⟨aggregate_empty 1 chain.2,
      aggregate_cells 6 valid.1 valid.2.1 scalar target first second chain.2⟩
  · rename_i id eq
    rw [eq] at valid
    have cells := aggregate_cells 5 valid.1 valid.2.1 scalar target first second chain.1
    exact wrapper_cells valid chain.1 cells chain.2.1 chain.2.2

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d s) :
    p.implFor d ctx = some (.constCells [s.lo, s.hi]) := by
  obtain ⟨empty, both⟩ := decoded hd
  rcases d with ⟨tag, args⟩
  obtain ⟨rfl, arg, _⟩ := hd
  have outer := head_type arg
  change (do
    let c ← args.head? >>= V1.typeArg
    (do
      let (target, n) ← p.constValue 2 c
      guard (p.typeSize target == some 1)
      pure (Impl.const n)) <|> (Impl.constCells <$> p.constCells 8 c)) = some (.constCells [s.lo, s.hi])
  simp [outer, empty, both]

/-- Recover the exact declaration and check the selected implementation. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Signature := do
  let s ← candidate p d
  if Declared p d s ∧ p.implFor d ctx = some (.constCells [s.lo, s.hi]) then some s else none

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

/-- No declaration in this domain can overlap the scalar proof. -/
theorem disjoint {scalar : ScalarConstant.Signature} (hd : Declared p d s)
    (hs : ScalarConstant.Declared p d scalar) : False := by
  let layout : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }
  cases (selected layout hd).symm.trans (ScalarConstant.selected layout hs)

variable {rules : String} {xs : List Sierra.Value} {a : Answer}

/-- The mathematical pair answer takes no input cells. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) : Option Answer :=
  if rules = version ∧ xs = [] then (resolve p d ctx).map fun s => answer s.lo s.hi else none

/-- Check the branch, the number of results, and both limb values. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) (a : Answer) : Bool :=
  decide (expected rules p d ctx xs = some a)

theorem binding : check rules p d ctx xs a = true ↔
    rules = version ∧ xs = [] ∧ ∃ s, Declared p d s ∧ a = answer s.lo s.hi := by
  rw [check, decide_eq_true_iff, expected]
  split
  next h =>
    simp only [Option.map_eq_some_iff, resolve_iff]
    exact ⟨fun ⟨s, hd, eq⟩ => ⟨h.1, h.2, s, hd, eq.symm⟩,
      fun ⟨_, _, s, hd, eq⟩ => ⟨s, hd, eq.symm⟩⟩
  next h =>
    exact ⟨fun bad => by contradiction, fun ⟨v, args, _⟩ => False.elim (h ⟨v, args⟩)⟩

theorem check_iff (R : RunContext) : check rules p d ctx xs a = true ↔
    rules = version ∧ xs = [] ∧ ∃ s, Declared p d s ∧
      p.implFor d ctx = some (.constCells [s.lo, s.hi]) ∧
      ((Impl.constCells [s.lo, s.hi]).sem R).rel a.branch xs a.outputs := by
  rw [binding]
  constructor
  · rintro ⟨v, rfl, s, hd, rfl⟩
    exact ⟨v, rfl, s, hd, selected ctx hd, (exact_result hd.2.2.2.2.2.1).valid⟩
  · rintro ⟨v, rfl, s, hd, _, rel⟩
    obtain ⟨b, ys⟩ := ((exact_result hd.2.2.2.2.2.1).iff _ _).mp rel
    exact ⟨v, rfl, s, hd, congr (congrArg Answer.mk b) ys⟩

/-- Every admitted returning execution has the mathematical result. -/
theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {start finish : Registers}
    (ok : check rules p d ctx xs a) (chosen : p.implFor d ctx = some i)
    (built : i.build T rs = some c) (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem start xs)
    (run : RunIn mem (InRange start.pc c.size) steps start finish)
    (exit : ¬ InRange start.pc c.size finish.pc) :
    c.Outcome (i.sem ⟨mem, limit⟩) mem start finish steps xs a.branch a.outputs := by
  obtain ⟨_, rfl, s, hd, rfl⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  exact conditional hd.2.2.2.2.2.1 (rs := rs) built setting run exit

theorem evaluator {wrapped : Bool} (h : Admits wrapped lo hi) (R : RunContext) (fresh : Felt) :
    Executable.run R fresh (.constCells [lo, hi]) [] =
      some ((answer lo hi).branch, (answer lo hi).outputs) := by
  rw [exact_cells h]
  rfl

theorem complete (ctx : V1.ImplCtx) (hd : Declared p d s) :
    let a := answer s.lo s.hi
    p.implFor d ctx = some (.constCells [s.lo, s.hi]) ∧ check version p d ctx [] a ∧
    Encoded s.inner.isSome s.lo s.hi a ∧
    (∀ R fresh, Executable.run R fresh (.constCells [s.lo, s.hi]) [] =
      some (a.branch, a.outputs)) ∧ Realized s.lo s.hi := by
  have valid := hd.2.2.2.2.2.1
  exact ⟨selected ctx hd, binding.mpr ⟨rfl, rfl, s, hd, rfl⟩, encoded valid,
    evaluator valid, realized valid⟩

/-- Check the separate automatic dispatch before using any typed rule. -/
def automatic (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Bool :=
  (V1.Automatic.ruleFor p d (.constCells [s.lo, s.hi])).any fun r => decide (r.inputs = [])

theorem automatic_complete (ctx : V1.ImplCtx) (hd : Declared p d s) (matched : automatic p d s) :
    let a := answer s.lo s.hi
    p.implFor d ctx = some (.constCells [s.lo, s.hi]) ∧
    ∃ r, V1.Automatic.ruleFor p d (.constCells [s.lo, s.hi]) = some r ∧
      r.eval [] = (a.branch, a.outputs) ∧
      ∃ ts, r.outputs[a.branch]? = some ts ∧ TypedFlow.Typed ts a.outputs := by
  obtain ⟨r, actual, validArgs⟩ := (Option.any_eq_true ..).mp matched
  have empty := of_decide_eq_true validArgs
  have input : TypedFlow.Typed r.inputs [] := empty.symm ▸ TypedFlow.Aligned.nil
  obtain ⟨ts, branch, good, valid⟩ := r.valid _ input
  let R : RunContext := ⟨fun _ => none, 0⟩
  obtain ⟨b, ys⟩ := ((exact_result hd.2.2.2.2.2.1).iff _ _).mp (valid R).2.2
  exact ⟨selected ctx hd, r, actual, Prod.ext b ys, ts, b ▸ branch, ys ▸ good⟩

end HairyCairoChecker.Math.PairConstant
