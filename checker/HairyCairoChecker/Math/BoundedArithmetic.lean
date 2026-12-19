import HairyCairoSpec.Refine.MathBoundedArithmetic
import HairyCairoChecker.Math.Bounded
import HairyCairoChecker.Math.Integer

/-! # Arithmetic with a BoundedInt result

Each operand must be an explicit BoundedInt or one of the ten signed
and unsigned machine integers. The result is always a BoundedInt. Felt,
bytes31 and NonZero operands are excluded. No automatic typing rule is
assumed for these deferred expressions.
-/

namespace HairyCairoChecker.Math.BoundedArithmetic

open HairyCairoSpec HairyCairoSpec.Math.BoundedArithmetic HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open MathBoundedArithmetic MathUnsigned

/-- Exactly the three direct generic operations. -/
def name : Op → String
  | .add => "bounded_int_add"
  | .sub => "bounded_int_sub"
  | .mul => "bounded_int_mul"

/-- Supported operator names, independent of the operand ranges. -/
def inventory : List Op := [.add, .sub, .mul]

theorem inventory_unique : (inventory.map name).Nodup := by decide

theorem covers (op : Op) : op ∈ inventory := by cases op <;> decide

/-- The implementation uses deferred binary expressions, even for signed intervals. -/
def impl (op : Op) : Impl := .feltBinOp (cell op)

/-- Exact nominal type IDs of the mathematical rule, including its result. -/
structure Signature where
  /-- Mathematical operation and operand intervals. -/
  rule : Rule
  /-- First input ID. -/
  left : Nat
  /-- Second input ID. -/
  right : Nat
  /-- Result ID. -/
  result : Nat
  deriving DecidableEq, Repr

private def singleTags (args : List Lean.Json) : Bool :=
  args.all fun a => a.getObj?.toOption.any fun obj => obj.size == 1

private def matchesRange (i : Interval) (args : List Lean.Json) : Bool :=
  args.mapM V1.valueArg == some [i.lo, i.hi]

private def bounds (p : V1.Sierra) (id : Nat) : Option (List Int) := do
  let t ← p.types.lookup id
  guard (t.generic == "BoundedInt" && singleTags t.args)
  t.args.mapM V1.valueArg

/-- The type is uniquely named, of size one and copyable, with exactly the
requested raw endpoints. The lookup and reverse lookup must agree. -/
def Nominal (p : V1.Sierra) (id : Nat) (i : Interval) : Prop :=
  Bounded.ScalarAt p id "BoundedInt" true (matchesRange i) ∧ bounds p id = some [i.lo, i.hi]

instance (p : V1.Sierra) (id : Nat) (i : Interval) : Decidable (Nominal p id i) := by
  unfold Nominal Bounded.ScalarAt
  infer_instance

/-- Nominal integer kind. Machine inputs need a distinct name even when a
BoundedInt with exactly the same interval is the result type. -/
structure Machine where
  /-- True for a signed machine integer. -/
  signed : Bool
  /-- One of the five reviewed integer widths. -/
  width : Integer.Width
  deriving DecidableEq, Repr

/-- Canonical Sierra name of a fixed-width integer. -/
def Machine.name (w : Machine) : String :=
  (if w.signed then "i" else "u") ++ toString w.width.bits

/-- Closed raw interval of a machine integer. -/
def Machine.interval (w : Machine) := machine w.signed w.width.bits

/-- Existing cell interpretation of the same nominal integer. -/
def Machine.cell (w : Machine) : TypedFlow.Cell :=
  if w.signed then .signed w.width.bits else .word w.width.bits

/-- Distinguish each supported builtin by its exact generic name. -/
def machineOf : String → Option Machine
  | "u8" => some ⟨false, .u8⟩
  | "u16" => some ⟨false, .u16⟩
  | "u32" => some ⟨false, .u32⟩
  | "u64" => some ⟨false, .u64⟩
  | "u128" => some ⟨false, .u128⟩
  | "i8" => some ⟨true, .u8⟩
  | "i16" => some ⟨true, .u16⟩
  | "i32" => some ⟨true, .u32⟩
  | "i64" => some ⟨true, .u64⟩
  | "i128" => some ⟨true, .u128⟩
  | _ => none

theorem machineOf_iff {tag : String} {w : Machine} :
    machineOf tag = some w ↔ tag = w.name := by
  constructor
  · intro hit
    unfold machineOf at hit
    split at hit <;> cases hit <;> rfl
  · rintro rfl
    rcases w with ⟨signed, width⟩
    cases signed <;> cases width <;> rfl

theorem Machine.valid (w : Machine) : w.interval.valid PRIME := by
  rcases w with ⟨signed, width⟩
  cases signed <;> cases width <;> decide

/-- The machine cell admits exactly the mathematical integer encodings. -/
theorem Machine.encodes (w : Machine) (v : Felt) :
    w.cell.ok v ↔ ∃ z, w.interval.contains z ∧ v = Felt.ofInt z := by
  rcases w with ⟨signed, width⟩
  cases signed with
  | true =>
    simp only [Machine.cell, Machine.interval, signed_membership, ↓reduceIte, and_assoc]
    exact TypedFlow.signed_iff (bits := width.bits) (by cases width <;> decide) v
  | false =>
    simp only [Machine.cell, Machine.interval, unsigned_membership, Bool.false_eq_true, ↓reduceIte]
    change v.val < width.bound ↔ ∃ z : Int, (0 ≤ z ∧ z < (width.bound : Int)) ∧ v = Felt.ofInt z
    have fits := width.fits
    constructor
    · intro small
      exact ⟨v.val, by omega, Fin.ext (by
        rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast])⟩
    · rintro ⟨z, inside, rfl⟩
      rw [Felt.val_ofInt_of_nonneg inside.1 (by omega)]
      omega

theorem Machine.domain (w : Machine) (v : Felt) :
    w.cell.ok v ↔ w.interval.contains (integer w.interval v) := by
  rw [w.encodes]
  constructor
  · rintro ⟨z, inside, rfl⟩
    rwa [decode_encode w.valid inside]
  · intro inside
    exact ⟨_, inside, (encode_decode _ _).symm⟩

/-- Input role. A primitive name takes no arguments and cannot use a
same-width user type or a NonZero wrapper as its nominal identity. -/
def Operand (p : V1.Sierra) (id : Nat) (i : Interval) : Prop :=
  match p.types.lookup id with
  | none => False
  | some t =>
    if t.generic = "BoundedInt" then Nominal p id i
    else match machineOf t.generic with
      | none => False
      | some w => t.args = [] ∧ Bounded.ScalarAt p id t.generic true List.isEmpty ∧ i = w.interval

instance (p : V1.Sierra) (id : Nat) (i : Interval) : Decidable (Operand p id i) := by
  unfold Operand
  split
  · infer_instance
  split
  · infer_instance
  split
  · infer_instance
  unfold Bounded.ScalarAt
  infer_instance

theorem operand_direct {p : V1.Sierra} {id : Nat} {i : Interval} {t : V1.Decl}
    (lookup : p.types.lookup id = some t) (tag : t.generic = "BoundedInt") :
    Operand p id i ↔ Nominal p id i := by simp [Operand, lookup, tag]

theorem operand_machine {p : V1.Sierra} {id : Nat} {i : Interval} {t : V1.Decl} {w : Machine}
    (lookup : p.types.lookup id = some t) (tag : t.generic = w.name) :
    Operand p id i ↔ t.args = [] ∧ Bounded.ScalarAt p id w.name true List.isEmpty ∧ i = w.interval := by
  have diff : w.name ≠ "BoundedInt" := by
    rcases w with ⟨signed, width⟩
    cases signed <;> cases width <;> decide
  have hit : machineOf w.name = some w := machineOf_iff.mpr rfl
  simp [Operand, lookup, tag, diff, hit]

/-- Exhaustive admission. No other nominal type is passed to the common
field implementation, even if it has the same raw memory layout. -/
theorem operand_cases {p : V1.Sierra} {id : Nat} {i : Interval} (accepted : Operand p id i) :
    Nominal p id i ∨ ∃ w : Machine,
      Bounded.ScalarAt p id w.name true List.isEmpty ∧ i = w.interval := by
  unfold Operand at accepted
  split at accepted <;> try contradiction
  split at accepted
  · exact .inl accepted
  · split at accepted <;> try contradiction
    rename_i w hit
    exact .inr ⟨w, machineOf_iff.mp hit ▸ accepted.2.1, accepted.2.2⟩

private def operandBounds (p : V1.Sierra) (id : Nat) : Option (List Int) := do
  let t ← p.types.lookup id
  if t.generic = "BoundedInt" then bounds p id
  else
    let w ← machineOf t.generic
    return [w.interval.lo, w.interval.hi]

private theorem operand_bounds {p : V1.Sierra} {id : Nat} {i : Interval} (h : Operand p id i) :
    operandBounds p id = some [i.lo, i.hi] := by
  unfold Operand at h
  split at h <;> try contradiction
  rename_i t lookup
  split at h
  next direct => simp [operandBounds, lookup, direct, h.2]
  next other =>
    split at h <;> try contradiction
    rename_i w hit
    simp [operandBounds, lookup, other, hit, h.2.2]

/-- Exact semantic arguments and nominal types, including the tight output range. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Prop :=
  d.generic = name s.rule.op ∧ singleTags d.args = true ∧
    d.args.mapM V1.typeArg = some [s.left, s.right] ∧ Valid s.rule ∧
    (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    Operand p s.left s.rule.left ∧ Operand p s.right s.rule.right ∧
    Nominal p s.result (output s.rule)

instance (p : V1.Sierra) (d : V1.Decl) (s : Signature) : Decidable (Declared p d s) := by
  unfold Declared
  infer_instance

private def candidate (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let [i, j] ← d.args.mapM V1.typeArg | none
  let [a, b] ← operandBounds p i | none
  let [c, e] ← operandBounds p j | none
  let op := if d.generic == "bounded_int_add" then Op.add else
    if d.generic == "bounded_int_sub" then Op.sub else Op.mul
  let k : Rule := ⟨op, ⟨a, b⟩, ⟨c, e⟩⟩
  let [id] := (p.types.filter fun (_, t) =>
    t.generic == "BoundedInt" && matchesRange (output k) t.args).map Prod.fst | none
  return ⟨k, i, j, id⟩

variable {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {s : Signature}

private theorem found (hd : Declared p d s) : candidate p d = some s := by
  rcases s with ⟨⟨op, l, r⟩, i, j, id⟩
  obtain ⟨tag, _, args, _, _, _, left, right, result⟩ := hd
  simp only at tag args left right result
  simp only [candidate, args, Option.bind_eq_bind, Option.bind_some,
    operand_bounds left, operand_bounds right, tag]
  cases op <;> erw [result.1.1] <;> rfl

theorem selected (ctx : V1.ImplCtx) (hd : Declared p d s) :
    p.implFor d ctx = some (impl s.rule.op) := by
  rcases d with ⟨id, args⟩
  obtain ⟨rfl, _⟩ := hd
  cases s.rule.op <;> rfl

/-- Check the nominal declaration and the actual registry dispatch. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Signature := do
  let s ← candidate p d
  if Declared p d s ∧ p.implFor d ctx = some (impl s.rule.op) then some s else none

theorem resolve_iff : resolve p d ctx = some s ↔ Declared p d s := by
  constructor
  · intro h
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp h
    split at ok
    next valid => cases ok; exact valid.1
    next => contradiction
  · intro hd
    simp [resolve, found hd, hd, selected ctx hd]

variable {xs : List Sierra.Value} {a : Answer} {rules : String} {x y : Int}

/-- The execution-independent mathematical answer of a specialized declaration. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) : Option Answer := do
  let s ← resolve p d ctx
  if rules = version then predict s.rule xs else none

/-- Require the exact branch and output cells. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Sierra.Value) (a : Answer) : Bool :=
  decide (expected rules p d ctx xs = some a)

theorem binding : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ s, Declared p d s ∧ predict s.rule xs = some a := by
  unfold check
  rw [decide_eq_true_iff]
  simp only [expected, Option.bind_eq_bind, Option.bind_eq_some_iff, resolve_iff]
  constructor
  · rintro ⟨s, hd, pred⟩
    split at pred
    · exact ⟨by assumption, s, hd, pred⟩
    · contradiction
  · rintro ⟨rfl, s, hd, pred⟩
    exact ⟨s, hd, by simp [pred]⟩

/-- A fixed-width operand is typed by its actual primitive cell domain.
The signature fixes the ID and its name independently of this proof. -/
def TypedMachine (p : V1.Sierra) (id : Nat) (v : Felt) : Prop :=
  ∀ t (w : Machine), p.types.lookup id = some t → t.generic = w.name → w.cell.ok v

private theorem typed_machine {id : Nat} {i : Interval} (operand : Operand p id i)
    (inside : i.contains x) : TypedMachine p id (Felt.ofInt x) := by
  intro t w lookup tag
  have eq := ((operand_machine lookup tag).mp operand).2.2
  exact (w.encodes _).mpr ⟨x, eq ▸ inside, rfl⟩

/-- Every accepted declaration enforces the signed/unsigned machine
domains wherever its actual nominal arguments are fixed-width integers. -/
theorem check_machine (ok : check rules p d ctx xs a) :
    ∃ s u v, Declared p d s ∧ xs = [[u], [v]] ∧
      TypedMachine p s.left u ∧ TypedMachine p s.right v := by
  obtain ⟨_, s, hd, pred⟩ := binding.mp ok
  obtain ⟨_, x, y, inside, rfl, _⟩ := (predict_iff ..).mp pred
  refine ⟨s, _, _, hd, rfl, ?_⟩
  obtain ⟨_, _, _, _, _, _, left, right, _⟩ := hd
  exact ⟨typed_machine left inside.1, typed_machine right inside.2⟩

theorem check_iff (R : RunContext) : check rules p d ctx xs a = true ↔
    rules = version ∧ ∃ s, Declared p d s ∧ p.implFor d ctx = some (impl s.rule.op) ∧
      (∃ x y, Admits s.rule x y ∧ xs = inputs x y) ∧
      ((impl s.rule.op).sem R).rel a.branch xs a.outputs := by
  rw [binding]
  constructor
  · rintro ⟨v, s, hd, pred⟩
    obtain ⟨_, actual, rel⟩ := (relation_iff ..).mp pred
    exact ⟨v, s, hd, selected ctx hd, actual, rel⟩
  · rintro ⟨v, s, hd, _, actual, rel⟩
    exact ⟨v, s, hd, (relation_iff ..).mpr ⟨hd.2.2.2.1, actual, rel⟩⟩

/-- The actual executable evaluator and every legal mathematical result agree. -/
theorem evaluator (op : Op) (x y : Int) (R : RunContext) (fresh : Felt) :
    let a := answer op x y
    Executable.run R fresh (impl op) (inputs x y) = some (a.branch, a.outputs) := by
  change some (0, [[(cell op).fn (Felt.ofInt x) (Felt.ofInt y)]]) =
    some (0, [[Felt.ofInt (value op x y)]])
  rw [implements]

/-- Recover the original result as an integer, in addition to proving its
cell. All three interval predicates are enforced at the declaration gate. -/
theorem check_output (ok : check rules p d ctx xs a) :
    ∃ s x y z, Declared p d s ∧ Admits s.rule x y ∧ xs = inputs x y ∧
      a.branch = 0 ∧ a.outputs = [[z]] ∧ integer (output s.rule) z = value s.rule.op x y := by
  obtain ⟨_, s, hd, pred⟩ := binding.mp ok
  obtain ⟨legal, x, y, inside, rfl, rfl⟩ := (predict_iff ..).mp pred
  obtain ⟨z, out, decode⟩ := recovers legal inside
  exact ⟨s, x, y, z, hd, inside, rfl, rfl, out, decode⟩

private theorem outcome (op : Op) {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (built : (impl op).build T rs = some c)
    (setting : c.Setting ((impl op).sem ⟨mem, limit⟩) rs mem s (inputs x y))
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome ((impl op).sem ⟨mem, limit⟩) mem s t steps (inputs x y)
      (answer op x y).branch (answer op x y).outputs := by
  obtain ⟨b, ys, result⟩ := Impl.direct_sound (i := impl op) rfl rfl
    built limit mem s t steps _ setting run exit
  have rel : ((impl op).sem ⟨mem, limit⟩).rel b (inputs x y) ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := result
    exact h
  obtain ⟨rfl, rfl⟩ := ((exact_result op x y).iff _ _).mp rel
  exact result

/-- Every exiting run of the selected builder yields the exact answer.
This includes every legal choice of its dereferenced or immediate RHS. -/
theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {start finish : Registers}
    (ok : check rules p d ctx xs a) (chosen : p.implFor d ctx = some i)
    (built : i.build T rs = some c) (setting : c.Setting (i.sem ⟨mem, limit⟩) rs mem start xs)
    (run : RunIn mem (InRange start.pc c.size) steps start finish)
    (exit : ¬ InRange start.pc c.size finish.pc) :
    c.Outcome (i.sem ⟨mem, limit⟩) mem start finish steps xs a.branch a.outputs := by
  obtain ⟨_, s, hd, pred⟩ := binding.mp ok
  cases Option.some.inj (chosen.symm.trans (selected ctx hd))
  obtain ⟨_, x, y, _, rfl, rfl⟩ := (predict_iff ..).mp pred
  exact outcome s.rule.op built setting run exit

open LocalWitness

/-- A direct deferred expression has zero instruction words. Prove the
actual output reference is defined at an unchanged register state. -/
def Realized (op : Op) (x y : Int) : Prop :=
  let xs := inputs x y
  let a := answer op x y
  ∃ c mem, (impl op).build 1000 unary = some c ∧ c.size = 0 ∧
    RunIn mem (InRange plain.pc c.size) 0 plain plain ∧ ¬ InRange plain.pc c.size plain.pc ∧
    ∀ limit, c.Setting ((impl op).sem ⟨mem, limit⟩) unary mem plain xs ∧
      c.Outcome ((impl op).sem ⟨mem, limit⟩) mem plain plain 0 xs a.branch a.outputs

theorem realized (op : Op) (x y : Int) : Realized op x y := by
  obtain ⟨c, build, mem, t, n, run, exit, ready⟩ := ScalarWitness.field_constructed
    (cell op) (by cases op <;> decide) (Felt.ofInt x) (Felt.ofInt y)
  have empty : c.size = 0 := by cases op <;> cases build <;> rfl
  cases run with
  | step inside => unfold InRange at inside; omega
  | done =>
    refine ⟨c, mem, build, empty, .done _, exit, fun limit => ?_⟩
    let R : RunContext := ⟨mem, limit⟩
    have setting := ready ((impl op).sem R) (exact_result op x y).typed
    exact ⟨setting, outcome op (x := x) (y := y) (limit := limit) (T := 1000) (rs := unary)
      build setting (.done _) exit⟩

/-- Any admitted direct declaration and raw inputs have their full
mathematical answer, actual Sierra evaluation and constructive local CASM
execution. The output decodes to the same integer in the result interval. -/
theorem complete (ctx : V1.ImplCtx) (hd : Declared p d s) (inside : Admits s.rule x y) :
    let op := s.rule.op
    let a := answer op x y
    p.implFor d ctx = some (impl op) ∧ check version p d ctx (inputs x y) a ∧
    (∀ R fresh, Executable.run R fresh (impl op) (inputs x y) = some (a.branch, a.outputs)) ∧
    (∃ z, a.outputs = [[z]] ∧ integer (output s.rule) z = value op x y) ∧ Realized op x y := by
  have legal := hd.2.2.2.1
  exact ⟨selected ctx hd, binding.mpr ⟨rfl, s, hd, total legal inside⟩,
    evaluator _ _ _, recovers legal inside, realized _ _ _⟩

private def scalarType (i : Interval) : Option TypedFlow.Ty :=
  if h : i.lo = 0 ∧ 0 < i.hi.toNat ∧ i.hi.toNat < 2^128 then
    some (TypedFlow.scalar (.carry i.hi.toNat h.2))
  else if h : 0 < i.lo ∧ i.lo ≤ i.hi ∧ i.hi < PRIME then
    some (TypedFlow.scalar (.positive i.lo i.hi h false))
  else if h : TypedFlow.Nonpositive i.lo i.hi false then
    some (TypedFlow.scalar (.nonpositive i.lo i.hi false h))
  else if h : -(2^127) ≤ i.lo ∧ i.lo < 0 ∧ 0 < i.hi ∧ i.hi < 2^127 then
    some (TypedFlow.scalar (.crossing i.lo i.hi h false))
  else none

private theorem typed_scalar {i : Interval} {t : TypedFlow.Ty} (hit : scalarType i = some t)
    (inside : i.contains x) : t.Valid [Felt.ofInt x] := by
  unfold scalarType at hit
  change i.lo ≤ x ∧ x ≤ i.hi at inside
  split at hit
  · cases hit
    have pos : 0 ≤ x := by omega
    have small : x < PRIME := by have := PRIME_eq; omega
    refine .cons ?_ .nil
    change (Felt.ofInt x).val ≤ i.hi.toNat
    rw [Felt.val_ofInt_of_nonneg pos small]
    omega
  · split at hit
    · cases hit
      have hz : ((Felt.ofInt x).val : Int) = x := by
        rw [Felt.val_ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
      exact .cons ⟨by omega, by omega⟩ .nil
    split at hit
    next valid =>
      cases hit
      exact .cons ((TypedFlow.nonpositive_iff valid _).mpr
        ⟨x,inside.1,inside.2,by simp,rfl⟩) .nil
    split at hit
    next valid =>
      cases hit
      refine .cons ?_ .nil
      simp only [TypedFlow.Cell.ok, asInt_ofInt (n := x) (by omega) (by omega),
        Bool.false_eq_true, false_implies, and_true]
      exact inside
    contradiction

private def negatedInputs : List Interval :=
  [⟨-127,127⟩, ⟨-128,-1⟩, ⟨0,128⟩, ⟨0,126⟩, ⟨1-2^63,2^63-1⟩,
   ⟨-(2^127),-1⟩, ⟨0,2^127⟩]

private def typedSignature (k : Rule) :
    Option (List TypedFlow.Ty × List (List TypedFlow.Ty)) := do
  if k.op = .add ∨ k = ⟨.sub, ⟨1, 2^16-1⟩, ⟨1, 1⟩⟩ ∨
      (k.op = .mul ∧ k.left ∈ negatedInputs ∧ k.right = ⟨-1,-1⟩) then
    return ([← scalarType k.left, ← scalarType k.right], [[← scalarType (output k)]])
  else none

private theorem decrement_iff (l r : Interval) :
    (typedSignature ⟨.sub, l, r⟩).isSome = true ↔ l = ⟨1, 65535⟩ ∧ r = ⟨1, 1⟩ := by
  constructor
  · intro found
    unfold typedSignature at found
    split at found
    next allowed => simpa using allowed
    next => contradiction
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem negation_iff (l r : Interval) :
    (typedSignature ⟨.mul, l, r⟩).isSome = true ↔ l ∈ negatedInputs ∧ r = ⟨-1,-1⟩ := by
  constructor
  · intro found
    unfold typedSignature at found
    split at found
    next allowed => simpa using allowed
    next => contradiction
  · rintro ⟨h,rfl⟩
    simp [negatedInputs] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Verify the actual carry addition, u16 decrement and signed negation signatures. -/
def automatic (p : V1.Sierra) (d : V1.Decl) (k : Rule) : Bool :=
  (V1.Automatic.ruleFor p d (impl k.op)).any fun r =>
    decide (typedSignature k = some (r.inputs, r.outputs))

/-- For this checked subset, the interval hypotheses imply both input
typing and full typed output agreement. No automatic rule is added. -/
theorem automatic_complete (ctx : V1.ImplCtx) (hd : Declared p d s) (matched : automatic p d s.rule)
    (inside : Admits s.rule x y) :
    let a := answer s.rule.op x y
    p.implFor d ctx = some (impl s.rule.op) ∧
    ∃ r, V1.Automatic.ruleFor p d (impl s.rule.op) = some r ∧
      TypedFlow.Typed r.inputs (inputs x y) ∧ r.eval (inputs x y) = (a.branch, a.outputs) ∧
      ∃ ts, r.outputs[a.branch]? = some ts ∧ TypedFlow.Typed ts a.outputs := by
  obtain ⟨r, hit, shape⟩ := (Option.any_eq_true ..).mp matched
  have typed : TypedFlow.Typed r.inputs (inputs x y) := by
    have sig := of_decide_eq_true shape
    unfold typedSignature at sig
    split at sig <;> try contradiction
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at sig
    obtain ⟨u, hu, v, hv, _, _, args, _⟩ := sig
    rw [← args]
    exact .cons (typed_scalar hu inside.1) (.cons (typed_scalar hv inside.2) .nil)
  obtain ⟨ts, branch, good, valid⟩ := r.valid _ typed
  let R : RunContext := ⟨fun _ => none, 0⟩
  obtain ⟨b, ys⟩ := ((exact_result s.rule.op x y).iff _ _).mp (valid R).2.2
  exact ⟨selected ctx hd, r, hit, typed, Prod.ext b ys, ts, b ▸ branch, ys ▸ good⟩

end HairyCairoChecker.Math.BoundedArithmetic
