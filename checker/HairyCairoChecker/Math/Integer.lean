import HairyCairoSpec.Refine.MathField
import HairyCairoSpec.Refine.MathSigned
import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoChecker.Math.Selection

/-! # Exact, executable integer and field operation checks

Resolve the declaration independently and require the registry to agree. The
arithmetic prediction consumes neither registry outputs nor a reference
compiler answer. A valid domain witness gives totality. Every successful
evaluation carries the two directions of the Sierra bridge. -/

namespace HairyCairoChecker.Math.Integer

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Math.Unsigned HairyCairoSpec.Refine.MathUnsigned

/-- Only these concrete widths have reviewed bridges. -/
inductive Width where
  /-- 8-bit value. -/
  | u8
  /-- 16-bit value. -/
  | u16
  /-- 32-bit value. -/
  | u32
  /-- 64-bit value. -/
  | u64
  /-- 128-bit value. -/
  | u128
  deriving Repr, DecidableEq

/-- Number of bits in the mathematical value. -/
def Width.bits : Width → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64 | .u128 => 128

/-- First number outside the unsigned range. -/
def Width.bound (w : Width) : Nat := 2 ^ w.bits

/-- Absolute value of the least signed operand. -/
def Width.half (w : Width) : Nat := 2 ^ (w.bits - 1)

/-- Signed membership uses the balanced representative of the field element. -/
abbrev Width.admits (w : Width) (x : Felt) : Prop :=
  -(w.half : Int) ≤ asInt x ∧ asInt x < w.half

theorem Width.twice (w : Width) : w.bound = 2 * w.half := by cases w <;> decide
theorem Width.span (w : Width) : (w.bound : Int) = 2 * (w.half : Int) := by cases w <;> decide
theorem Width.small (w : Width) : w.bound ≤ 2^128 := by cases w <;> decide
theorem Width.fits (w : Width) : w.bound ≤ PRIME := Nat.le_trans w.small (by decide)

theorem Width.double {w : Width} (h : w ≠ .u128) : w.bound * w.bound ≤ PRIME := by
  cases w <;> first | decide | contradiction

/-- Destination contracts and operand widths are part of operation identity. -/
inductive Operation where
  /-- Addition with carry. -/
  | add
  /-- Subtraction with borrow. -/
  | sub
  /-- Equality test. -/
  | eq
  /-- Zero test. -/
  | zero
  /-- Widening product. -/
  | mul
  /-- Euclidean division and remainder. -/
  | div
  /-- Floor square root. -/
  | sqrt
  /-- Unsigned embedding into the field. -/
  | toField
  /-- Checked cast, or full-width limb split. -/
  | fromField
  /-- Signed addition or subtraction with a three-way result. -/
  | overflow (minus : Bool)
  /-- Signed ordering and unsigned residue. -/
  | diff
  /-- Equality at a signed width. -/
  | signedEq
  /-- Signed double-width product. -/
  | signedMul
  /-- Signed field embedding. -/
  | signedTo
  /-- Checked cast to signed. -/
  | signedFrom
  deriving Repr, DecidableEq

/-- The declaration determines either a concrete integer width or a field operation. -/
inductive Primitive where
  /-- Integer arithmetic or conversion at the declared width. -/
  | mk (width : Width) (op : Operation)
  /-- Total binary field operations admit the full canonical range. -/
  | field (op : Math.Field.Op)
  /-- Division takes a nonzero second operand. -/
  | fieldDiv
  /-- The nonzero branch returns the unchanged field value. -/
  | fieldZero
  /-- A unary field operation whose right operand is the raw signed declaration argument. -/
  | immediate (op : CellOp) (literal : Int)
  deriving Repr, DecidableEq

/-- Disjoint versioned rule sets share the same evidence and execution checks. -/
def Primitive.signed : Primitive → Bool
  | .field _ | .fieldDiv | .fieldZero | .immediate .. => false
  | .mk _ op => match op with
    | .overflow _ | .diff | .signedEq | .signedMul | .signedTo | .signedFrom => true
    | _ => false

/-- The rule version is checked independently for each declaration. -/
def Primitive.rules (k : Primitive) := match k with
  | .field _ | .fieldDiv | .fieldZero | .immediate .. => Math.Field.version
  | .mk .. => if k.signed then Math.Signed.version else version

/-- Exact generic identifier including the width when applicable. -/
def Primitive.name (k : Primitive) : String := match k with
  | .field .add => "felt252_add"
  | .field .sub => "felt252_sub"
  | .field .mul => "felt252_mul"
  | .fieldDiv => "felt252_div"
  | .fieldZero => "felt252_is_zero"
  | .immediate op _ => match op with
    | .add => "felt252_add_const"
    | .sub => "felt252_sub_const"
    | .mul => "felt252_mul_const"
    | .div => "felt252_div_const"
  | .mk .u128 .fromField => "u128s_from_felt252"
  | .mk w op => (if k.signed then "i" else "u") ++ s!"{w.bits}_" ++ match op with
    | .overflow sub => if sub then "overflowing_sub_impl" else "overflowing_add_impl"
    | .diff => "diff"
    | .add => "overflowing_add" | .sub => "overflowing_sub"
    | .eq | .signedEq => "eq" | .zero => "is_zero" | .mul | .signedMul => "wide_mul"
    | .div => "safe_divmod" | .sqrt => "sqrt"
    | .toField | .signedTo => "to_felt252" | .fromField | .signedFrom => "try_from_felt252"

/-- Reviewed operations without generic arguments. -/
def inventory : List Primitive :=
  [.field .add, .field .sub, .field .mul, .fieldDiv, .fieldZero] ++
  [Width.u8, .u16, .u32, .u64, .u128].flatMap fun w =>
    ([Operation.add, .sub, .eq, .zero, .div, .sqrt, .toField, .fromField,
      .overflow false, .overflow true, .diff, .signedEq, .signedTo, .signedFrom] ++
      if w = Width.u128 then [] else [Operation.mul, .signedMul]).map (Primitive.mk w)

theorem inventory_size : inventory.length = 83 := by decide

theorem inventory_unique : (inventory.map Primitive.name).Nodup := by decide

/-- Independently chosen target for comparison with the registry resolution. -/
def Primitive.implAt (k : Primitive) (high : Int) : Impl :=
  match k with
  | .field op => .feltBinOp (MathField.cell op)
  | .fieldDiv => .feltDiv
  | .fieldZero => .feltIsZero
  | .immediate op n => .feltOpConst op n
  | .mk w op => match op with
    | .add => if w = .u128 then .u128Add else .smallAdd w.bound
    | .sub => .sub w.bound
    | .eq | .signedEq => .eq
    | .zero => .feltIsZero
    | .mul => .wideMul w.bound
    | .div => if w = .u128 then .uint128Divmod else .divmod w.bound
    | .sqrt => .uintSqrt
    | .toField | .signedTo => .passthrough
    | .fromField => if w = .u128 then .uint128sFromFelt else .narrowInterval 0 w.bound
    | .overflow minus => .signedOverflow minus w.half high
    | .diff => .intDiff w.bound
    | .signedMul => .intWideMul
    | .signedFrom => .narrowInterval w.half w.bound

/-- The standalone layout reserves PC 2000 for the upper overflow exit. -/
abbrev Primitive.impl (k : Primitive) := k.implAt 2000

private theorem Primitive.direct (k : Primitive) (high : Int) :
    (k.implAt high).helper = none ∧ (k.implAt high).account = none ∧ (k.implAt high).sem = k.impl.sem := by
  cases k with
  | field _ | fieldDiv | fieldZero | immediate _ _ => exact ⟨rfl, rfl, rfl⟩
  | mk w op => cases op <;> cases w <;> exact ⟨rfl, rfl, rfl⟩

/-- Shape, width, and nonzero requirements. The pointer here is a Sierra
field cell. Its use as an address additionally requires the CASM setting. -/
inductive Domain : Primitive → List Value → Prop where
  /-- Two bounded inputs and one range-check pointer. -/
  | add {w : Width} {p x y : Felt} (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain (.mk w .add) [[p], [x], [y]]
  /-- Two bounded inputs, including the underflow case. -/
  | sub {w : Width} {p x y : Felt} (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain (.mk w .sub) [[p], [x], [y]]
  /-- Check the declared width even for the shared equality implementation. -/
  | eq {w : Width} {x y : Felt} (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain (.mk w .eq) [[x], [y]]
  /-- Only a scalar of the declared width is admissible. -/
  | zero {w : Width} {x : Felt} (hx : x.val < w.bound) : Domain (.mk w .zero) [[x]]
  /-- The widening product must fit in an unsigned scalar field cell. -/
  | mul {w : Width} {x y : Felt} (hw : w ≠ .u128) (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain (.mk w .mul) [[x], [y]]
  /-- An ordinary bounded numerator and a bounded nonzero divisor. -/
  | div {w : Width} {p x y : Felt}
      (hx : x.val < w.bound) (hy : y.val < w.bound) (nz : 0 < y.val) :
      Domain (.mk w .div) [[p], [x], [y]]
  /-- The input must fit the specific declaration, including small widths. -/
  | sqrt {w : Width} {p x : Felt} (hx : x.val < w.bound) : Domain (.mk w .sqrt) [[p], [x]]
  /-- Embedding only starts from a bounded value. -/
  | toField {w : Width} {x : Felt} (hx : x.val < w.bound) : Domain (.mk w .toField) [[x]]
  /-- All canonical field values can be checked or decomposed. -/
  | fromField {w : Width} {p x : Felt} : Domain (.mk w .fromField) [[p], [x]]
  /-- Three-way signed arithmetic requires two signed operands. -/
  | overflow {w : Width} {sub : Bool} {p x y : Felt} (hx : w.admits x) (hy : w.admits y) :
      Domain (.mk w (.overflow sub)) [[p], [x], [y]]
  /-- Both comparison operands have the declared width. -/
  | diff {w : Width} {p x y : Felt} (hx : w.admits x) (hy : w.admits y) :
      Domain (.mk w .diff) [[p], [x], [y]]
  /-- Equality also checks the signed bounds. -/
  | signedEq {w : Width} {x y : Felt} (hx : w.admits x) (hy : w.admits y) :
      Domain (.mk w .signedEq) [[x], [y]]
  /-- A signed product has twice the input width. -/
  | signedMul {w : Width} {x y : Felt} (hw : w ≠ .u128) (hx : w.admits x) (hy : w.admits y) :
      Domain (.mk w .signedMul) [[x], [y]]
  /-- Embedding preserves the entire signed value. -/
  | signedTo {w : Width} {x : Felt} (hx : w.admits x) : Domain (.mk w .signedTo) [[x]]
  /-- Conversion covers every canonical field value. -/
  | signedFrom {w : Width} {p x : Felt} : Domain (.mk w .signedFrom) [[p], [x]]
  /-- All pairs of canonical field representatives are admitted. -/
  | field {op : Math.Field.Op} {x y : Felt} : Domain (.field op) [[x], [y]]
  /-- Even a zero numerator requires a nonzero divisor. -/
  | fieldDiv {x y : Felt} (nz : y ≠ 0) : Domain .fieldDiv [[x], [y]]
  /-- Zero testing accepts every single field element. -/
  | fieldZero {x : Felt} : Domain .fieldZero [[x]]
  /-- For division the literal must be nonzero after normalization. -/
  | immediate {op : CellOp} {n : Int} {x : Felt} (safe : op = .div → MathField.constant n ≠ 0) :
      Domain (.immediate op n) [[x]]

/-- The predicted answer and proofs for all heaps and runtime limits. -/
structure Evaluation (k : Primitive) (xs : List Value) where
  /-- Entire answer, including the selected branch and updated pointer. -/
  answer : Answer
  /-- Membership of the inputs in the intended domain. -/
  admitted : Domain k xs
  /-- Existence and uniqueness for the real Sierra relation. -/
  correct : ∀ R, Exact (k.impl.sem R) xs answer

private def divide (w : Width) (p x y : Felt) : Answer :=
  division (if w = .u128 then 4 else 3) p (x.val / y.val) (x.val % y.val)

private theorem divide_exact {w : Width} {p x y : Felt} (R : RunContext)
    (hx : x.val < w.bound) (hy : y.val < w.bound) (nz : 0 < y.val) :
    Exact ((Primitive.mk w .div).impl.sem R) [[p], [x], [y]] (divide w p x y) := by
  have law := (divmod_iff x.val y.val (x.val / y.val) (x.val % y.val)).mp
    (by simp [divmod, Nat.ne_of_gt nz])
  have small := div_exact (p := p) hx hy law
  cases w <;> first | exact small | exact div128_exact hx hy law

/-- Use the exact premises of the domain constructor as the executable guard.
Only compute the answer after admission. -/
def onDomain {k : Primitive} {xs : List Value} {P : Prop} [Decidable P]
    (establish : P → Domain k xs) (answer : Unit → Answer)
    (law : P → ∀ R, Exact (k.impl.sem R) xs (answer ())) : Option (Evaluation k xs) :=
  if h : P then some ⟨answer (), establish h, law h⟩ else none

private theorem threePremises {A B C D : Prop} (f : A → B → C → D) (h : A ∧ B ∧ C) : D :=
  f h.1 h.2.1 h.2.2

/-- Predict the whole result from the input tuple. There is no fallback for
malformed values or an unlisted operation. -/
def evaluate : (k : Primitive) → (xs : List Value) → Option (Evaluation k xs)
  | .mk w .add, [[p], [x], [y]] =>
    onDomain (And.elim Domain.add) (fun _ => wrap p (unsignedAdd w.bits x.val y.val)) fun h _ => by
      have proof := add_exact (p := p) w.fits h.1 h.2
      cases w <;> exact proof
  | .mk w .sub, [[p], [x], [y]] =>
    onDomain (And.elim Domain.sub) (fun _ => wrap p (unsignedSub w.bits x.val y.val))
      fun h _ => sub_exact w.fits h.1 h.2
  | .mk _ .eq, [[x], [y]] =>
    onDomain (And.elim Domain.eq) (fun _ => equal x y) fun _ _ => eq_exact
  | .mk _ .zero, [[x]] =>
    onDomain Domain.zero (fun _ => isZero x) fun _ _ => zero_exact
  | .mk _ .mul, [[x], [y]] =>
    onDomain (threePremises Domain.mul) (fun _ => product x y)
      fun h _ => mul_exact (Width.double h.1) h.2.1 h.2.2
  | .mk w .div, [[p], [x], [y]] =>
    onDomain (threePremises Domain.div) (fun _ => divide w p x y)
      fun h R => divide_exact R h.1 h.2.1 h.2.2
  | .mk w .sqrt, [[p], [x]] =>
    onDomain Domain.sqrt (fun _ => root p x) fun h _ => sqrt_exact (Nat.lt_of_lt_of_le h w.small)
  | .mk _ .toField, [[x]] =>
    onDomain Domain.toField (fun _ => ⟨0, [[Felt.ofNat' x.val]]⟩) fun _ _ => toField_exact
  | .mk w .fromField, [[p], [x]] =>
    some ⟨if w = .u128 then limbs p x else fromField w.bound p x, .fromField, by
      intro R
      cases w <;> first | exact fromField_exact | exact limbs_exact⟩
  | .mk w (.overflow sub), [[p], [x], [y]] =>
    onDomain (And.elim Domain.overflow) (fun _ => MathSigned.overflow sub w.half p x y)
      fun h _ => MathSigned.overflow_exact sub h.1 h.2
  | .mk w .diff, [[p], [x], [y]] =>
    onDomain (And.elim Domain.diff) (fun _ => MathSigned.diff w.bound p x y)
      fun h _ => MathSigned.diff_exact w.span h.1 h.2
  | .mk _ .signedEq, [[x], [y]] =>
    onDomain (And.elim Domain.signedEq) (fun _ => MathSigned.equal x y)
      fun _ _ => MathSigned.eq_exact
  | .mk _ .signedMul, [[x], [y]] =>
    onDomain (threePremises Domain.signedMul) (fun _ => MathSigned.wide x y)
      fun _ _ => MathSigned.wide_exact
  | .mk _ .signedTo, [[x]] =>
    onDomain Domain.signedTo (fun _ => ⟨0, [[Felt.ofInt (asInt x)]]⟩)
      fun _ _ => MathSigned.toField_exact
  | .mk w .signedFrom, [[p], [x]] =>
    some ⟨MathSigned.fromField w.half (if w = .u128 then 1 else 2) p x, .signedFrom, by
      intro R
      have proof := MathSigned.fromField_exact (p := p) (x := x)
        (cost := if w = .u128 then 1 else 2) w.twice w.small
      cases w <;> exact proof⟩
  | .field op, [[x], [y]] =>
    some ⟨MathField.answer op x y, .field, fun _ => MathField.binary_exact op x y⟩
  | .fieldDiv, [[x], [y]] =>
    onDomain Domain.fieldDiv (fun _ => ⟨0, [[MathField.quotient x y]]⟩)
      fun nz _ => MathField.division_exact x y nz
  | .fieldZero, [[x]] => some ⟨isZero x, .fieldZero, fun _ => zero_exact⟩
  | .immediate op n, [[x]] =>
    onDomain Domain.immediate (fun _ => MathField.immediate op x (MathField.constant n))
      fun safe _ => MathField.immediate_exact op n x safe
  | _, _ => none

variable {k : Primitive} {xs : List Value} {a : Answer}

/-- Every admissible tuple has an independently computed answer. -/
theorem total (d : Domain k xs) : ∃ e, evaluate k xs = some e := by
  cases d <;> first
    | exact ⟨_, rfl⟩
    | exact ⟨_, dite_eq_left ‹_›⟩
    | exact ⟨_, dite_eq_left ⟨‹_›, ‹_›⟩⟩
    | exact ⟨_, dite_eq_left ⟨‹_›, ‹_›, ‹_›⟩⟩

/-- The resulting function is exactly the actual primitive relation on the
specified domain. In particular, a success cannot hide an invalid shape. -/
def predict (k : Primitive) (xs : List Value) : Option Answer :=
  (evaluate k xs).map Evaluation.answer

theorem predict_iff (R : RunContext) : predict k xs = some a ↔
    Domain k xs ∧ (k.impl.sem R).rel a.branch xs a.outputs := by
  unfold predict
  constructor
  · intro h
    obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨e.admitted, (e.correct R).valid⟩
  · rintro ⟨d, h⟩
    obtain ⟨e, he⟩ := total d
    obtain ⟨b, ys⟩ := ((e.correct R).iff _ _).mp h
    exact Option.map_eq_some_iff.mpr ⟨e, he, by cases a; cases e; simp_all⟩

/-- Any successful step of the ordinary Sierra evaluator agrees. -/
theorem agrees {R : RunContext} {fresh : Felt} {b : Nat} {ys : List Value}
    (prediction : predict k xs = some a)
    (run : Executable.run R fresh k.impl xs = some (b, ys)) :
    b = a.branch ∧ ys = a.outputs := by
  obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp prediction
  exact ((e.correct R).iff _ _).mp (Executable.run_sound run).2

/-- Every exiting run, including any assignment of hint-supplied cells,
has exactly the mathematical branch and outputs. The CASM outcome also
records the verified PC, register transitions, step count and output refs. -/
theorem casm {high T : Int} {ins : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (prediction : predict k xs = some a)
    (build : (k.implAt high).build T ins = some c)
    (setting : c.Setting ((k.implAt high).sem ⟨mem, limit⟩) ins mem s xs)
    (run : RunIn mem (InRange s.pc c.size) steps s t)
    (outside : ¬ InRange s.pc c.size t.pc) :
    c.Outcome ((k.implAt high).sem ⟨mem, limit⟩) mem s t steps xs a.branch a.outputs := by
  obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp prediction
  obtain ⟨helper, account, same⟩ := k.direct high
  have exact := e.correct ⟨mem, limit⟩
  rw [← same] at exact
  exact exact.outcome (Impl.direct_sound helper account build limit mem s t steps xs setting run outside)

/-- Operations admitting exactly one signed integer argument. -/
def immediateOps : List CellOp := [.add, .sub, .mul, .div]

/-- Keep the raw signed integer when selecting an implementation. Reject malformed argument lists. -/
def candidates (args : List Lean.Json) : List Primitive :=
  match args.mapM V1.valueArg with
  | some [] => inventory
  | some [n] => immediateOps.map fun op => .immediate op n
  | _ => []

private def lookup (d : V1.Decl) : Option Primitive :=
  (candidates d.args).find? (fun k => k.name == d.generic)

private def highPC (ctx : V1.ImplCtx) : Int := 13 + (ctx.code ()).getD 14 0

/-- Reject unknown or overloaded declarations and any registry disagreement. -/
def resolve (program : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Primitive :=
  (lookup d).bind fun k => if program.implFor d ctx = some (k.implAt (highPC ctx)) then some k else none

variable {program : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx}

theorem resolve_sound (h : resolve program d ctx = some k) :
    k ∈ candidates d.args ∧ k.name = d.generic ∧
    program.implFor d ctx = some (k.implAt (highPC ctx)) := by
  obtain ⟨k', member, eq⟩ := Option.bind_eq_some_iff.mp h
  split at eq
  case isFalse => contradiction
  cases eq
  have found := List.find?_some member
  exact ⟨List.mem_of_find?_eq_some member, eq_of_beq found, by assumption⟩

/-- Scope a prediction to a Sierra declaration and an explicit rules version. -/
def expected (rules : String) (program : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Value) : Option Answer :=
  (resolve program d ctx).bind fun k => if rules = k.rules then predict k xs else none

/-- Apply the same test separately to each proposed answer. Missing evidence
never agrees by default, even when both producers omit it. -/
def check (rules : String) (program : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Value) (candidate : Answer) : Bool :=
  decide (expected rules program d ctx xs = some candidate)

theorem check_iff (rules : String) (R : RunContext) :
    check rules program d ctx xs a = true ↔
    ∃ k, resolve program d ctx = some k ∧ rules = k.rules ∧ Domain k xs ∧
      (k.impl.sem R).rel a.branch xs a.outputs := by
  unfold check
  rw [decide_eq_true_iff]
  simp [expected, Option.bind_eq_some_iff, predict_iff R]

/-- Two successful validations imply complete agreement. The converse
would be invalid, since two producers can make the same mistake. -/
theorem agreement {rules : String} {b : Answer}
    (first : check rules program d ctx xs a) (second : check rules program d ctx xs b) : a = b :=
  Option.some.inj ((of_decide_eq_true first).symm.trans (of_decide_eq_true second))

/-- Kernel-checked reduction of the real dispatch table for every listed
generic ID. Sierra program details and layout metadata are arbitrary. -/
theorem resolve_of_mem (program : V1.Sierra) (ctx : V1.ImplCtx) (registered : k ∈ inventory) :
    resolve program ⟨k.name, []⟩ ctx = some k := by
  have found : lookup ⟨k.name, []⟩ = some k := find_unique inventory_unique registered
  have dispatched : program.implFor ⟨k.name, []⟩ ctx = some (k.implAt (highPC ctx)) := by
    cases k with
    | immediate _ _ => simp [inventory] at registered
    | fieldDiv | fieldZero => rfl
    | field op => cases op <;> rfl
    | mk w op => cases w <;> cases op <;> first
      | rfl
      | rename_i sub; cases sub <;> rfl
      | exact False.elim ((by decide : Primitive.mk .u128 .mul ∉ inventory) registered)
      | exact False.elim ((by decide : Primitive.mk .u128 .signedMul ∉ inventory) registered)
  simp [resolve, found, dispatched]

/-- Exact reduction of both dispatch tables for arbitrary decoded signed integer operands. -/
theorem resolve_immediate (program : V1.Sierra) (ctx : V1.ImplCtx) (op : CellOp)
    {args : List Lean.Json} {n : Int} (read : args.mapM V1.valueArg = some [n]) :
    let k := Primitive.immediate op n
    resolve program ⟨k.name, args⟩ ctx =
      if op = .div ∧ MathField.constant n = 0 then none else some k := by
  let k := Primitive.immediate op n
  have row : lookup ⟨k.name, args⟩ = some k := by
    unfold lookup candidates
    rw [read]
    cases op <;> rfl
  let dispatch : Option Impl := do
    let [v] ← args.mapM V1.valueArg | none
    guard (decide (op ≠ .div) || Felt.ofInt v != 0)
    pure (.feltOpConst op v)
  have selected : program.implFor ⟨k.name, args⟩ ctx = dispatch := by cases op <;> rfl
  change resolve program ⟨k.name, args⟩ ctx = _
  unfold resolve
  rw [row, selected]
  unfold dispatch
  rw [read, MathField.constant_eq]
  cases op <;> by_cases h : Felt.ofInt n = 0 <;> simp [h, guard, k, Primitive.implAt]
  exact nofun

/-- No entry may gain coverage by rejecting all the inputs in its domain. -/
theorem check_total (program : V1.Sierra) (ctx : V1.ImplCtx) (registered : k ∈ inventory)
    (domain : Domain k xs) : ∃ a, check k.rules program ⟨k.name, []⟩ ctx xs a = true := by
  obtain ⟨e, he⟩ := total domain
  refine ⟨e.answer, ?_⟩
  unfold check
  rw [decide_eq_true_iff]
  simp [expected, resolve_of_mem program ctx registered, predict, he]

/-- Bind the checked answer to the actual selected implementation. -/
theorem check_casm {rules : String} {i : Impl} {T : Int} {ins : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (accepted : check rules program d ctx xs a)
    (selected : program.implFor d ctx = some i) (build : i.build T ins = some c)
    (setting : c.Setting (i.sem ⟨mem, limit⟩) ins mem s xs)
    (run : RunIn mem (InRange s.pc c.size) steps s t)
    (outside : ¬ InRange s.pc c.size t.pc) :
    c.Outcome (i.sem ⟨mem, limit⟩) mem s t steps xs a.branch a.outputs := by
  let R : RunContext := ⟨mem, limit⟩
  obtain ⟨k, resolved, _, domain, rel⟩ := (check_iff rules R).mp accepted
  have eq := Option.some.inj (selected.symm.trans (resolve_sound resolved).2.2)
  subst i
  exact casm (high := highPC ctx) ((predict_iff R).mpr ⟨domain, rel⟩) build setting run outside

-- Keep the range-check requirement and the corresponding input layout together.
private def frame : Primitive → Bool × List RefExpr
  | .field _ | .fieldDiv => (false, LocalWitness.unary)
  | .fieldZero | .immediate .. => (false, LocalWitness.unary.take 1)
  | .mk _ op => match op with
    | .add | .sub | .div | .overflow _ | .diff => (true, LocalWitness.binary)
    | .sqrt | .fromField | .signedFrom => (true, LocalWitness.unary)
    | .toField | .signedTo | .zero => (false, LocalWitness.unary.take 1)
    | .eq | .signedEq | .mul | .signedMul => (false, LocalWitness.unary)

/-- The standalone frame supplies a separate range-check pointer where required. -/
def usesRange (k : Primitive) : Bool := (frame k).1

/-- Each argument lives in a distinct frame cell. -/
def frameInputs (k : Primitive) : List RefExpr := (frame k).2

/-- Feed the assembled fragment back into the real layout-sensitive dispatch. -/
def frameLayout (c : Compiled) : V1.ImplCtx :=
  { align := 0, outs := c.branches.map (·.outs), code := fun _ => wordsOf c.code }

theorem standalone_selected (program : V1.Sierra) (registered : k ∈ inventory)
    {c : Compiled} (built : k.impl.build 1000 (frameInputs k) = some c) :
    program.implFor ⟨k.name, []⟩ (frameLayout c) = some k.impl := by
  rw [(resolve_sound (resolve_of_mem program (frameLayout c) registered)).2.2]
  cases k with
  | field _ | fieldDiv | fieldZero | immediate _ _ => rfl
  | mk w op =>
    cases op <;> try rfl
    rename_i minus
    cases w <;> cases minus <;> rw [← Option.get_of_eq_some (by rfl) built] <;> rfl

/-! ## Constructive local execution witnesses -/

/-- The data operands are arbitrary. The standalone runner supplies its own
range-check address, disjoint from its inputs, temporaries and code. -/
def Placed (k : Primitive) (xs : List Value) : Prop :=
  usesRange k = true → xs.head? = some [LocalWitness.pointer]

/-- Existence of a complete local VM execution at the concrete frame layout.
The memory, target registers and step count work for every runtime limit. -/
def Realized (k : Primitive) (inputs : List Value) (answer : Answer) : Prop :=
  let s := if usesRange k then LocalWitness.start else LocalWitness.plain
  ∃ c mem t n, k.impl.build 1000 (frameInputs k) = some c ∧
    RunIn mem (InRange s.pc c.size) n s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∀ limit, c.Setting (k.impl.sem ⟨mem, limit⟩) (frameInputs k) mem s inputs ∧
      c.Outcome (k.impl.sem ⟨mem, limit⟩) mem s t n inputs answer.branch answer.outputs

private theorem realize (prediction : predict k xs = some a)
    (built : ∃ c, k.impl.build 1000 (frameInputs k) = some c ∧
      LocalWitness.ConstructedAt (if usesRange k then LocalWitness.start else LocalWitness.plain)
        c (frameInputs k) xs) : Realized k xs a := by
  obtain ⟨c, build, mem, t, n, run, exited, ready⟩ := built
  obtain ⟨e, _, _⟩ := Option.map_eq_some_iff.mp prediction
  refine ⟨c, mem, t, n, build, run, exited, fun limit => ?_⟩
  have setting := ready _ (e.correct ⟨mem, limit⟩).typed
  exact ⟨setting, casm (high := 2000) prediction build setting run exited⟩

open ScalarWitness

private theorem Placed.pointer {p : Felt} {rest : List Value}
    (h : Placed k ([p] :: rest)) (uses : usesRange k) : p = LocalWitness.pointer := by
  simpa using h uses

private theorem predict_realized (pred : predict k xs = some a) (placed : Placed k xs) :
    Realized k xs a := by
  have dmn := ((predict_iff ⟨fun _ => none, 0⟩).mp pred).1
  apply realize pred
  cases dmn with
  | @add w p x y hx hy =>
    obtain rfl := placed.pointer rfl
    have small := addSmall_constructed w.small hx hy
    cases w
    case u128 => exact add128_constructed hx hy
    all_goals exact small
  | @sub w p x y hx hy =>
    obtain rfl := placed.pointer rfl
    have run := sub_constructed w.bound (Nat.lt_of_lt_of_le hx w.small) (Nat.lt_of_lt_of_le hy w.small)
    cases w <;> exact run
  | @eq _ x y _ _ | @signedEq _ x y _ _ =>
    exact equality_constructed x y
  | @zero _ x _ | @fieldZero x =>
    exact zero_constructed x
  | @mul w x y hw _ _ =>
    cases w <;> first | contradiction | exact wide_constructed x y
  | @div w p x y hx hy pos =>
    obtain rfl := placed.pointer rfl
    cases w
    case u128 => exact uint128Divmod_constructed hx hy pos
    all_goals
      exact uintSafeDivmod_constructed (Nat.lt_of_lt_of_le hx (by decide))
        (Nat.lt_of_lt_of_le hy (by decide)) pos
  | @sqrt w p x hx =>
    obtain rfl := placed.pointer rfl
    exact sqrt_constructed (Nat.lt_of_lt_of_le hx w.small)
  | @toField _ x _ | @signedTo _ x _ =>
    exact passthrough_constructed x
  | @fromField w p x =>
    obtain rfl := placed.pointer rfl
    by_cases h : w = .u128
    · subst w
      exact uint128sFromFelt_constructed x
    · have small : w.bound ≤ 2^64 := by cases w <;> first | contradiction | decide
      have run := narrowFromFelt_constructed x small
      cases w <;> first | contradiction | exact run

  | @overflow w sub p x y hx hy =>
    obtain rfl := placed.pointer rfl
    exact signedOverflow_constructed sub (h := w.half) (by cases w <;> decide)
      (by cases w <;> decide) hx hy
  | @diff w p x y hx hy =>
    obtain rfl := placed.pointer rfl
    have h := w.span
    exact intDiff_constructed w.small (by unfold Near; unfold Width.admits at hx hy; omega)
  | @signedMul _ x y _ _ _ =>
    exact wide_constructed x y
  | @signedFrom w p x =>
    obtain rfl := placed.pointer rfl
    exact signedFromFelt_constructed x (len := w.bound) (shift := w.half)
      (by cases w <;> decide)
  | @field op x y =>
    exact field_constructed (MathField.cell op) (by cases op <;> decide) x y
  | @fieldDiv x y nz =>
    exact quotient_constructed x y _ (MathField.reconstruct x y nz)
  | @immediate op n x safe =>
    rw [MathField.constant_eq] at safe
    exact immediate_constructed op n x fun div => ⟨_, MathField.reconstruct x _ (safe div)⟩

/-- Every accepted answer at the designated standalone layout can be executed.
Placement into an enclosing program is a separate obligation. -/
theorem check_realized {program : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx}
    {rules : String} {k : Primitive} {xs : List Value} {a : Answer}
    (accepted : check rules program d ctx xs a)
    (resolved : resolve program d ctx = some k) (placed : Placed k xs) :
    Realized k xs a := by
  have pred : predict k xs = some a := by
    have h := of_decide_eq_true accepted
    simp only [expected, resolved, Option.bind_some] at h
    split at h <;> first | assumption | contradiction
  exact predict_realized pred placed

/-- Totality and execution existence together, without a producer-supplied result. -/
theorem complete_at_frame (program : V1.Sierra) (ctx : V1.ImplCtx) (registered : k ∈ inventory)
    (domain : Domain k xs) (placed : Placed k xs) :
    ∃ a, check k.rules program ⟨k.name, []⟩ ctx xs a = true ∧ Realized k xs a := by
  obtain ⟨a, h⟩ := check_total program ctx registered domain
  exact ⟨a, h, check_realized h (resolve_of_mem program ctx registered) placed⟩

-- One fits every integer width and is a legal divisor. Use the actual
-- frame shape to avoid maintaining a second operation and arity table.
private def sample (k : Primitive) : List Value :=
  let inputs := List.replicate (frameInputs k).length [(1 : Felt)]
  if usesRange k then inputs.set 0 [LocalWitness.pointer] else inputs

/-- Every inventory item admits a real frame assignment. -/
theorem frame_inhabited (registered : k ∈ inventory) : ∃ xs, Domain k xs ∧ Placed k xs := by
  have checked : inventory.all (fun i => (evaluate i (sample i)).isSome &&
      (!usesRange i || (sample i).head? == some [LocalWitness.pointer])) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true] at checked
  obtain ⟨he, hp⟩ := checked _ registered
  obtain ⟨result, _⟩ := Option.isSome_iff_exists.mp he
  exact ⟨_, result.admitted, fun uses => by simpa [uses] using hp⟩

/-- Every row has an actual CASM builder at the standalone layout. -/
theorem builds (registered : k ∈ inventory) : ∃ c, k.impl.build 1000 (frameInputs k) = some c := by
  obtain ⟨xs, d, placement⟩ := frame_inhabited registered
  obtain ⟨e, he⟩ := total d
  have pred : predict k xs = some e.answer := by simp [predict, he]
  obtain ⟨c, _, _, _, build, _⟩ := predict_realized pred placement
  exact ⟨c, build⟩

/-- Source naturals at the declared width survive encoding without aliasing.
The same answer passes declaration resolution and has a concrete VM run. -/
theorem equality_natural (program : V1.Sierra) (ctx : V1.ImplCtx)
    {w : Width} {x y : Nat} (hx : x < w.bound) (hy : y < w.bound) :
    let k : Primitive := .mk w .eq
    let values := [[Felt.ofNat' x], [Felt.ofNat' y]]
    let answer : Answer := ⟨if equalNat x y then 1 else 0, []⟩
    check version program ⟨k.name, []⟩ ctx values answer = true ∧ Realized k values answer := by
  have mem : Primitive.mk w .eq ∈ inventory := by cases w <;> decide
  have resolved := resolve_of_mem program ctx mem
  have ex := read_nat hx w.fits
  have ey := read_nat hy w.fits
  have predicted : predict (.mk w .eq) [[Felt.ofNat' x], [Felt.ofNat' y]] =
      some ⟨if equalNat x y then 1 else 0, []⟩ := by
    have computed : predict (.mk w .eq) [[Felt.ofNat' x], [Felt.ofNat' y]] = some (equal _ _) :=
      congrArg (Option.map Evaluation.answer) (dite_eq_left ⟨ex.symm ▸ hx, ey.symm ▸ hy⟩)
    simp [computed, equal, ex, ey]
  refine ⟨?_, realize predicted (equality_constructed _ _)⟩
  unfold check
  rw [decide_eq_true_iff]
  simp [expected, resolved, predicted, Primitive.rules, Primitive.signed]

end HairyCairoChecker.Math.Integer
