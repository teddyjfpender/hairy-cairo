import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoChecker.SierraCasm.Executable

/-! # Exact, executable unsigned operation checks

Resolve the declaration independently and require the registry to agree. The
arithmetic prediction consumes neither registry outputs nor a reference
compiler answer. A valid domain witness gives totality. Every successful
evaluation carries the two directions of the Sierra bridge. -/

namespace HairyCairoChecker.Math.Unsigned

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Math.Unsigned HairyCairoSpec.Refine.MathUnsigned

/-- Only these concrete widths have reviewed bridges. -/
inductive Width where
  /-- Unsigned 8-bit value. -/
  | u8
  /-- Unsigned 16-bit value. -/
  | u16
  /-- Unsigned 32-bit value. -/
  | u32
  /-- Unsigned 64-bit value. -/
  | u64
  /-- Unsigned 128-bit value. -/
  | u128
  deriving Repr, DecidableEq

/-- Number of bits in the mathematical value. -/
def Width.bits : Width → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64 | .u128 => 128

/-- First number outside the unsigned range. -/
def Width.bound (w : Width) : Nat := 2 ^ w.bits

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
  deriving Repr, DecidableEq

/-- A fully specialized unsigned instruction. -/
structure Primitive where
  /-- Input width, or limb width for casts from a field cell. -/
  width : Width
  /-- Arithmetic or conversion family. -/
  op : Operation
  deriving Repr, DecidableEq

/-- Exact generic identifier including the width. -/
def Primitive.name (k : Primitive) : String :=
  if k = ⟨.u128, .fromField⟩ then "u128s_from_felt252" else
  s!"u{k.width.bits}_" ++ match k.op with
    | .add => "overflowing_add" | .sub => "overflowing_sub"
    | .eq => "eq" | .zero => "is_zero" | .mul => "wide_mul"
    | .div => "safe_divmod" | .sqrt => "sqrt"
    | .toField => "to_felt252" | .fromField => "try_from_felt252"

/-- The only checked concrete operations. No wildcard matching on generic names. -/
def inventory : List Primitive :=
  [Width.u8, .u16, .u32, .u64, .u128].flatMap fun w =>
    ([Operation.add, .sub, .eq, .zero, .div, .sqrt, .toField, .fromField] ++
      if w = Width.u128 then [] else [Operation.mul]).map (fun op => ⟨w, op⟩)

theorem inventory_size : inventory.length = 44 := by decide

theorem inventory_unique : (inventory.map Primitive.name).Nodup := by decide

/-- Independently chosen target for comparison with the registry resolution. -/
def Primitive.impl (k : Primitive) : Impl :=
  let w := k.width
  match k.op with
  | .add => if w = .u128 then .u128Add else .smallAdd w.bound
  | .sub => .sub w.bound
  | .eq => .eq
  | .zero => .feltIsZero
  | .mul => .wideMul w.bound
  | .div => if w = .u128 then .uint128Divmod else .divmod w.bound
  | .sqrt => .uintSqrt
  | .toField => .passthrough
  | .fromField => if w = .u128 then .uint128sFromFelt else .narrowInterval 0 w.bound

private theorem Primitive.direct (k : Primitive) :
    k.impl.helper = none ∧ k.impl.account = none := by
  rcases k with ⟨w, op⟩
  cases op <;> cases w <;> exact ⟨rfl, rfl⟩

/-- Shape, width, and nonzero requirements. The pointer here is a Sierra
field cell. Its use as an address additionally requires the CASM setting. -/
inductive Domain : Primitive → List Value → Prop where
  /-- Two bounded inputs and one range-check pointer. -/
  | add {w : Width} {p x y : Felt} (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain ⟨w, .add⟩ [[p], [x], [y]]
  /-- Two bounded inputs, including the underflow case. -/
  | sub {w : Width} {p x y : Felt} (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain ⟨w, .sub⟩ [[p], [x], [y]]
  /-- Check the declared width even for the shared equality implementation. -/
  | eq {w : Width} {x y : Felt} (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain ⟨w, .eq⟩ [[x], [y]]
  /-- Only a scalar of the declared width is admissible. -/
  | zero {w : Width} {x : Felt} (hx : x.val < w.bound) : Domain ⟨w, .zero⟩ [[x]]
  /-- The widening product must fit in an unsigned scalar field cell. -/
  | mul {w : Width} {x y : Felt} (hw : w ≠ .u128) (hx : x.val < w.bound) (hy : y.val < w.bound) :
      Domain ⟨w, .mul⟩ [[x], [y]]
  /-- An ordinary bounded numerator and a bounded nonzero divisor. -/
  | div {w : Width} {p x y : Felt}
      (hx : x.val < w.bound) (hy : y.val < w.bound) (nz : 0 < y.val) :
      Domain ⟨w, .div⟩ [[p], [x], [y]]
  /-- The input must fit the specific declaration, including small widths. -/
  | sqrt {w : Width} {p x : Felt} (hx : x.val < w.bound) : Domain ⟨w, .sqrt⟩ [[p], [x]]
  /-- Embedding only starts from a bounded value. -/
  | toField {w : Width} {x : Felt} (hx : x.val < w.bound) : Domain ⟨w, .toField⟩ [[x]]
  /-- All canonical field values can be checked or decomposed. -/
  | fromField {w : Width} {p x : Felt} : Domain ⟨w, .fromField⟩ [[p], [x]]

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

/-- Predict the whole result from the input tuple. There is no fallback for
malformed values or an unlisted operation. -/
def evaluate : (k : Primitive) → (xs : List Value) → Option (Evaluation k xs)
  | ⟨w, .add⟩, [[p], [x], [y]] =>
    if h : x.val < w.bound ∧ y.val < w.bound then
      some ⟨wrap p (unsignedAdd w.bits x.val y.val), .add h.1 h.2, by
        intro R
        have proof := add_exact (p := p) w.fits h.1 h.2
        cases w <;> exact proof⟩
    else none
  | ⟨w, .sub⟩, [[p], [x], [y]] =>
    if h : x.val < w.bound ∧ y.val < w.bound then
      some ⟨wrap p (unsignedSub w.bits x.val y.val), .sub h.1 h.2, fun _ => sub_exact w.fits h.1 h.2⟩
    else none
  | ⟨w, .eq⟩, [[x], [y]] =>
    if h : x.val < w.bound ∧ y.val < w.bound then
      some ⟨equal x y, .eq h.1 h.2, fun _ => eq_exact⟩
    else none
  | ⟨w, .zero⟩, [[x]] =>
    if h : x.val < w.bound then some ⟨isZero x, .zero h, fun _ => zero_exact⟩ else none
  | ⟨w, .mul⟩, [[x], [y]] =>
    if h : w ≠ .u128 ∧ x.val < w.bound ∧ y.val < w.bound then
      some ⟨product x y, .mul h.1 h.2.1 h.2.2, fun _ => mul_exact (Width.double h.1) h.2.1 h.2.2⟩
    else none
  | ⟨w, .div⟩, [[p], [x], [y]] =>
    if h : x.val < w.bound ∧ y.val < w.bound ∧ 0 < y.val then
      some ⟨divide w p x y, .div h.1 h.2.1 h.2.2, fun R => divide_exact R h.1 h.2.1 h.2.2⟩
    else none
  | ⟨w, .sqrt⟩, [[p], [x]] =>
    if h : x.val < w.bound then
      some ⟨root p x, .sqrt h, fun _ => sqrt_exact (Nat.lt_of_lt_of_le h w.small)⟩
    else none
  | ⟨w, .toField⟩, [[x]] =>
    if h : x.val < w.bound then
      some ⟨⟨0, [[Felt.ofNat' x.val]]⟩, .toField h, fun _ => toField_exact⟩
    else none
  | ⟨w, .fromField⟩, [[p], [x]] =>
    some ⟨if w = .u128 then limbs p x else fromField w.bound p x, .fromField, by
      intro R
      cases w <;> first | exact fromField_exact | exact limbs_exact⟩
  | _, _ => none

variable {k : Primitive} {xs : List Value} {a : Answer}

/-- Every admissible tuple has an independently computed answer. -/
theorem total (d : Domain k xs) : ∃ e, evaluate k xs = some e := by
  cases d <;> simp_all [evaluate]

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
theorem casm {T : Int} {ins : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (prediction : predict k xs = some a)
    (build : k.impl.build T ins = some c)
    (setting : c.Setting (k.impl.sem ⟨mem, limit⟩) ins mem s xs)
    (run : RunIn mem (InRange s.pc c.size) steps s t)
    (outside : ¬ InRange s.pc c.size t.pc) :
    c.Outcome (k.impl.sem ⟨mem, limit⟩) mem s t steps xs a.branch a.outputs := by
  obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp prediction
  obtain ⟨b, ys, result⟩ :=
    Impl.direct_sound k.direct.1 k.direct.2 build limit mem s t steps xs setting run outside
  have rel : (k.impl.sem ⟨mem, limit⟩).rel b xs ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := result
    exact h
  obtain ⟨rfl, rfl⟩ := ((e.correct ⟨mem, limit⟩).iff _ _).mp rel
  exact result

/-- Reject unknown or overloaded declarations and any registry disagreement. -/
def resolve (program : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Primitive :=
  inventory.find? (fun k =>
    d.args.isEmpty && k.name == d.generic && decide (program.implFor d ctx = some k.impl))

variable {program : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx}

theorem resolve_sound (h : resolve program d ctx = some k) :
    k ∈ inventory ∧ d.args = [] ∧ k.name = d.generic ∧ program.implFor d ctx = some k.impl := by
  have found := List.find?_some h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at found
  exact ⟨List.mem_of_find?_eq_some h, found.1.1, found.1.2, found.2⟩

/-- Scope a prediction to a Sierra declaration and an explicit rules version. -/
def expected (rules : String) (program : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Value) : Option Answer :=
  if rules = version then (resolve program d ctx).bind (fun k => predict k xs) else none

/-- Apply the same test separately to each proposed answer. Missing evidence
never agrees by default, even when both producers omit it. -/
def check (rules : String) (program : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List Value) (candidate : Answer) : Bool :=
  decide (expected rules program d ctx xs = some candidate)

theorem check_iff (rules : String) (R : RunContext) :
    check rules program d ctx xs a = true ↔ rules = version ∧
    ∃ k, resolve program d ctx = some k ∧ Domain k xs ∧
      (k.impl.sem R).rel a.branch xs a.outputs := by
  unfold check
  rw [decide_eq_true_iff]
  by_cases h : rules = version <;> simp [expected, h, Option.bind_eq_some_iff, predict_iff R]

/-- Two successful validations imply complete agreement. The converse
would be invalid, since two producers can make the same mistake. -/
theorem agreement {rules : String} {b : Answer}
    (first : check rules program d ctx xs a) (second : check rules program d ctx xs b) : a = b :=
  Option.some.inj ((of_decide_eq_true first).symm.trans (of_decide_eq_true second))

/-- Kernel-checked reduction of the real dispatch table for every listed
generic ID. Sierra program details and layout metadata are arbitrary. -/
theorem resolve_of_mem (program : V1.Sierra) (ctx : V1.ImplCtx) (registered : k ∈ inventory) :
    resolve program ⟨k.name, []⟩ ctx = some k := by
  rcases k with ⟨w, op⟩
  cases w <;> cases op <;> first
    | rfl
    | exact False.elim ((by decide : Primitive.mk .u128 .mul ∉ inventory) registered)

/-- No entry may gain coverage by rejecting all the inputs in its domain. -/
theorem check_total (program : V1.Sierra) (ctx : V1.ImplCtx) (registered : k ∈ inventory)
    (domain : Domain k xs) : ∃ a, check version program ⟨k.name, []⟩ ctx xs a = true := by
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
  obtain ⟨_, k, resolved, domain, rel⟩ := (check_iff rules R).mp accepted
  have eq := Option.some.inj (selected.symm.trans (resolve_sound resolved).2.2.2)
  subst i
  exact casm ((predict_iff R).mpr ⟨domain, rel⟩) build setting run outside

/-- A concrete input layout with distinct frame cells, useful for checking
that an implementation can actually be built for each inventory row. -/
def frameInputs (k : Primitive) : List RefExpr :=
  let cell : Int → RefExpr := fun i => [.deref ⟨.fp, i⟩]
  match k.op with
  | .add | .sub | .div => [cell 0, cell 1, cell 2]
  | .toField | .zero => [cell 0]
  | _ => [cell 0, cell 1]

/-- Builder existence on that layout. This does not imply existence of a
CASM run, which additionally requires a satisfying memory and trace. -/
theorem builds (registered : k ∈ inventory) : ∃ c, k.impl.build 1000 (frameInputs k) = some c := by
  rcases k with ⟨w, op⟩
  cases w <;> cases op <;> first
    | exact ⟨_, rfl⟩
    | exact False.elim ((by decide : Primitive.mk .u128 .mul ∉ inventory) registered)

/-! ## Constructive local execution witnesses -/

/-- The physical layout is independent of both the answers and the data. -/
def usesRange (k : Primitive) : Bool :=
  match k.op with
  | .add | .sub | .div | .sqrt | .fromField => true
  | _ => false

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
  exact ⟨setting, casm prediction build setting run exited⟩

open ScalarWitness

/-- Every accepted answer at the designated standalone layout can be executed.
Placement into an enclosing program is a separate obligation. -/
theorem check_realized {program : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx}
    {rules : String} {k : Primitive} {xs : List Value} {a : Answer}
    (accepted : check rules program d ctx xs a)
    (resolved : resolve program d ctx = some k) (placed : Placed k xs) :
    Realized k xs a := by
  have pred : predict k xs = some a := by
    have h := of_decide_eq_true accepted
    have current := ((check_iff rules ⟨fun _ => none, 0⟩).mp accepted).1
    simpa [expected, current, resolved] using h
  have dmn := ((predict_iff ⟨fun _ => none, 0⟩).mp pred).1
  cases dmn
  · rename_i w p x y hx hy
    have hp : p = LocalWitness.pointer := by simpa using placed rfl
    subst p
    apply realize pred
    have small := addSmall_constructed w.small hx hy
    cases w
    case u128 => exact add128_constructed hx hy
    all_goals exact small
  · rename_i w p x y hx hy
    have hp : p = LocalWitness.pointer := by simpa using placed rfl
    subst p
    apply realize pred
    have run := sub_constructed w.bound (Nat.lt_of_lt_of_le hx w.small) (Nat.lt_of_lt_of_le hy w.small)
    cases w <;> exact run
  · rename_i x y _ _
    exact realize pred (equality_constructed x y)
  · rename_i x _
    exact realize pred (zero_constructed x)
  · rename_i w x y hw _ _
    apply realize pred
    cases w <;> first | contradiction | exact wide_constructed x y
  · rename_i w p x y hx hy pos
    have hp : p = LocalWitness.pointer := by simpa using placed rfl
    subst p
    apply realize pred
    cases w
    case u128 => exact uint128Divmod_constructed hx hy pos
    all_goals
      exact uintSafeDivmod_constructed (Nat.lt_of_lt_of_le hx (by decide))
        (Nat.lt_of_lt_of_le hy (by decide)) pos
  · rename_i w p x hx
    have hp : p = LocalWitness.pointer := by simpa using placed rfl
    subst p
    exact realize pred (sqrt_constructed (Nat.lt_of_lt_of_le hx w.small))
  · rename_i x _
    exact realize pred (passthrough_constructed x)
  · rename_i w p x
    have hp : p = LocalWitness.pointer := by simpa using placed rfl
    subst p
    apply realize pred
    by_cases h : w = .u128
    · subst w
      exact uint128sFromFelt_constructed x
    · have small : w.bound ≤ 2^64 := by cases w <;> first | contradiction | decide
      have run := narrowFromFelt_constructed x small
      cases w <;> first | contradiction | exact run

/-- Totality and execution existence together, without a producer-supplied result. -/
theorem complete_at_frame (program : V1.Sierra) (ctx : V1.ImplCtx) (registered : k ∈ inventory)
    (domain : Domain k xs) (placed : Placed k xs) :
    ∃ a, check version program ⟨k.name, []⟩ ctx xs a = true ∧ Realized k xs a := by
  obtain ⟨a, h⟩ := check_total program ctx registered domain
  exact ⟨a, h, check_realized h (resolve_of_mem program ctx registered) placed⟩

/-- Each inventory item has at least one valid assignment at this layout,
including a positive divisor. The execution theorem cannot be vacuous. -/
theorem frame_inhabited (registered : k ∈ inventory) : ∃ xs, Domain k xs ∧ Placed k xs := by
  obtain ⟨w, op⟩ := k
  have z : (0 : Felt).val < w.bound := by cases w <;> decide
  have one : (1 : Felt).val < w.bound := by cases w <;> decide
  let p := LocalWitness.pointer
  cases op with
  | add => exact ⟨[[p], [0], [0]], .add z z, fun _ => rfl⟩
  | sub => exact ⟨[[p], [0], [0]], .sub z z, fun _ => rfl⟩
  | eq => exact ⟨[[0], [0]], .eq z z, by intro h; cases h⟩
  | zero => exact ⟨[[0]], .zero z, by intro h; cases h⟩
  | mul =>
    have small : w ≠ .u128 := by
      rintro rfl
      exact (by decide : Primitive.mk .u128 .mul ∉ inventory) registered
    exact ⟨[[0], [0]], .mul small z z, by intro h; cases h⟩
  | div => exact ⟨[[p], [0], [1]], .div z one (by decide), fun _ => rfl⟩
  | sqrt => exact ⟨[[p], [0]], .sqrt z, fun _ => rfl⟩
  | toField => exact ⟨[[0]], .toField z, by intro h; cases h⟩
  | fromField => exact ⟨[[p], [0]], .fromField, fun _ => rfl⟩

/-- Source naturals at the declared width survive encoding without aliasing.
The same answer passes declaration resolution and has a concrete VM run. -/
theorem equality_natural (program : V1.Sierra) (ctx : V1.ImplCtx)
    {w : Width} {x y : Nat} (hx : x < w.bound) (hy : y < w.bound) :
    let k : Primitive := ⟨w, .eq⟩
    let values := [[Felt.ofNat' x], [Felt.ofNat' y]]
    let answer : Answer := ⟨if equalNat x y then 1 else 0, []⟩
    check version program ⟨k.name, []⟩ ctx values answer = true ∧ Realized k values answer := by
  have mem : Primitive.mk w .eq ∈ inventory := by cases w <;> decide
  have resolved := resolve_of_mem program ctx mem
  have ex := read_nat hx w.fits
  have ey := read_nat hy w.fits
  refine ⟨?_, ?_⟩
  · unfold check
    rw [decide_eq_true_iff]
    simp [expected, resolved, predict, evaluate, ex, ey, hx, hy, equal]
  · refine realize ?_ (equality_constructed _ _)
    simp [predict, evaluate, ex, ey, hx, hy, equal]

end HairyCairoChecker.Math.Unsigned
