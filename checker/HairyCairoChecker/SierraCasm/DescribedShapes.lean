import HairyCairoChecker.SierraCasm.AutomaticSafe

/-! # The words of the generated goals

`DescribedGoals` is generated from the shared operation descriptions. This file is
written by hand and says what its statements mean. A goal has the form
`Meets g name sizes values s`: every implementation that the registry can choose for
`name` admits operands of the described shapes, and each permitted outcome has the
described shapes of its branch.

The implementation comes from `families`, the table of the checker, and its meaning is
`Impl.sem`. So a description cannot influence what an operation means. The amounts that
only the metadata or the code know (gas, slots, jump tables) are arbitrary here.
Families whose implementation depends on a type's range have no meaning here
(`Chosen` is false), and a rule about them would say nothing. That is why every proof
also needs `Applies`.
-/

namespace HairyCairoChecker.V1.Described

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe

/-! ## Shapes -/

/-- An unsigned integer below `2 ^ bits`. -/
abbrev uint (bits : Nat) : Shape := .ty (scalar (.word bits))

/-- A signed integer of this width. -/
abbrev int (bits : Nat) : Shape := .ty (scalar (.signed bits))

/-- `felt252`. -/
abbrev felt : Shape := .ty (scalar .field)

/-- The range-check pointer. -/
abbrev rc : Shape := .ty (scalar .rc)

/-- The gas counter, within the bound of its activation. -/
abbrev gas : Shape := .gas 0

/-- A builtin or system pointer. -/
abbrev pointer (k : HandleKind) : Shape := .ty (scalar (.handle k))

/-- A contract address, a class hash or a storage address. -/
abbrev address (k : AddressKind) : Shape := .ty (scalar (.address k))

/-- The witness of one 128-bit multiplication, with its equation. -/
abbrev product (id : Nat) : Shape := .ty (.product id)

/-- `BoundedInt<lo, hi>` for a nonnegative or a one-point range. A range that no cell
domain covers has no value here, so an operand of that type makes a goal say nothing.
The generator only writes ranges from zero and the constants zero and one. -/
def bounded (lo hi : Int) : Shape :=
  if h : 0 < lo ∧ lo ≤ hi ∧ hi < PRIME then .ty (scalar (.positive lo hi h false))
  else if h : lo = 0 ∧ 0 < hi.toNat ∧ hi.toNat < 2 ^ 128 then
    .ty (scalar (.carry hi.toNat h.2))
  else if h : Nonpositive lo hi false then .ty (scalar (.nonpositive lo hi false h))
  else .none

/-- The cells of members that all have independent cells. -/
def cellsOf : List Shape → Option (List TypedFlow.Cell)
  | [] => some []
  | .ty (.mk _ cs) :: ss => (cellsOf ss).map (cs ++ ·)
  | _ => none

/-- A struct of this nominal type. -/
def record (id : Nat) (ss : List Shape) : Shape :=
  match cellsOf ss with
  | some cs => .ty (.mk (some id) cs)
  | none => row ss

/-- An enum with these payloads. -/
abbrev oneOf (ss : List Shape) : Shape := AutomaticSafe.oneOf ss

/-- An enum of this nominal type. Two empty variants are one selector bit. -/
def choice (id : Nat) (ss : List Shape) : Shape :=
  if ss.length = 2 ∧ ss.all (·.size == 0) then .ty (.mk (some id) [.bit]) else oneOf ss

/-- `NonZero` of a type. Where no cell domain excludes zero, the claim is the one about
the inner type, which is weaker for a result and stronger for an operand. -/
def nonzero : Shape → Shape
  | .ty (.mk none [.field]) => .ty (scalar .nonzero)
  | .ty (.mk none [.word bits]) =>
    if h : 0 < bits then .ty (scalar (.divisor bits h)) else .ty (scalar (.word bits))
  | .ty (.mk none [.carry hi h]) => .ty (scalar (.nonzeroCarry hi h))
  | .ty (.mk (some id) [.word 128, .word 128]) => .ty (.divisor256 id)
  | s => s

/-! ## Statements -/

/-- Operand shapes, and the result shapes of each branch. -/
structure Signature where
  /-- Operand shapes. -/
  inputs : List Shape
  /-- Result shapes on each branch. -/
  outputs : List (List Shape)
  deriving DecidableEq

/-- How much of a signature a proof covers. -/
inductive Grade where
  /-- The shapes as described. -/
  | typed
  /-- Operands as described. Of each result, only its number of cells. -/
  | sized
  deriving DecidableEq, Repr

/-- Only the number of cells. -/
def count (s : Shape) : Shape := .cells s.size

/-- The part of the signature that a grade speaks about. -/
def Signature.at (s : Signature) : Grade → Signature
  | .typed => s
  | .sized => ⟨s.inputs, s.outputs.map (·.map count)⟩

/-- Operands of these shapes are admitted in every heap, and each permitted outcome has
the shapes of its branch. This is the obligation of `Safe.SRule`. -/
def Signature.Holds (s : Signature) (sem : ExecSem) : Prop :=
  ∀ n, n < limit → ∀ vs H, All n s.inputs vs → (sem H).pre vs ∧
    ∀ b ys, (sem H).rel b vs ys → ∃ ts, s.outputs[b]? = some ts ∧ All n ts ys

/-- A proved signature is a rule of the safe typing checker. -/
def Signature.Holds.rule {s : Signature} {sem : ExecSem} (h : s.Holds sem) : SRule sem :=
  ⟨s.inputs, s.outputs, h⟩

/-- The implementations that a family can choose for a declaration. `sizes` are the sizes of
its type arguments, or of the members or variants of the one the operation takes apart.
`values` are its integer arguments. This repeats `Sierra.implFor` without the program. -/
def Chosen (name : String) : Family → List Nat → List Int → Impl → Prop
  | .fixed i, _, _, j | .noArgs i, _, _, j => j = i
  | .smallAdd L, _, _, j => j = .smallAdd L
  | .sub L, _, _, j => j = .sub L
  | .feltConst, _, [v], j => j = .const v
  | .branchAlign, _, _, j => ∃ k, j = .branchAlign k
  | .finalizeLocals, _, _, j => ∃ k, j = .finalizeLocals k
  | .enumInit, sizes, [v], j => ∃ size, sizes.length ≤ 127 ∧ 0 ≤ v ∧ sizes[v.toNat]? = some size ∧
    j = .enumInit (if sizes.length ≤ 2 then v else longSelector sizes.length v.toNat)
      (sizes.foldl max 0 - size)
  | .enumMatch, [], _, j => name = "enum_match" ∧ j = .enumMatchZero
  | .enumMatch, [a], _, j => j = .enumMatchOne a
  | .enumMatch, [a, b], _, j => j = .enumMatch (max a b) a b
  | .enumMatch, sizes, _, j => sizes.length ≤ 127 ∧ ∃ t, j = .enumMatchN (sizes.foldl max 0) sizes t
  | .enumMatchV2, sizes, _, j => sizes.length < 2 ^ 30 ∧ ∃ t, j = .enumV2 false sizes t
  | .boxedEnum, sizes, _, j => 0 < sizes.length ∧ sizes.length ≤ 127 ∧ ∃ t, j = .boxedEnum sizes t
  | .indexEnum, sizes, _, j =>
    0 < sizes.length ∧ sizes.length ≤ 127 ∧ (∀ n ∈ sizes, n = 0) ∧ j = .indexEnum sizes.length
  | .structDeconstruct false, sizes, _, j => j = .structDeconstruct sizes
  | .structDeconstruct true, sizes, _, j => j = .boxedStruct sizes
  | .allocLocal, n :: _, _, j => ∃ slot, j = .allocLocal slot n
  | .withdrawGas, _, _, j => ∃ k, j = .withdrawGas k ∨ ∃ d counts, j = .pricedWithdrawal d k counts
  | .redepositGas, _, _, j => ∃ k, j = .redepositGas k ∨ ∃ d counts, j = .pricedRefund false d k counts
  | .unspentGas, _, _, j => ∃ k, j = .unspentGas k ∨ ∃ d counts, j = .pricedRefund true d k counts
  | .withdrawGasAll, _, _, j => ∃ k counts, j = .withdrawGasAll k counts
  | .getBuiltinCosts, _, _, j => ∃ d, j = .getBuiltinCosts d
  | .elemSize f, n :: _, _, j => j = f n
  | .positiveSize f, [n], _, j => 0 < n ∧ n < PRIME ∧ j = f n
  | .unitElem i, n :: _, _, j => n = 1 ∧ j = i
  | .localBox, n :: _, _, j => 0 < n ∧ ∃ d, j = .localBox d n
  | .staticBox, _, _, j => ∃ d skip cs, j = .staticBox d skip cs
  | .qmConst, _, [a, b, c, d], j => (∀ v ∈ [a, b, c, d], 0 ≤ v ∧ v < 2 ^ 31 - 1) ∧
    j = .const (a + 2 ^ 36 * (b + 2 ^ 36 * (c + 2 ^ 36 * d)))
  | .feltOpConst op, _, [v], j => (op = .div → Felt.ofInt v ≠ 0) ∧ j = .feltOpConst op v
  | .verifyU32, _, [lo, hi], j => lo = 0 ∧ hi = 2 ^ 32 - 1 ∧ j = .verifyU32
  | .signedOverflow minus half, _, _, j => ∃ high, j = .signedOverflow minus half high
  | .traceFlag, _, [v], j => j = .diagnostic (.trace v)
  | .cheatcodeSelector, _, [v], j => j = .cheatcode v
  | .limbCount strict, _, [n], j => (if strict then 1 else 2) ≤ n ∧ n ≤ 4 ∧
    j = if strict then .u96All n.toNat else .u96Peel n.toNat
  | .circuit, _, _, j => match name with
    | "init_circuit_data" => ∃ l, j = .circuitInit l
    | "add_circuit_input" => j = .circuitInput
    | "eval_circuit" => ∃ l, j = .circuitEval l
    | "get_circuit_descriptor" => ∃ d l, j = .circuitDesc d l
    | "get_circuit_output" => ∃ offset, j = .circuitOutput offset
    | _ => False
  | _, _, _, _ => False

/-- An implementation that the registry can choose for the operation at these arguments. -/
def Meaning (name : String) (sizes : List Nat) (values : List Int) (i : Impl) : Prop :=
  ∃ f, families.lookup name = some f ∧ Chosen name f sizes values i

/-- The operation has a meaning at these arguments. -/
def Means (name : String) (sizes : List Nat) (values : List Int) : Prop :=
  ∃ i, Meaning name sizes values i

/-- Every meaning of the operation keeps to this part of the signature. -/
def Meets (g : Grade) (name : String) (sizes : List Nat) (values : List Int) (s : Signature) : Prop :=
  ∀ i, Meaning name sizes values i → (s.at g).Holds i.sem

end HairyCairoChecker.V1.Described
