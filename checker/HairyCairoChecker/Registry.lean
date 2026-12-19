import HairyCairoSpec.Opt.WideLower
import HairyCairoSpec.Refine.Libfuncs.Felt252
import HairyCairoSpec.Refine.Libfuncs.Mem
import HairyCairoSpec.Refine.Libfuncs.Control
import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Libfuncs.Enum
import HairyCairoSpec.Refine.Libfuncs.Locals
import HairyCairoSpec.Refine.Libfuncs.Gas
import HairyCairoSpec.Refine.Libfuncs.Array
import HairyCairoSpec.Refine.Libfuncs.Divmod
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Narrow
import HairyCairoSpec.Refine.Libfuncs.Bounded
import HairyCairoSpec.Refine.Libfuncs.Box
import HairyCairoSpec.Refine.Libfuncs.ArrayRead
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Refine.Libfuncs.Signed
import HairyCairoSpec.Refine.Libfuncs.Boolean
import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Refine.Libfuncs.Divmod128
import HairyCairoSpec.Refine.Libfuncs.ConstantDiv
import HairyCairoSpec.Refine.Libfuncs.FromFelt
import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Refine.Libfuncs.System
import HairyCairoSpec.Refine.Libfuncs.Guarantee
import HairyCairoSpec.Refine.Libfuncs.Index
import HairyCairoSpec.Refine.Libfuncs.Tuples
import HairyCairoSpec.Refine.Libfuncs.Overflow
import HairyCairoSpec.Refine.Libfuncs.Prices
import HairyCairoSpec.Refine.Runner
import HairyCairoSpec.Refine.Libfuncs.Runner
import HairyCairoSpec.Refine.Libfuncs.Static
import HairyCairoSpec.Refine.Libfuncs.Double
import HairyCairoSpec.Refine.Libfuncs.Storage
import HairyCairoSpec.Refine.Libfuncs.BoxedEnum
import HairyCairoSpec.Refine.Libfuncs.EnumV2
import HairyCairoSpec.Refine.Libfuncs.ByteReverse
import HairyCairoSpec.Refine.Libfuncs.DoubleRoot
import HairyCairoSpec.Refine.Libfuncs.Words
import HairyCairoSpec.Refine.Libfuncs.DoubleDiv
import HairyCairoSpec.Refine.Libfuncs.QuadDiv
import HairyCairoSpec.Refine.Libfuncs.Dictionary
import HairyCairoSpec.Refine.Libfuncs.FieldCast
import HairyCairoSpec.Refine.Libfuncs.Diagnostic
import HairyCairoSpec.Refine.Libfuncs.Cheatcode
import HairyCairoSpec.Refine.Libfuncs.Curve
import HairyCairoSpec.Refine.Libfuncs.Secant
import HairyCairoSpec.Refine.Libfuncs.CurveRoot
import HairyCairoSpec.Refine.Libfuncs.Limbs
import HairyCairoSpec.Refine.Libfuncs.CompareAll
import HairyCairoSpec.Refine.Libfuncs.Circuit
import HairyCairoSpec.Refine.Libfuncs.Modulus
import HairyCairoSpec.Refine.Libfuncs.Evaluate
import HairyCairoSpec.Refine.Libfuncs.Failure
import HairyCairoSpec.Refine.Libfuncs.ModInverse
import HairyCairoSpec.Refine.Libfuncs.Packed
import HairyCairoSpec.Refine.Libfuncs.Blake
import HairyCairoSpec.Refine.Libfuncs.Stride
import HairyCairoSpec.Refine.Libfuncs.Squash

/-! # Registry of certified libfunc implementations

Every implementation the `sierra-casm` checker can certify, with the Lean definition that builds
its code and output references and the Sierra relation it implements. `Impl.build_sound` is the
whole contract: whatever `build` returns implements `sem` for every memory, so whatever values
the hints inside the code write, the results satisfy the Sierra relation. A deterministic relation also pins the outputs across
memories (`HairyCairoSpec.Refine.hintsConstrained`).
The checker runs `build` and compares the result with the program byte for byte; it never trusts
code it did not build.

That theorem treats the VM consequences of a hint as arbitrary memory writes. Which hints the code
carries is a separate, executable fact: `Impl.hints` is upstream's hint list for the instance, and
the checker requires the program's hints inside a certified statement to be exactly these
(OBL-GLUE-HINT). For SystemCall, the VM proof covers the request and response record.
The report identifies these records separately. Relating them to a handler is conditional on
an explicit, external SystemCall.Contract (ADR 0018). No arbitrary effectful hint is admitted.
-/

namespace HairyCairoChecker

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- A specialised libfunc implementation. -/
inductive Impl where
  /-- `felt252_add`, `felt252_sub`, `felt252_mul`. -/
  | feltBinOp (op : CellOp)
  /-- `felt252_const<c>` and single-cell `const_as_immediate`. -/
  | const (c : Int)
  /-- `rename<T>`. -/
  | rename
  /-- `dup<T>`. -/
  | dup
  /-- `drop<T>`. -/
  | drop
  /-- `store_temp<T>`. -/
  | storeTemp
  /-- `jump`. -/
  | jump
  /-- `branch_align`, `ap += k`. -/
  | branchAlign (k : Nat)
  /-- `felt252_is_zero`. -/
  | feltIsZero
  /-- `u128_overflowing_add`. -/
  | u128Add
  /-- `u8/u16/u32/u64_overflowing_add` with limit `L`. -/
  | smallAdd (L : Nat)
  /-- `uN_overflowing_sub` with limit `L`. -/
  | sub (L : Nat)
  /-- `uN_eq`. -/
  | eq
  /-- `enum_init` for an enum with at most two variants. -/
  | enumInit (selector : Int) (padding : Nat)
  /-- `enum_match` for a two-variant enum. -/
  | enumMatch (innerLen size₀ size₁ : Nat)
  /-- Empty legacy match under the constructor validity premise. -/
  | enumMatchZero
  /-- Single-variant match. Only the selector is removed. -/
  | enumMatchOne (size : Nat)
  /-- `build_identity`: `upcast`, every `ToFelt252`, `unwrap_non_zero`, `disable_ap_tracking`, … -/
  | passthrough
  /-- `revoke_ap_tracking`: no code; references based on `ap` are forgotten after it. -/
  | revokeAp
  /-- `struct_construct`. -/
  | structConstruct
  /-- `struct_deconstruct` and `struct_snapshot_deconstruct` with these member sizes. -/
  | structDeconstruct (sizes : List Nat)
  /-- `alloc_local` of a type of `n` cells at frame slot `slot`. -/
  | allocLocal (slot n : Nat)
  /-- `store_local`. -/
  | storeLocal
  /-- `finalize_locals`, `ap += k`. -/
  | finalizeLocals (k : Nat)
  /-- `redeposit_gas` refunding `k` (no cost-table fetch). -/
  | redepositGas (k : Nat)
  /-- `withdraw_gas` charging `k` (no cost-table fetch). -/
  | withdrawGas (k : Nat)
  /-- `array_new<T>`. -/
  | arrayNew
  /-- `uN_safe_divmod` with `limit = 2^N`, `N ≤ 64` (`KnownSmallRhs`). -/
  | divmod (L : Nat)
  /-- `array_append<T>`. -/
  | arrayAppend
  /-- `felt252_div`. -/
  | feltDiv
  /-- `uN_wide_mul` with `limit = 2^N`, `N ≤ 64`. -/
  | wideMul (L : Nat)
  /-- `downcast` from `[0, F)` to `[0, T)`, one upper-side check (`T < F`, or the same type). -/
  | downcast (F T : Nat)
  /-- Narrow the upper endpoint while retaining a common positive lower bound. -/
  | positiveCast (lo F T : Nat)
  /-- `bounded_int_trim_min` / `bounded_int_trim_max` with trimmed value `t`. -/
  | trim (t : Int)
  /-- `enum_match` for an enum with more than two variants (`build_enum_match_long`); `tbl` is
  the jump table's offsets as the code holds them (checked against the code and the targets). -/
  | enumMatchN (innerLen : Nat) (sizes : List Nat) (tbl : List Int)
  /-- `const_as_immediate<C>` for a constant of several cells. -/
  | constCells (cs : List Int)
  /-- `unbox<T>` for `T` of `n` cells: reads the heap. -/
  | unbox (n : Nat)
  /-- `array_pop_front<T>` (`consume`) / `array_snapshot_pop_front<T>`, `T` of `n` cells. -/
  | arrayPopFront (n : Nat) (consume : Bool)
  /-- `array_len<T>` for a positive element width. -/
  | arrayLen (n : Nat)
  /-- Binary operation with a fixed right operand. -/
  | feltOpConst (op : CellOp) (k : Int)
  /-- The counter and the counter plus the unspent constant amount. -/
  | unspentGas (k : Nat)
  /-- Index an array and return a box, range-checking the comparison. -/
  | arrayGet (n : Nat)
  /-- Take a checked slice of an array. -/
  | arraySlice (n : Nat)
  /-- A boxed tuple determines its span. -/
  | spanFromTuple (n : Nat)
  /-- Check the span length before returning its first address. -/
  | tupleFromSpan (n : Nat)
  /-- Check nonemptiness and return the box at the new end. -/
  | arrayPopBack (n : Nat)
  /-- Compare signed or unsigned endpoints less than 2^128 apart and return the ordered or empty range. -/
  | intRangeTryNew
  /-- Terminate at equal endpoints or advance the head by one. -/
  | intRangePop
  /-- Reserve gas if the gas counter covers the request. -/
  | gasReserveCreate
  /-- Preserve x and negate y modulo the field prime. -/
  | ecNeg
  /-- Check the point at infinity, assuming every finite point has nonzero y. -/
  | ecIsZero
  /-- Prove the unary truth table. -/
  | boolNot
  /-- No VM run can satisfy the assertion and reach an exit. -/
  | unsafePanic
  /-- Two-input Boolean operation. -/
  | boolBinary (op : BoolOp)
  /-- Signed difference with width L. -/
  | intDiff (L : Nat)
  /-- Product of two signed integers. -/
  | intWideMul
  /-- Box of n cells with its full payload in the heap. -/
  | intoBox (n : Nat)
  /-- One input/output record in a builtin segment. -/
  | builtin (op : Builtin)
  /-- Single-cell integer square root. -/
  | uintSqrt
  /-- Range-check a 32-bit guarantee. -/
  | verifyU32
  /-- Bounded nonnegative division with a small divisor. -/
  | boundedDiv (N : Nat) (D : Nat)
  /-- Three checks using a typed singleton nonzero divisor and a biased residual. -/
  | constantDiv (N : Nat) (d : Nat)
  /-- The fourth check bounds either the quotient or a hint-selected factor. -/
  | wideDiv (N D : Nat) (split : Bool) (limit : Nat)
  /-- 128-bit division with four range checks. -/
  | uint128Divmod
  /-- An exact one- or two-limb decomposition of a field element. -/
  | uint128sFromFelt
  /-- Test whether a field element is below len. -/
  | wideInterval (len : Nat)
  /-- Narrow a field element to a signed or unsigned integer. -/
  | narrowInterval (shift : Nat) (len : Nat)
  /-- Starknet System request and response layout. Handler effects stay external. -/
  | syscallFrame (op : SystemCall)
  /-- Verify a complete 128-by-128 product. -/
  | verifyMul
  /-- Off-chain product verification with a six-cell RC advance. -/
  | compactMul
  /-- Two limbs tied to a token checked by the following statement. -/
  | mulWitness
  /-- Encode an index into an enum of empty variants. -/
  | indexEnum (n : Nat)
  /-- Split a bounded integer at a signed boundary. -/
  | constrainInt (bound : Int)
  /-- Signed to unsigned when only a lower test is needed. -/
  | downcastNonnegative (limit : Int)
  /-- Field pointers into a boxed structure. -/
  | boxedStruct (sizes : List Nat)
  /-- Pop an n-cell tuple at either end of an array. -/
  | multiPop (back : Bool) (n : Nat)
  /-- Signed overflow with the two external jumps at offsets 8 and 13. -/
  | signedOverflow (minus : Bool) (half : Int) (high : Int)
  /-- Narrow a signed integer, checking both endpoints. -/
  | downcastBoth (lo : Int) (hi : Int)
  /-- Withdrawal using the input price table and verifier counts. -/
  | withdrawGasAll (k : Nat) (counts : List Nat)
  /-- Return the price pointer from the word after the runtime RET. -/
  | getBuiltinCosts (delta : Nat)
  /-- Compute the charge from the runtime price pointer and branch on affordability. -/
  | pricedWithdrawal (delta : Nat) (k : Nat) (counts : List Nat)
  /-- Return an increased counter from the runtime table, optionally with the original counter. -/
  | pricedRefund (query : Bool) (delta : Nat) (k : Nat) (counts : List Nat)
  /-- Point at consecutive local cells through the frame saved by CALL. -/
  | localBox (delta : Nat) (n : Nat)
  /-- Point at the declared constant in its segment. -/
  | staticBox (delta : Nat) (skip : Nat) (cells : List Int)
  /-- Read the high limb only when the low limb is zero. -/
  | doubleIsZero
  /-- Reduce to the Starknet storage base range by two checked splits. -/
  | storageBase
  /-- Dispatch on the selector word in the box. -/
  | boxedEnum (sizes : List Nat) (table : List Int)
  /-- Sierra 1.10 selector checks with outgoing relocation words. -/
  | enumV2 (boxed : Bool) (sizes : List Nat) (words : Array Int)
  /-- Four consecutive Bitwise records and a final field multiplication. -/
  | byteReverse
  /-- Floor square root of a pair of 128-bit limbs. -/
  | doubleRoot
  /-- Split one 128-bit cell into four bounded-int guarantees. -/
  | wordWitness
  /-- Unsigned 256-bit division with one multiplication guarantee. -/
  | doubleDiv
  /-- Unsigned 512-bit division with five multiplication guarantees. -/
  | quadDiv
  /-- Three-field segment-arena transition and indexed start address. -/
  | dictNew
  /-- Key, previous value and next dictionary entry pointer. -/
  | dictGet
  /-- Final value immediately before the dictionary entry pointer. -/
  | dictFinalize
  /-- Downcast from the entire field to a short signed or unsigned interval. -/
  | fieldDowncast (lo : Int) (hi : Int)
  /-- Exact trace flag or print buffer, with host output external. -/
  | diagnostic (op : Sierra.Diagnostic.Op)
  /-- Starknet test host request and two returned buffer pointers. -/
  | cheatcode (selector : Int)
  /-- Check both affine coordinates and select the matching branch. -/
  | ecTryNew
  /-- Initial affine point and the same two coordinates in the offset box. -/
  | ecInit
  /-- The exact five inputs and two outputs of an EC-op record. -/
  | ecAddMul
  /-- Secant addition with a checked nonzero denominator. -/
  | ecAdd
  /-- Subtract the stored initial point, including the equality case. -/
  | ecFinalize
  /-- Prove the canonical lower-half root or the absence of a point. -/
  | ecFromX
  /-- Constrain one limb and advance the RangeCheck96 pointer. -/
  | u96Verify
  /-- Return the final v1 difference as a range obligation. -/
  | u96Single
  /-- Return a smaller pair or a single range obligation. -/
  | u96Peel (n : Nat)
  /-- Record the first nonzero difference, refusing equality. -/
  | u96All (n : Nat)
  /-- Check whether the modulus exceeds one. -/
  | circuitModulus
  /-- Reserve the exact number of cells for the declared graph. -/
  | circuitInit (l : Circuit.Layout)
  /-- Write four cells and test the exact input end. -/
  | circuitInput
  /-- Recover the serialized circuit descriptor from the loaded bytecode. -/
  | circuitDesc (delta : Nat) (l : Circuit.Layout)
  /-- Load the selected output limbs and the corresponding comparison token. -/
  | circuitOutput (offset : Nat)
  /-- Constrain the evaluation records, actual count and both branches. -/
  | circuitEval (l : Circuit.Layout)
  /-- Check the failed gate, zero product and nonzero nullifier token. -/
  | circuitFailure
  /-- Unsigned 256-bit modular inversion with two product verification paths. -/
  | inverse
  /-- Packed M31 or QM31 arithmetic over reduced coefficients. -/
  | qmBinary (scalar : Bool) (op : Qm.Op)
  /-- Pack four M31 coefficients at 36-bit intervals. -/
  | qmPack
  /-- Recover four reduced M31 coefficients from a packed element. -/
  | qmUnpack
  /-- Ten BLAKE2s compression rounds with the opcode-specific final mask. -/
  | blake (last : Bool)
  /-- Inlined dictionary squash with data-dependent AP and step counts. -/
  | dictSquash
  deriving Repr, DecidableEq

/-- The Sierra relation an implementation refines, at a heap (`HeapSem`); including boxes and builtin records. -/
def Impl.sem : Impl → ExecSem
  | .feltBinOp op => fun _ => felt252BinOp op.fn
  | .const c => fun _ => felt252Const c
  | .rename => fun _ => identity
  | .dup => fun _ => duplicate
  | .drop => fun _ => dropValue
  | .storeTemp => fun _ => identity
  | .jump => fun _ => nothing
  | .branchAlign _ => fun _ => nothing
  | .feltIsZero => fun _ => felt252IsZero
  | .u128Add => fun _ => uintOverflowingAdd (2 ^ 128)
  | .smallAdd L => fun _ => uintOverflowingAdd L
  | .sub L => fun _ => uintOverflowingSub L
  | .eq => fun _ => uintEq
  | .enumInit sel pad => fun _ => Sierra.enumInit sel pad
  | .enumMatch n s₀ s₁ => fun _ => enumMatch2 n s₀ s₁
  | .enumMatchZero => fun _ => Sierra.enumMatchN 0 []
  | .enumMatchOne n => fun _ => Sierra.enumMatchOne n
  | .passthrough => fun _ => Sierra.passthrough
  | .revokeAp => fun _ => Sierra.passthrough
  | .structConstruct => fun _ => Sierra.structConstruct
  | .structDeconstruct sizes => fun _ => Sierra.structDeconstruct sizes
  | .allocLocal _ n => fun _ => Sierra.allocLocal n
  | .storeLocal => fun _ => Sierra.storeLocal
  | .finalizeLocals _ => fun _ => nothing
  | .redepositGas k => fun _ => Sierra.redepositGas k
  | .withdrawGas k => fun _ => Sierra.withdrawGas k
  | .arrayNew => fun _ => Sierra.arrayNew
  | .divmod L => fun _ => uintSafeDivmod L
  | .arrayAppend => fun _ => Sierra.arrayAppend
  | .feltDiv => fun _ => felt252Div
  | .wideMul L => fun _ => uintWideMul L
  | .downcast F T => fun _ => Sierra.downcast F T
  | .positiveCast lo F T => fun _ => Sierra.positiveCast lo F T
  | .trim t => fun _ => boundedTrim t
  | .enumMatchN n sizes _ => fun _ => Sierra.enumMatchN n sizes
  | .constCells cs => fun _ => Sierra.constCells cs
  | .unbox n => (Sierra.unbox n).atRun
  | .arrayPopFront n consume => fun _ => Sierra.arrayPopFront n consume
  | .arrayLen n => fun _ => Sierra.arrayLength n
  | .dictSquash => Sierra.dictSquash.atRun
  | .blake last => (Sierra.Blake2s.update last).atRun
  | .qmUnpack => fun _ => Sierra.Qm.unpack
  | .qmPack => fun _ => Sierra.Qm.pack
  | .qmBinary scalar op => fun _ => Sierra.Qm.binary scalar op
  | .inverse => fun _ => Sierra.inverseWitness
  | .circuitFailure => Sierra.Circuit.failure.atRun
  | .circuitEval l => (Sierra.Circuit.evaluate l).atRun
  | .circuitOutput offset => (Sierra.Circuit.output offset).atRun
  | .circuitDesc _ l => (Sierra.Circuit.descriptor l).atRun
  | .circuitInput => (Sierra.Circuit.input).atRun
  | .circuitInit l => fun _ => Sierra.Circuit.init l
  | .circuitModulus => fun _ => Sierra.Circuit.modulus
  | .u96All n => (Sierra.Circuit.compareAll n).atRun
  | .u96Peel n => fun _ => Sierra.Circuit.peel n
  | .u96Single => fun _ => Sierra.Circuit.single
  | .u96Verify => (Sierra.Circuit.verify).atRun
  | .ecFromX => fun _ => Sierra.Curve.fromX
  | .ecFinalize => Sierra.Curve.finalize.atRun
  | .ecAdd => fun _ => Sierra.Curve.add
  | .ecAddMul => Sierra.Curve.addMul.atRun
  | .ecInit => Sierra.Curve.init.atRun
  | .ecTryNew => fun _ => Sierra.Curve.tryNew
  | .diagnostic op => fun _ => Sierra.Diagnostic.meaning op
  | .cheatcode selector => (Sierra.Cheatcode.meaning selector).atRun
  | .fieldDowncast lo hi => fun _ => Sierra.fieldDowncast lo hi
  | .dictFinalize => Sierra.dictFinalize.atRun
  | .dictGet => Sierra.dictGet.atRun
  | .dictNew => Sierra.dictNew.atRun
  | .quadDiv => fun _ => Sierra.quadDivWitness
  | .doubleDiv => fun _ => Sierra.doubleDivWitness
  | .wordWitness => fun _ => Sierra.wordWitness
  | .doubleRoot => fun _ => Sierra.doubleRoot
  | .byteReverse => Sierra.byteReverse.atRun
  | .boxedEnum sizes _ => (Sierra.boxedEnum sizes).atRun
  | .enumV2 boxed sizes _ => (Sierra.enumMatchV2 boxed sizes).atRun
  | .storageBase => fun _ => Sierra.storageBase
  | .doubleIsZero => fun _ => Sierra.doubleIsZero
  | .staticBox _ _ cells => (Sierra.constBox cells).atRun
  | .localBox _ n => (Sierra.intoBox n).atRun
  | .pricedRefund query _ k counts => Sierra.pricedRefund query k counts
  | .pricedWithdrawal _ k counts => Sierra.pricedWithdrawal k counts
  | .getBuiltinCosts _ => Sierra.getBuiltinCosts
  | .withdrawGasAll k counts => (Sierra.withdrawGasAll k counts).atRun
  | .downcastBoth lo hi => fun _ => Sierra.downcastBoth lo hi
  | .signedOverflow minus half _ => fun _ => Sierra.signedOverflow minus half
  | .multiPop back n => fun _ => Sierra.multiPop back n
  | .boxedStruct sizes => fun _ => Sierra.boxedStruct sizes
  | .downcastNonnegative limit => fun _ => Sierra.downcastNonnegative limit
  | .constrainInt bound => fun _ => Sierra.constrainInt bound
  | .indexEnum n => fun _ => Sierra.indexEnum n
  | .mulWitness => fun _ => Sierra.mulWitness
  | .verifyMul => fun _ => Sierra.verifyMul
  | .compactMul => fun _ => compactVerifyMulSem true
  | .syscallFrame op => (Sierra.syscallFrame op).atRun
  | .narrowInterval shift len => fun _ => Sierra.intoInterval shift len (narrowUses len) 3
  | .wideInterval len => fun _ => Sierra.intoInterval 0 len 3 3
  | .uint128sFromFelt => fun _ => Sierra.uint128sFromFelt
  | .uint128Divmod => fun _ => Sierra.uint128Divmod
  | .boundedDiv N D => fun _ => rangedDivmod N D
  | .constantDiv N d => fun _ => constantDivmod N d
  | .wideDiv N D _ _ => fun _ => fourCheckDivmod N D
  | .verifyU32 => fun _ => Sierra.verifyU32
  | .uintSqrt => fun _ => Sierra.uintSqrt
  | .builtin op => (Sierra.builtin op).atRun
  | .intoBox n => (Sierra.intoBox n).atRun
  | .intWideMul => fun _ => Sierra.intWideMul
  | .intDiff L => fun _ => Sierra.intDiff L
  | .boolBinary op => fun _ => Sierra.boolBinary op
  | .unsafePanic => fun _ => Sierra.unsafePanic
  | .boolNot => fun _ => Sierra.boolNot
  | .ecIsZero => fun _ => Sierra.ecIsZero
  | .ecNeg => fun _ => Sierra.ecNeg
  | .gasReserveCreate => fun _ => Sierra.gasReserveCreate
  | .intRangePop => fun _ => Sierra.intRangePop
  | .intRangeTryNew => fun _ => Sierra.intRangeTryNew
  | .arrayPopBack n => fun _ => Sierra.arrayPopBack n
  | .tupleFromSpan n => fun _ => Sierra.tupleFromSpan n
  | .spanFromTuple n => fun _ => Sierra.spanFromTuple n
  | .arraySlice n => fun _ => Sierra.arraySlice n
  | .arrayGet n => fun _ => Sierra.arrayGet n
  | .unspentGas k => fun _ => Sierra.unspentGas k
  | .feltOpConst op k => fun _ => Refine.feltOpConst op k

/-- Whether the limit is one the proofs cover (`0 < L ≤ 2^128`). -/
def limitOk (L : Nat) : Bool := 0 < L && L ≤ 2 ^ 128

/-- Builds the code and output references; `T` is the offset of the jump target statement. -/
def Impl.build (i : Impl) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match i with
  | .feltBinOp op => felt252BinOpImpl op ins
  | .const c => felt252ConstImpl c ins
  | .rename => renameImpl ins
  | .dup => dupImpl ins
  | .drop => dropImpl ins
  | .storeTemp => storeTempImpl ins
  | .jump => jumpImpl T ins
  | .branchAlign k => branchAlignImpl k ins
  | .feltIsZero => felt252IsZeroImpl T ins
  | .u128Add => u128OverflowingAddImpl T ins
  | .smallAdd L => if limitOk L then smallOverflowingAddImpl L T ins else none
  | .sub L => if limitOk L then uintOverflowingSubImpl L T ins else none
  | .eq => uintEqImpl T ins
  | .enumInit sel pad => enumInitImpl sel pad ins
  | .enumMatch n s₀ s₁ => enumMatch2Impl n s₀ s₁ T ins
  | .enumMatchZero => enumMatchZeroImpl ins
  | .enumMatchOne n => enumMatchOneImpl n ins
  | .passthrough => passthroughImpl ins
  | .revokeAp => if ins = [] then passthroughImpl ins else none
  | .structConstruct => structConstructImpl ins
  | .structDeconstruct sizes => structDeconstructImpl sizes ins
  | .allocLocal slot n => allocLocalImpl slot n ins
  | .storeLocal => storeLocalImpl ins
  | .finalizeLocals k => finalizeLocalsImpl k ins
  | .redepositGas k => redepositGasImpl k ins
  | .withdrawGas k => withdrawGasImpl k T ins
  | .arrayNew => arrayNewImpl ins
  | .divmod L => if L ≤ 2 ^ 64 then uintSafeDivmodImpl ins else none
  | .arrayAppend => arrayAppendImpl ins
  | .feltDiv => felt252DivImpl ins
  | .wideMul L => if L ≤ 2 ^ 64 then uintWideMulImpl ins else none
  | .downcast F Tb => if F ≤ 2 ^ 128 ∧ Tb < 2 ^ 128 then downcastImpl Tb T ins else none
  | .positiveCast _ F Tb => if F ≤ 2 ^ 128 ∧ Tb < 2 ^ 128 then downcastImpl Tb T ins else none
  | .trim t => trimImpl t T ins
  | .enumMatchN n sizes tbl => enumMatchNImpl n sizes tbl ins
  | .constCells cs => constCellsImpl cs ins
  | .unbox n => unboxImpl n ins
  | .arrayPopFront n consume => arrayPopFrontImpl n consume T ins
  | .arrayLen n => arrayLengthImpl n ins
  | .dictSquash => dictSquashImpl ins
  | .blake last => blakeImpl last ins
  | .qmUnpack => qmUnpackImpl ins
  | .qmPack => qmPackImpl ins
  | .qmBinary _ op => qmBinaryImpl op ins
  | .inverse => inverseImpl T ins
  | .circuitFailure => circuitFailureImpl ins
  | .circuitEval l => circuitEvalImpl l T ins
  | .circuitOutput offset => circuitOutputImpl offset ins
  | .circuitDesc delta l => circuitDescImpl delta l ins
  | .circuitInput => circuitInputImpl T ins
  | .circuitInit l => circuitInitImpl l ins
  | .circuitModulus => circuitModulusImpl T ins
  | .u96All n => u96AllImpl n ins
  | .u96Peel n => u96PeelImpl n T ins
  | .u96Single => u96SingleImpl ins
  | .u96Verify => u96VerifyImpl ins
  | .ecFromX => ecFromXImpl T ins
  | .ecFinalize => ecFinalizeImpl T ins
  | .ecAdd => ecAddImpl ins
  | .ecAddMul => ecAddMulImpl ins
  | .ecInit => ecInitImpl ins
  | .ecTryNew => ecTryNewImpl T ins
  | .diagnostic op => diagnosticImpl op ins
  | .cheatcode selector => cheatcodeImpl selector ins
  | .fieldDowncast lo hi => fieldDowncastImpl lo hi T ins
  | .dictFinalize => dictFinalizeImpl ins
  | .dictGet => dictGetImpl ins
  | .dictNew => dictNewImpl ins
  | .quadDiv => quadDivImpl ins
  | .doubleDiv => doubleDivImpl ins
  | .wordWitness => wordWitnessImpl ins
  | .doubleRoot => doubleRootImpl ins
  | .byteReverse => byteReverseImpl ins
  | .boxedEnum sizes table => boxedEnumImpl sizes table T ins
  | .enumV2 boxed sizes words => enumV2Impl boxed sizes words T ins
  | .storageBase => storageBaseImpl ins
  | .doubleIsZero => doubleIsZeroImpl T ins
  | .staticBox delta skip _ => staticBoxImpl delta skip ins
  | .localBox delta n => localBoxImpl delta n ins
  | .pricedRefund query delta k counts => pricedRefundImpl query delta k counts ins
  | .pricedWithdrawal delta k counts => pricedWithdrawalImpl delta k counts T ins
  | .getBuiltinCosts delta => getBuiltinCostsImpl delta ins
  | .withdrawGasAll k counts => withdrawGasAllImpl k counts T ins
  | .downcastBoth lo hi => downcastBothImpl lo hi T ins
  | .signedOverflow minus half high => signedOverflowImpl minus half T high ins
  | .multiPop back n => multiPopImpl back n T ins
  | .boxedStruct sizes => boxedStructImpl sizes ins
  | .downcastNonnegative _ => downcastNonnegativeImpl T ins
  | .constrainInt bound => constrainIntImpl bound T ins
  | .indexEnum n => indexEnumImpl n ins
  | .mulWitness => mulWitnessImpl ins
  | .verifyMul => verifyMulImpl ins
  | .compactMul => compactVerifyMulImpl true ins
  | .syscallFrame op => syscallFrameImpl op T ins
  | .narrowInterval shift len => narrowIntervalImpl shift len T ins
  | .wideInterval len => if len < PRIME then wideIntervalImpl len T ins else none
  | .uint128sFromFelt => uint128sFromFeltImpl T ins
  | .uint128Divmod => uint128DivmodImpl ins
  | .boundedDiv _ D => if D ≤ factorLimit then uintSafeDivmodImpl ins else none
  | .constantDiv _ d => if 0 < d ∧ d < factorLimit then constantDivImpl d ins else none
  | .wideDiv _ D branch limit =>
    if D ≤ 2 ^ 128 + 1 ∧ limit ≤ factorLimit then wideDivImpl branch limit ins else none
  | .verifyU32 => verifyU32Impl ins
  | .uintSqrt => uintSqrtImpl ins
  | .builtin op => builtinImpl op ins
  | .intoBox n => intoBoxImpl n ins
  | .intWideMul => uintWideMulImpl ins
  | .intDiff L => intDiffImpl L T ins
  | .boolBinary op => boolBinaryImpl op ins
  | .unsafePanic => unsafePanicImpl ins
  | .boolNot => boolNotImpl ins
  | .ecIsZero => ecIsZeroImpl T ins
  | .ecNeg => ecNegImpl ins
  | .gasReserveCreate => gasReserveCreateImpl T ins
  | .intRangePop => intRangePopImpl T ins
  | .intRangeTryNew => intRangeTryNewImpl T ins
  | .arrayPopBack n => arrayPopBackImpl n T ins
  | .tupleFromSpan n => tupleFromSpanImpl n T ins
  | .spanFromTuple n => spanFromTupleImpl n ins
  | .arraySlice n => arraySliceImpl n T ins
  | .arrayGet n => arrayGetImpl n T ins
  | .unspentGas k => unspentGasImpl k ins
  | .feltOpConst op k => feltOpConstImpl op k ins

/-- Some statements execute a call to a RET in a constant segment
or at the end of the program. Its offset never enters the Sierra meaning. -/
def Impl.helper : Impl → Option RetSite
  | .localBox d _ => some ⟨d, .runtime⟩
  | .staticBox d skip cells => some ⟨d, .constant skip cells⟩
  | .circuitDesc d l => some ⟨d, .constant 0 l.words⟩
  | .getBuiltinCosts d | .pricedWithdrawal d _ _ | .pricedRefund _ d _ _ => some ⟨d, .runtime⟩
  | _ => none

/-- Only a recursive implementation can replace fixed deltas by
an independently proved execution trace. -/
def Impl.account : Impl → Option Accounting
  | .dictSquash => some Squash.account
  | _ => none

/-- The registry's contract: everything `build` returns implements `sem`. -/
theorem Impl.build_sound {i : Impl} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : i.build T ins = some c) : c.Certified i.account i.helper i.sem ins := by
  cases i with
  | feltBinOp op => intro _; exact (felt252BinOpImpl_sound h).heap
  | const v => intro _; exact (felt252ConstImpl_sound h).heap
  | rename => intro _; exact (renameImpl_sound h).heap
  | dup => intro _; exact (dupImpl_sound h).heap
  | drop => intro _; exact (dropImpl_sound h).heap
  | storeTemp => intro _; exact (storeTempImpl_sound h).heap
  | jump => intro _; exact (jumpImpl_sound h).heap
  | branchAlign k => intro _; exact (branchAlignImpl_sound h).heap
  | feltIsZero => intro _; exact (felt252IsZeroImpl_sound h).heap
  | u128Add => intro _; exact (u128OverflowingAddImpl_sound h).heap
  | smallAdd L =>
    intro _
    simp only [Impl.build] at h
    split at h
    · exact (smallOverflowingAddImpl_sound (by simp_all [limitOk]) h).heap
    · cases h
  | sub L =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      simp only [limitOk, Bool.and_eq_true, decide_eq_true_eq] at hL
      exact (uintOverflowingSubImpl_sound hL.1 hL.2 h).heap
    · cases h
  | eq => intro _; exact (uintEqImpl_sound h).heap
  | enumInit sel pad => intro _; exact (enumInitImpl_sound h).heap
  | enumMatch n s₀ s₁ => intro _; exact (enumMatch2Impl_sound h).heap
  | enumMatchZero => intro _; exact (enumMatchZeroImpl_sound h).2.heap
  | enumMatchOne n => intro _; exact (enumMatchOneImpl_sound h).heap
  | passthrough => intro _; exact (passthroughImpl_sound h).heap
  | revokeAp =>
    intro _
    simp only [Impl.build] at h
    split at h
    · exact (passthroughImpl_sound h).heap
    · cases h
  | structConstruct => intro _; exact (structConstructImpl_sound h).heap
  | structDeconstruct sizes => intro _; exact (structDeconstructImpl_sound h).heap
  | allocLocal slot n => intro _; exact (allocLocalImpl_sound h).heap
  | storeLocal => intro _; exact (storeLocalImpl_sound h).heap
  | finalizeLocals k => intro _; exact (finalizeLocalsImpl_sound h).heap
  | redepositGas k => intro _; exact (redepositGasImpl_sound h).heap
  | withdrawGas k => intro _; exact (withdrawGasImpl_sound h).heap
  | arrayNew => intro _; exact (arrayNewImpl_sound h).heap
  | divmod L =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      exact (uintSafeDivmodImpl_sound hL h).heap
    · cases h
  | arrayAppend => intro _; exact (arrayAppendImpl_sound h).heap
  | feltDiv => intro _; exact (felt252DivImpl_sound h).heap
  | wideMul L =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      exact (uintWideMulImpl_sound hL h).heap
    · cases h
  | downcast F Tb =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      exact (downcastImpl_sound hL.1 hL.2 h).heap
    · cases h
  | positiveCast lo F Tb =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      exact (positiveCastImpl_sound lo hL.1 hL.2 h).heap
    · cases h
  | trim t => intro _; exact (trimImpl_sound h).heap
  | enumMatchN n sizes tbl => intro _; exact (enumMatchNImpl_sound h).heap
  | constCells cs => intro _; exact (constCellsImpl_sound h).heap
  | unbox n => intro _; exact unboxImpl_sound h
  | arrayPopFront n consume => intro _; exact (arrayPopFrontImpl_sound h).heap
  | arrayLen n => intro _; exact (arrayLengthImpl_sound h).heap
  | dictSquash => exact ⟨rfl, dictSquashImpl_sound h⟩
  | blake last => intro _; exact blakeImpl_sound h
  | qmUnpack => intro _; exact (qmUnpackImpl_sound h).heap
  | qmPack => intro _; exact (qmPackImpl_sound h).heap
  | qmBinary scalar op => intro _; exact (qmBinaryImpl_sound scalar h).heap
  | inverse => intro _; exact (inverseImpl_sound h).heap
  | circuitFailure => intro _; exact circuitFailureImpl_sound h
  | circuitEval l => intro _; exact circuitEvalImpl_sound h
  | circuitOutput offset => intro _; exact circuitOutputImpl_sound h
  | circuitDesc delta l => intro _; exact circuitDescImpl_sound h
  | circuitInput => intro _; exact circuitInputImpl_sound h
  | circuitInit l => intro _; exact (circuitInitImpl_sound h).heap
  | circuitModulus => intro _; exact (circuitModulusImpl_sound h).heap
  | u96All n => intro _; exact u96AllImpl_sound h
  | u96Peel n => intro _; exact (u96PeelImpl_sound h).heap
  | u96Single => intro _; exact (u96SingleImpl_sound h).heap
  | u96Verify => intro _; exact u96VerifyImpl_sound h
  | ecFromX => intro _; exact (ecFromXImpl_sound h).heap
  | ecFinalize => intro _; exact ecFinalizeImpl_sound h
  | ecAdd => intro _; exact (ecAddImpl_sound h).heap
  | ecAddMul => intro _; exact ecAddMulImpl_sound h
  | ecInit => intro _; exact ecInitImpl_sound h
  | ecTryNew => intro _; exact (ecTryNewImpl_sound h).heap
  | diagnostic op => intro _; exact (diagnosticImpl_sound h).heap
  | cheatcode selector => intro _; exact cheatcodeImpl_sound h
  | fieldDowncast lo hi => intro _; exact (fieldDowncastImpl_sound h).heap
  | dictFinalize => intro _; exact dictFinalizeImpl_sound h
  | dictGet => intro _; exact dictGetImpl_sound h
  | dictNew => intro _; exact dictNewImpl_sound h
  | quadDiv => intro _; exact (quadDivImpl_sound h).heap
  | doubleDiv => intro _; exact (doubleDivImpl_sound h).heap
  | wordWitness => intro _; exact (wordWitnessImpl_sound h).heap
  | doubleRoot => intro _; exact (doubleRootImpl_sound h).heap
  | byteReverse => intro _; exact byteReverseImpl_sound h
  | boxedEnum sizes table => intro _; exact boxedEnumImpl_sound h
  | enumV2 boxed sizes words => intro _; exact enumV2Impl_sound h
  | storageBase => intro _; exact (storageBaseImpl_sound h).heap
  | doubleIsZero => intro _; exact (doubleIsZeroImpl_sound h).heap
  | staticBox delta skip cells => intro _; exact staticBoxImpl_sound h cells
  | localBox delta n => exact localBoxImpl_sound h
  | pricedRefund query delta k counts => exact pricedRefundImpl_sound h
  | pricedWithdrawal delta k counts => exact pricedWithdrawalImpl_sound h
  | getBuiltinCosts delta => exact getBuiltinCostsImpl_sound h
  | withdrawGasAll k counts => intro _; exact withdrawGasAllImpl_sound h
  | downcastBoth lo hi => intro _; exact (downcastBothImpl_sound h).heap
  | signedOverflow minus half high => intro _; exact (signedOverflowImpl_sound h).heap
  | multiPop back n => intro _; exact (multiPopImpl_sound h).heap
  | boxedStruct sizes => intro _; exact (boxedStructImpl_sound h).heap
  | downcastNonnegative limit => intro _; exact (downcastNonnegativeImpl_sound limit h).heap
  | constrainInt bound => intro _; exact (constrainIntImpl_sound h).heap
  | indexEnum n => intro _; exact (indexEnumImpl_sound h).heap
  | mulWitness => intro _; exact (mulWitnessImpl_sound h).heap
  | verifyMul => intro _; exact (verifyMulImpl_sound h).heap
  | compactMul => intro _; exact (compactVerifyMulImpl_sound h).heap
  | syscallFrame op => intro _; exact syscallFrameImpl_sound h
  | narrowInterval shift len => intro _; exact (narrowIntervalImpl_sound h).heap
  | wideInterval len =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i hl
      exact (wideIntervalImpl_sound hl h).heap
    · cases h
  | uint128sFromFelt => intro _; exact (uint128sFromFeltImpl_sound h).heap
  | uint128Divmod => intro _; exact (uint128DivmodImpl_sound h).heap
  | wideDiv N D branch limit =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i sizes
      exact (wideDivImpl_sound (N := N) sizes.1 sizes.2 h).heap
    · cases h
  | constantDiv N d =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i small
      exact (constantDivImpl_sound (N := N) small.2 h).heap
    · cases h
  | boundedDiv N D =>
    intro _
    simp only [Impl.build] at h
    split at h
    · rename_i small
      exact (rangedDivmodImpl_sound (N := N) small h).heap
    · cases h
  | verifyU32 => intro _; exact (verifyU32Impl_sound h).heap
  | uintSqrt => intro _; exact (uintSqrtImpl_sound h).heap
  | builtin op => intro _; exact builtinImpl_sound h
  | intoBox n => intro _; exact intoBoxImpl_sound h
  | intWideMul => intro _; exact (intWideMulImpl_sound h).heap
  | intDiff L => intro _; exact (intDiffImpl_sound h).heap
  | boolBinary op => intro _; exact (boolBinaryImpl_sound h).heap
  | unsafePanic => intro _; exact (unsafePanicImpl_sound h).heap
  | boolNot => intro _; exact (boolNotImpl_sound h).heap
  | ecIsZero => intro _; exact (ecIsZeroImpl_sound h).heap
  | ecNeg => intro _; exact (ecNegImpl_sound h).heap
  | gasReserveCreate => intro _; exact (gasReserveCreateImpl_sound h).heap
  | intRangePop => intro _; exact (intRangePopImpl_sound h).heap
  | intRangeTryNew => intro _; exact (intRangeTryNewImpl_sound h).heap
  | arrayPopBack n => intro _; exact (arrayPopBackImpl_sound h).heap
  | tupleFromSpan n => intro _; exact (tupleFromSpanImpl_sound h).heap
  | spanFromTuple n => intro _; exact (spanFromTupleImpl_sound h).heap
  | arraySlice n => intro _; exact (arraySliceImpl_sound h).heap
  | arrayGet n => intro _; exact (arrayGetImpl_sound h).heap
  | unspentGas k => intro _; exact (unspentGasImpl_sound h).heap
  | feltOpConst op k => intro _; exact (feltOpConstImpl_sound h).heap

/-- The original local contract for any fixed implementation without a helper. -/
theorem Impl.direct_sound {i : Impl} {T : Int} {ins : List RefExpr} {c : Compiled}
    (direct : i.helper = none) (fixed : i.account = none) (h : i.build T ins = some c) :
    ∀ limit, c.ImplementsH (fun H => i.sem ⟨H, limit⟩) ins := by
  have proof := Impl.build_sound h
  rw [direct, fixed] at proof
  exact proof

/-- Hints inside built code are constrained whenever the relation ignores the heap and is
deterministic. Allocation choices may supply an arbitrary address. For boxes the returned
address must store the full payload (`Sierra.intoBox_unbox`). -/
theorem Impl.build_hintsConstrained {i : Impl} {T : Int} {ins : List RefExpr} {c : Compiled}
    {sem : LibfuncSem} (direct : i.helper = none) (fixed : i.account = none) (hsem : i.sem = fun _ => sem)
    (hdet : sem.Deterministic)
    (h : i.build T ins = some c) : c.HintsConstrained sem ins := by
  have himpl := Impl.direct_sound direct fixed h 0
  rw [hsem] at himpl
  exact hintsConstrained hdet himpl

/-- The Lean lemma a certificate cites in `constrained_by` for hints in this implementation. -/
def Impl.lemmaName : Impl → Lean.Name
  | .feltBinOp _ => ``HairyCairoSpec.Refine.felt252BinOpImpl_sound
  | .const _ => ``HairyCairoSpec.Refine.felt252ConstImpl_sound
  | .rename => ``HairyCairoSpec.Refine.renameImpl_sound
  | .dup => ``HairyCairoSpec.Refine.dupImpl_sound
  | .drop => ``HairyCairoSpec.Refine.dropImpl_sound
  | .storeTemp => ``HairyCairoSpec.Refine.storeTempImpl_sound
  | .jump => ``HairyCairoSpec.Refine.jumpImpl_sound
  | .branchAlign _ => ``HairyCairoSpec.Refine.branchAlignImpl_sound
  | .feltIsZero => ``HairyCairoSpec.Refine.felt252IsZeroImpl_sound
  | .u128Add => ``HairyCairoSpec.Refine.u128OverflowingAddImpl_sound
  | .smallAdd _ => ``HairyCairoSpec.Refine.smallOverflowingAddImpl_sound
  | .sub _ => ``HairyCairoSpec.Refine.uintOverflowingSubImpl_sound
  | .eq => ``HairyCairoSpec.Refine.uintEqImpl_sound
  | .enumInit _ _ => ``HairyCairoSpec.Refine.enumInitImpl_sound
  | .enumMatch _ _ _ => ``HairyCairoSpec.Refine.enumMatch2Impl_sound
  | .enumMatchZero => ``HairyCairoSpec.Refine.enumMatchZeroImpl_sound
  | .enumMatchOne _ => ``HairyCairoSpec.Refine.enumMatchOneImpl_sound
  | .passthrough => ``HairyCairoSpec.Refine.passthroughImpl_sound
  | .revokeAp => ``HairyCairoSpec.Refine.passthroughImpl_sound
  | .structConstruct => ``HairyCairoSpec.Refine.structConstructImpl_sound
  | .structDeconstruct _ => ``HairyCairoSpec.Refine.structDeconstructImpl_sound
  | .allocLocal _ _ => ``HairyCairoSpec.Refine.allocLocalImpl_sound
  | .storeLocal => ``HairyCairoSpec.Refine.storeLocalImpl_sound
  | .finalizeLocals _ => ``HairyCairoSpec.Refine.finalizeLocalsImpl_sound
  | .redepositGas _ => ``HairyCairoSpec.Refine.redepositGasImpl_sound
  | .withdrawGas _ => ``HairyCairoSpec.Refine.withdrawGasImpl_sound
  | .arrayNew => ``HairyCairoSpec.Refine.arrayNewImpl_sound
  | .divmod _ => ``HairyCairoSpec.Refine.uintSafeDivmodImpl_sound
  | .arrayAppend => ``HairyCairoSpec.Refine.arrayAppendImpl_sound
  | .feltDiv => ``HairyCairoSpec.Refine.felt252DivImpl_sound
  | .wideMul _ => ``HairyCairoSpec.Refine.uintWideMulImpl_sound
  | .downcast _ _ => ``HairyCairoSpec.Refine.downcastImpl_sound
  | .positiveCast _ _ _ => ``HairyCairoSpec.Refine.positiveCastImpl_sound
  | .trim _ => ``HairyCairoSpec.Refine.trimImpl_sound
  | .enumMatchN _ _ _ => ``HairyCairoSpec.Refine.enumMatchNImpl_sound
  | .constCells _ => ``HairyCairoSpec.Refine.constCellsImpl_sound
  | .unbox _ => ``HairyCairoSpec.Refine.unboxImpl_sound
  | .arrayPopFront _ _ => ``HairyCairoSpec.Refine.arrayPopFrontImpl_sound
  | .arrayLen _ => ``HairyCairoSpec.Refine.arrayLengthImpl_sound
  | .dictSquash => ``HairyCairoSpec.Refine.dictSquashImpl_sound
  | .blake _ => ``HairyCairoSpec.Refine.blakeImpl_sound
  | .qmUnpack => ``HairyCairoSpec.Refine.qmUnpackImpl_sound
  | .qmPack => ``HairyCairoSpec.Refine.qmPackImpl_sound
  | .qmBinary _ _ => ``HairyCairoSpec.Refine.qmBinaryImpl_sound
  | .inverse => ``HairyCairoSpec.Refine.inverseImpl_sound
  | .circuitFailure => ``HairyCairoSpec.Refine.circuitFailureImpl_sound
  | .circuitEval _ => ``HairyCairoSpec.Refine.circuitEvalImpl_sound
  | .circuitOutput _ => ``HairyCairoSpec.Refine.circuitOutputImpl_sound
  | .circuitDesc _ _ => ``HairyCairoSpec.Refine.circuitDescImpl_sound
  | .circuitInput => ``HairyCairoSpec.Refine.circuitInputImpl_sound
  | .circuitInit _ => ``HairyCairoSpec.Refine.circuitInitImpl_sound
  | .circuitModulus => ``HairyCairoSpec.Refine.circuitModulusImpl_sound
  | .u96All _ => ``HairyCairoSpec.Refine.u96AllImpl_sound
  | .u96Peel _ => ``HairyCairoSpec.Refine.u96PeelImpl_sound
  | .u96Single => ``HairyCairoSpec.Refine.u96SingleImpl_sound
  | .u96Verify => ``HairyCairoSpec.Refine.u96VerifyImpl_sound
  | .ecFromX => ``HairyCairoSpec.Refine.ecFromXImpl_sound
  | .ecFinalize => ``HairyCairoSpec.Refine.ecFinalizeImpl_sound
  | .ecAdd => ``HairyCairoSpec.Refine.ecAddImpl_sound
  | .ecAddMul => ``HairyCairoSpec.Refine.ecAddMulImpl_sound
  | .ecInit => ``HairyCairoSpec.Refine.ecInitImpl_sound
  | .ecTryNew => ``HairyCairoSpec.Refine.ecTryNewImpl_sound
  | .diagnostic _ => ``HairyCairoSpec.Refine.diagnosticImpl_sound
  | .cheatcode _ => ``HairyCairoSpec.Refine.cheatcodeImpl_sound
  | .fieldDowncast _ _ => ``HairyCairoSpec.Refine.fieldDowncastImpl_sound
  | .dictFinalize => ``HairyCairoSpec.Refine.dictFinalizeImpl_sound
  | .dictGet => ``HairyCairoSpec.Refine.dictGetImpl_sound
  | .dictNew => ``HairyCairoSpec.Refine.dictNewImpl_sound
  | .quadDiv => ``HairyCairoSpec.Refine.quadDivImpl_sound
  | .doubleDiv => ``HairyCairoSpec.Refine.doubleDivImpl_sound
  | .wordWitness => ``HairyCairoSpec.Refine.wordWitnessImpl_sound
  | .doubleRoot => ``HairyCairoSpec.Refine.doubleRootImpl_sound
  | .byteReverse => ``HairyCairoSpec.Refine.byteReverseImpl_sound
  | .boxedEnum _ _ => ``HairyCairoSpec.Refine.boxedEnumImpl_sound
  | .enumV2 _ _ _ => ``HairyCairoSpec.Refine.enumV2Impl_sound
  | .storageBase => ``HairyCairoSpec.Refine.storageBaseImpl_sound
  | .doubleIsZero => ``HairyCairoSpec.Refine.doubleIsZeroImpl_sound
  | .staticBox _ _ _ => ``HairyCairoSpec.Refine.staticBoxImpl_sound
  | .localBox _ _ => ``HairyCairoSpec.Refine.localBoxImpl_sound
  | .pricedRefund _ _ _ _ => ``HairyCairoSpec.Refine.pricedRefundImpl_sound
  | .pricedWithdrawal _ _ _ => ``HairyCairoSpec.Refine.pricedWithdrawalImpl_sound
  | .getBuiltinCosts _ => ``HairyCairoSpec.Refine.getBuiltinCostsImpl_sound
  | .withdrawGasAll _ _ => ``HairyCairoSpec.Refine.withdrawGasAllImpl_sound
  | .downcastBoth _ _ => ``HairyCairoSpec.Refine.downcastBothImpl_sound
  | .signedOverflow _ _ _ => ``HairyCairoSpec.Refine.signedOverflowImpl_sound
  | .multiPop _ _ => ``HairyCairoSpec.Refine.multiPopImpl_sound
  | .boxedStruct _ => ``HairyCairoSpec.Refine.boxedStructImpl_sound
  | .downcastNonnegative _ => ``HairyCairoSpec.Refine.downcastNonnegativeImpl_sound
  | .constrainInt _ => ``HairyCairoSpec.Refine.constrainIntImpl_sound
  | .indexEnum _ => ``HairyCairoSpec.Refine.indexEnumImpl_sound
  | .mulWitness => ``HairyCairoSpec.Refine.mulWitnessImpl_sound
  | .verifyMul => ``HairyCairoSpec.Refine.verifyMulImpl_sound
  | .compactMul => ``HairyCairoSpec.Refine.compactVerifyMulImpl_sound
  | .syscallFrame _ => ``HairyCairoSpec.Refine.syscallFrameImpl_sound
  | .narrowInterval _ _ => ``HairyCairoSpec.Refine.narrowIntervalImpl_sound
  | .wideInterval _ => ``HairyCairoSpec.Refine.wideIntervalImpl_sound
  | .uint128sFromFelt => ``HairyCairoSpec.Refine.uint128sFromFeltImpl_sound
  | .uint128Divmod => ``HairyCairoSpec.Refine.uint128DivmodImpl_sound
  | .boundedDiv _ _ => ``HairyCairoSpec.Refine.rangedDivmodImpl_sound
  | .constantDiv _ _ => ``HairyCairoSpec.Refine.constantDivImpl_sound
  | .wideDiv _ _ _ _ => ``HairyCairoSpec.Refine.wideDivImpl_sound
  | .verifyU32 => ``HairyCairoSpec.Refine.verifyU32Impl_sound
  | .uintSqrt => ``HairyCairoSpec.Refine.uintSqrtImpl_sound
  | .builtin _ => ``HairyCairoSpec.Refine.builtinImpl_sound
  | .intoBox _ => ``HairyCairoSpec.Refine.intoBoxImpl_sound
  | .intWideMul => ``HairyCairoSpec.Refine.intWideMulImpl_sound
  | .intDiff _ => ``HairyCairoSpec.Refine.intDiffImpl_sound
  | .boolBinary _ => ``HairyCairoSpec.Refine.boolBinaryImpl_sound
  | .unsafePanic => ``HairyCairoSpec.Refine.unsafePanicImpl_sound
  | .boolNot => ``HairyCairoSpec.Refine.boolNotImpl_sound
  | .ecIsZero => ``HairyCairoSpec.Refine.ecIsZeroImpl_sound
  | .ecNeg => ``HairyCairoSpec.Refine.ecNegImpl_sound
  | .gasReserveCreate => ``HairyCairoSpec.Refine.gasReserveCreateImpl_sound
  | .intRangePop => ``HairyCairoSpec.Refine.intRangePopImpl_sound
  | .intRangeTryNew => ``HairyCairoSpec.Refine.intRangeTryNewImpl_sound
  | .arrayPopBack _ => ``HairyCairoSpec.Refine.arrayPopBackImpl_sound
  | .tupleFromSpan _ => ``HairyCairoSpec.Refine.tupleFromSpanImpl_sound
  | .spanFromTuple _ => ``HairyCairoSpec.Refine.spanFromTupleImpl_sound
  | .arraySlice _ => ``HairyCairoSpec.Refine.arraySliceImpl_sound
  | .arrayGet _ => ``HairyCairoSpec.Refine.arrayGetImpl_sound
  | .unspentGas _ => ``HairyCairoSpec.Refine.unspentGasImpl_sound
  | .feltOpConst _ _ => ``HairyCairoSpec.Refine.feltOpConstImpl_sound

/-! ## Hints

Upstream's hints, rendered as `cairo-lang-casm-2.19.6` `Hint`'s `Debug` form, which is what the
CASM artifact's `hints` field holds (`rs/hc-oracle`). -/

/-- `CellRef { register: AP, offset: -1 }`. -/
def renderCell (c : CellRef) : String :=
  let reg := match c.register with
    | .ap => "AP"
    | .fp => "FP"
  s!"CellRef \{ register: {reg}, offset: {c.offset} }"

/-- `Core(Core(TestLessThan { lhs, rhs: Immediate(limit), dst }))`. -/
def renderTestLessThan (lhs : String) (limit : Nat) (dst : CellRef) : String :=
  s!"Core(Core(TestLessThan \{ lhs: {lhs}, rhs: Immediate(BigIntAsHex \{ value: {limit} }), \
    dst: {renderCell dst} }))"

/-- `Core(Core(TestLessThanOrEqual { lhs: Immediate(k), rhs: Deref(gas), dst: [ap + 0] }))`
(`withdraw_gas`). -/
def renderWithdrawGas (k : Nat) (g : CellRef) : String :=
  s!"Core(Core(TestLessThanOrEqual \{ lhs: Immediate(BigIntAsHex \{ value: {k} }), \
    rhs: Deref({renderCell g}), dst: {renderCell ⟨.ap, 0⟩} }))"

/-- `memory[ap - 1] = memory[ap + 0] < limit` (u128 add, and every unsigned sub). -/
def apLessThan (limit : Nat) : String :=
  renderTestLessThan s!"Deref({renderCell ⟨.ap, 0⟩})" limit ⟨.ap, -1⟩

/-- Compare two dereferenced cells, placing the result at ap. -/
def renderCellTest (name : String) (lhs rhs : CellRef) : String :=
  s!"Core(Core({name} \{ lhs: Deref({renderCell lhs}), rhs: Deref({renderCell rhs}), \
    dst: {renderCell ⟨.ap, 0⟩} }))"

/-- The high and low candidate cells appear explicitly in the hint. -/
def renderWideMul (a b hi lo : CellRef) : String :=
  s!"Core(Core(WideMul128 \{ lhs: Deref({renderCell a}), rhs: Deref({renderCell b}), \
    high: {renderCell hi}, low: {renderCell lo} }))"

/-- The comparison selects an order for two multiplication operands. -/
def renderOrder (a b dst : CellRef) : String :=
  s!"Core(Core(TestLessThan \{ lhs: Deref({renderCell a}), rhs: Deref({renderCell b}), \
    dst: {renderCell dst} }))"

/-- Buffer arguments to dictionary and System hints include their exact static offset. -/
def renderBuffer (p : CellRef) (k : Nat) : String :=
  let base := renderCell p
  if k = 0 then s!"Deref({base})" else
    s!"BinOp(BinOpOperand \{ op: Add, a: {base}, b: Immediate(BigIntAsHex \{ value: {k} }) })"

/-- Check the advertised linear split parameters as well as the constrained code. -/
def renderLinearSplit (value : CellRef) (limit M : Nat) (x y : CellRef) : String :=
  s!"Core(Core(LinearSplit \{ value: Deref({renderCell value}), \
    scalar: Immediate(BigIntAsHex \{ value: {limit / M} }), \
    max_x: Immediate(BigIntAsHex \{ value: {M} }), x: {renderCell x}, y: {renderCell y} }))"

/-- Quotient and remainder of a cell divided by a positive constant. -/
def renderDivMod (a : CellRef) (divisor : Nat) (q r : CellRef) : String :=
  s!"Core(Core(DivMod \{ lhs: Deref({renderCell a}), \
    rhs: Immediate(BigIntAsHex \{ value: {divisor} }), quotient: {renderCell q}, \
    remainder: {renderCell r} }))"

/-- The usage vector determines the final accumulator and the word
offset of the test, independently of the artifact. -/
def priceTest (k : Nat) (counts : List Nat) (table gas : CellRef)
    (runtime : Bool := false) : Nat × String :=
  let saved := if runtime then 2 else 0
  let acc := Charge.accumulate table (.start saved k) (Sierra.Price.terms counts)
  let g := gas.shift (saved + acc.2.next)
  let hint := match acc.2.value with
    | .imm n => renderWithdrawGas n.toNat g
    | .deref c => renderCellTest "TestLessThanOrEqual" (c.shift acc.2.next) g
  ((if runtime then 5 else 0) + codeSize (acc.1.emit saved), hint)

/-- An allocation hint writes the box pointer to AP. -/
def renderAllocation (n : Nat) : List (Nat × String) :=
    [(0, s!"Core(Core(AllocConstantSize \{ size: Immediate(BigIntAsHex \{ value: {n} }), \
      dst: {renderCell ⟨.ap, 0⟩} }))")]

/-- The fixed subroutine starts after the specialized input pushes.
Every hint is checked at its actual word offset, including the nested
loop, key comparison and arena hints. -/
def squashHints (k : Nat) : List (Nat × String) :=
  [(k+4, "Core(Core(GetSegmentArenaIndex { dict_end_ptr: Deref(CellRef { register: FP, offset: \
      -3 }), dict_index: CellRef { register: FP, offset: 0 } }))"),
   (k+45, "Core(Core(AllocSegment { dst: CellRef { register: FP, offset: 3 } }))"),
   (k+53, "Core(Core(InitSquashData { dict_accesses: Deref(CellRef { register: FP, offset: -4 \
      }), ptr_diff: Deref(CellRef { register: FP, offset: 0 }), n_accesses: Deref(CellRef { \
      register: AP, offset: -1 }), big_keys: CellRef { register: FP, offset: 2 }, \
      first_key: CellRef { register: FP, offset: 1 } }))"),
   (k+72, "Core(Core(GetCurrentAccessIndex { range_check_ptr: Deref(CellRef { register: FP, \
      offset: -9 }) }))"),
   (k+85, "Core(Core(ShouldSkipSquashLoop { should_skip_loop: CellRef { register: AP, offset: -4 \
      } }))"),
   (k+87, "Core(Core(GetCurrentAccessDelta { index_delta_minus1: CellRef { register: AP, offset: \
      0 } }))"),
   (k+98, "Core(Core(ShouldContinueSquashLoop { should_continue: CellRef { register: AP, offset: \
      -4 } }))"),
   (k+112, "Core(Core(GetNextDictKey { next_key: CellRef { register: FP, offset: 0 } }))"),
   (k+131, "Core(Core(AssertLeFindSmallArcs { range_check_ptr: BinOp(BinOpOperand { op: Add, a: \
      CellRef { register: AP, offset: -4 }, b: Immediate(BigIntAsHex { value: 1 }) }), a: \
      Deref(CellRef { register: FP, offset: -6 }), b: Deref(CellRef { register: FP, offset: \
      0 }) }))"),
   (k+143, "Core(Core(AssertLeIsFirstArcExcluded { skip_exclude_a_flag: CellRef { register: AP, \
      offset: 0 } }))"),
   (k+155, "Core(Core(AssertLeIsSecondArcExcluded { skip_exclude_b_minus_a: CellRef { register: \
      AP, offset: 0 } }))")]

/-- Reconstruct the thresholds, AP displacements and word addresses in physical
order. The higher-numbered branches are emitted first. -/
def enumTreeHints (n pc : Nat) (tag : CellRef) : EnumTree.Tree → List (Nat × String)
  | .leaf _ => []
  | .fork lastLower up low =>
    (pc, renderWithdrawGas (Sierra.longSelector n lastLower).toNat tag) ::
      (enumTreeHints n (pc + 2) (tag.shift 1) up ++
       enumTreeHints n (pc + 2 + up.size) (tag.shift 1) low)

/-- Each division layout reserves the last two temporaries for quotient and remainder.
Only the split form includes a comparison. -/
def divmodHints (q : Nat) (threshold : Option Nat) (ra rb : RefExpr) : List (Nat × String) :=
  match ra.asDeref, rb.asDeref with
  | some a, some b =>
    (0, s!"Core(Core(DivMod \{ lhs: Deref({renderCell a}), rhs: Deref({renderCell b}), \
        quotient: {renderCell (tmp q)}, remainder: {renderCell (tmp (q + 1))} }))") ::
    (match threshold with
      | some limit => [(6, renderTestLessThan s!"Deref({renderCell (tmp 0)})" limit ⟨.ap, -3⟩)]
      | none => [])
  | _, _ => []

/-- The hints upstream places in an instance: word offset from the statement start, and text.
The range-checked additions and subtractions carry the `TestLessThan` that guesses the overflow
flag, `withdraw_gas` the `TestLessThanOrEqual` that guesses whether the gas suffices; the code
pins each down (`Impl.build_hintsConstrained`). -/
def Impl.hints (i : Impl) (ins : List RefExpr) : List (Nat × String) :=
  match i, ins with
  | .enumV2 boxed sizes _, [.deref tag :: _] =>
    let n := sizes.length
    if n ≤ 2 then []
    else enumTreeHints n (if boxed then 1 else 0) (if boxed then BoxDispatch.tag else tag)
      (EnumTree.generate 0 n)
  | .multiPop _ n, [_, arr] =>
    match arr.asArray with
    | some (a, b) =>
      [(0, s!"Core(Core(TestLessThanOrEqualAddress \{ lhs: BinOp(BinOpOperand \{ op: Add, \
        a: {renderCell a}, b: Immediate(BigIntAsHex \{ value: {n} }) }), \
        rhs: Deref({renderCell b}), dst: {renderCell (tmp 0)} }))")]
    | none => []
  | .constrainInt bound, [_, ra] =>
    match ra.asDeref with
    | some a =>
      [(0, s!"Core(Core(TestLessThanOrEqual \{ lhs: Immediate(BigIntAsHex \{ value: {2 ^ 128} }), \
        rhs: BinOp(BinOpOperand \{ op: Add, a: {renderCell a}, b: Immediate(BigIntAsHex \{ value: \
        {-bound} }) }), dst: {renderCell (tmp 0)} }))")]
    | none => []
  | .signedOverflow _ half _, _ =>
    let canonical := s!"BinOp(BinOpOperand \{ op: Add, a: {renderCell ⟨.ap, -1⟩}, \
      b: Immediate(BigIntAsHex \{ value: {half} }) })"
    [(1, renderTestLessThan canonical (2 * half.toNat) (tmp 0)),
     (3, renderTestLessThan s!"Deref({renderCell ⟨.ap, -2⟩})" (2 ^ 128) (tmp 0))]
  | .downcastBoth lo hi, [_, ra] =>
    match ra.asDeref with
    | some a =>
      let canonical (d : Nat) := s!"BinOp(BinOpOperand \{ op: Add, a: {renderCell (a.shift d)}, \
        b: Immediate(BigIntAsHex \{ value: {-lo} }) })"
      [(0, renderTestLessThan (canonical 0) (hi - lo).toNat (tmp 0)),
       (2, renderTestLessThan (canonical 1) (2 ^ 128) (tmp 0))]
    | none => []
  | .downcastNonnegative _, [_, ra] =>
    match ra.asDeref with
    | some a =>
      let canonical := s!"BinOp(BinOpOperand \{ op: Add, a: {renderCell a}, \
        b: Immediate(BigIntAsHex \{ value: 0 }) })"
      [(0, renderTestLessThan canonical (2 ^ 128) (tmp 0))]
    | none => []
  | .mulWitness, [[.deref a], [.deref b]] =>
    [(0, renderWideMul a b (tmp 0) (tmp 1))]
  | .compactMul, [_, [.deref a, _, _, _]] =>
    [(0, renderDivMod a (2 ^ 64) (tmp 1) (tmp 0))]
  | .verifyMul, [_, [.deref a, _, _, .deref lo]] =>
    [(0, renderDivMod a (2 ^ 64) (tmp 1) (tmp 0)),
     (10, renderDivMod ⟨.ap, -1⟩ (2 ^ 64) (tmp 0) (tmp 1)),
     (21, renderDivMod (tmp 2) (2 ^ 128) ⟨.ap, -1⟩ (lo.shift 12))]
  | .dictSquash, rs =>
    match Squash.inputs rs with
    | some x => squashHints x.width
    | none => []
  | .dictNew, [r] =>
    match r.asBuffer with
    | some (p, k) =>
      [(0, s!"Core(Core(AllocFelt252Dict \{ segment_arena_ptr: {renderBuffer p k} }))")]
    | none => []
  | .dictGet, [r, [.deref key]] =>
    match r.asBuffer with
    | some (p, k) =>
      [(0, s!"Core(Core(Felt252DictEntryInit \{ dict_ptr: {renderBuffer p k}, \
        key: Deref({renderCell key}) }))")]
    | none => []
  | .dictFinalize, [r, [.deref v]] =>
    match r.asBuffer with
    | some (p, k) =>
      [(0, s!"Core(Core(Felt252DictEntryUpdate \{ dict_ptr: {renderBuffer p k}, \
        value: Deref({renderCell v}) }))")]
    | none => []
  | .syscallFrame op, _ :: r :: _ =>
    match r.asBuffer with
    | some (p, k) =>
      [(2 + op.request, s!"Starknet(SystemCall \{ system: {renderBuffer (p.shift 1) k} })")]
    | none => []
  | .uint128sFromFelt, [_, ra] =>
    match ra.asDeref with
    | some a =>
      [(0, renderTestLessThan s!"Deref({renderCell a})" (2 ^ 128) (tmp 0)),
       (2, renderDivMod (a.shift 1) (2 ^ 128) (tmp 3) (tmp 4))]
    | none => []
  | .storageBase, [_, ra] =>
    match ra.asDeref with
    | some a =>
      let bound := Sierra.storageBound
      [(0, renderTestLessThan s!"Deref({renderCell a})" bound (tmp 5)),
       (4, renderLinearSplit (tmp 4) (PRIME - bound) (2 ^ 128 - 1) ⟨.ap, -2⟩ ⟨.ap, -1⟩),
       (15, renderLinearSplit (tmp 4) bound (2 ^ 128 - 2) ⟨.ap, -2⟩ ⟨.ap, -1⟩)]
    | none => []
  | .wideInterval len, [_, ra] =>
    match ra.asDeref with
    | some a =>
      [(0, renderTestLessThan s!"Deref({renderCell a})" len (tmp 4)),
       (4, renderLinearSplit (tmp 3) (PRIME - len) (2 ^ 128 - 1) ⟨.ap, -2⟩ ⟨.ap, -1⟩),
       (14, renderLinearSplit (a.shift 1) len (2 ^ 128 - 1) ⟨.ap, -1⟩ (tmp 0))]
    | none => []
  | .circuitFailure, _ => [(11, s!"Core(Core(AllocSegment \{ dst: {renderCell (tmp 0)} }))")]
  | .circuitEval l, [ra, [.deref mul], [_,.deref na,_,.deref nm], _, _, _, _] =>
    match ra.asBuffer with
    | some (add,k) =>
      [(if l.adds.isEmpty then 12 else 19,
        s!"Core(Core(EvalCircuit \{ n_add_mods: Deref({renderCell (na.shift 1)}), \
          add_mod_builtin: {renderBuffer (add.shift 1) k}, \
          n_mul_mods: Deref({renderCell (nm.shift 1)}), \
          mul_mod_builtin: Deref({renderCell (mul.shift 1)}) }))")]
    | none => []
  | .ecInit, [] =>
    [(0, s!"Core(Core(RandomEcPoint \{ x: {renderCell (tmp 4)}, y: {renderCell (tmp 5)} }))"),
     (0, s!"Core(Core(AllocConstantSize \{ size: Immediate(BigIntAsHex \{ value: 2 }), \
       dst: {renderCell (tmp 6)} }))")]
  | .ecFromX, _ =>
    [(5, s!"Core(Core(FieldSqrt \{ val: Deref({renderCell ⟨.ap, -4⟩}), \
       sqrt: {renderCell (tmp 0)} }))"),
     (15, renderLinearSplit ⟨.ap, -3⟩ ((PRIME + 1) / 2) (2 ^ 128 - 1) (tmp 0) (tmp 1))]
  | .cheatcode selector, [[.deref first, .deref last]] =>
    [(0, s!"Starknet(Cheatcode \{ selector: BigIntAsHex \{ value: {selector} }, \
       input_start: Deref({renderCell first}), input_end: Deref({renderCell last}), \
       output_start: {renderCell (tmp 0)}, output_end: {renderCell (tmp 1)} })")]
  | .diagnostic op, _ =>
    match diagnosticHint op ins with
    | some (.trace n) =>
      [(0, s!"External(AddTrace \{ flag: Immediate(BigIntAsHex \{ value: {n} }) })")]
    | some (.print first i last j) =>
      [(0, s!"Core(Core(DebugPrint \{ start: {renderBuffer first i}, end: {renderBuffer last j} }))")]
    | none => []
  | .fieldDowncast lo hi, [_, [.deref a]] =>
    let canonical := s!"BinOp(BinOpOperand \{ op: Add, a: {renderCell a}, \
      b: Immediate(BigIntAsHex \{ value: {-lo} }) })"
    let len := (hi - lo).toNat
    let (pc, v) := if hi = 0 then (2, a.shift 1) else (4, (⟨.ap, -1⟩ : CellRef))
    [(0, renderTestLessThan canonical len (tmp 0)),
     (pc, renderLinearSplit v (PRIME - len) (2 ^ 128 - 2) (tmp 0) (tmp 1))]
  | .narrowInterval shift len, [_, ra] =>
    match ra.asDeref with
    | some a =>
      let canonical := s!"BinOp(BinOpOperand \{ op: Add, a: {renderCell a}, \
        b: Immediate(BigIntAsHex \{ value: {shift} }) })"
      [(0, renderTestLessThan canonical len (tmp 0)),
       (4, renderLinearSplit ⟨.ap, -1⟩ (PRIME - len) (2 ^ 128 - 2) (tmp 0) (tmp 1))]
    | none => []
  | .doubleRoot, [_, [.deref lo, .deref hi]] =>
    [(0, s!"Core(Core(Uint256SquareRoot \{ value_low: Deref({renderCell lo}), \
      value_high: Deref({renderCell hi}), sqrt0: {renderCell (tmp 0)}, \
      sqrt1: {renderCell (tmp 1)}, remainder_low: {renderCell (tmp 2)}, \
      remainder_high: {renderCell (tmp 3)}, \
      sqrt_mul_2_minus_remainder_ge_u128: {renderCell (tmp 4)} }))")]
  | .quadDiv, [_, [.deref x, .deref y, .deref z, .deref w], [.deref d, .deref e]] =>
    let mul := fun i (b : CellRef) j => renderWideMul ((tmp i).shift 19) (b.shift 19)
      ((tmp (j+1)).shift 19) ((tmp j).shift 19)
    [(0, s!"Core(Core(Uint512DivModByUint256 \{ dividend0: Deref({renderCell x}), \
      dividend1: Deref({renderCell y}), dividend2: Deref({renderCell z}), \
      dividend3: Deref({renderCell w}), divisor0: Deref({renderCell d}), \
      divisor1: Deref({renderCell e}), quotient0: {renderCell (tmp 0)}, \
      quotient1: {renderCell (tmp 1)}, quotient2: {renderCell (tmp 2)}, \
      quotient3: {renderCell (tmp 3)}, remainder0: {renderCell (tmp 4)}, \
      remainder1: {renderCell (tmp 5)} }))"),
     (18, mul 0 d 9), (18, mul 1 d 11), (18, mul 0 e 13), (18, mul 1 e 15), (18, mul 2 d 17),
     (47, renderOrder ((tmp 2).shift 37) (e.shift 37) (tmp 1)),
     (59, renderOrder ((tmp 3).shift 38) (d.shift 38) (tmp 0))]
  | .inverse, [_, [.deref x, .deref y], [.deref d, .deref e]] =>
    let mul := fun (a b : CellRef) i =>
      renderWideMul (a.shift 24) (b.shift 24) ((tmp (i+1)).shift 24) ((tmp i).shift 24)
    let fail := fun (b : CellRef) i (lo : CellRef) =>
      renderWideMul ((tmp 0).shift 7) (b.shift 7) (tmp i) (lo.shift 7)
    let order := fun i j k =>
      renderTestLessThan s!"Deref({renderCell ((tmp i).shift j)})" (2 ^ 64) (tmp k)
    [(0, s!"Core(Core(U256InvModN \{ b0: Deref({renderCell x}), b1: Deref({renderCell y}), \
      n0: Deref({renderCell d}), n1: Deref({renderCell e}), \
      g0_or_no_inv: {renderCell (tmp 0)}, g1_option: {renderCell (tmp 1)}, \
      s_or_r0: {renderCell (tmp 2)}, s_or_r1: {renderCell (tmp 3)}, \
      t_or_k0: {renderCell (tmp 4)}, t_or_k1: {renderCell (tmp 5)} }))"),
     (18, mul (tmp 2) x 9), (18, mul (tmp 2) y 11), (18, mul (tmp 3) x 13), (18, mul (tmp 3) y 15),
     (18, mul d (tmp 4) 17), (18, mul d (tmp 5) 19), (18, mul e (tmp 4) 21), (18, mul e (tmp 5) 23),
     (71, fail (tmp 2) 0 x), (71, fail (tmp 4) 1 d), (75, order 0 10 2), (89, order 1 12 0)]
  | .doubleDiv, [_, [.deref x, .deref y], [.deref d, .deref e]] =>
    [(0, s!"Core(Core(Uint256DivMod \{ dividend0: Deref({renderCell x}), \
      dividend1: Deref({renderCell y}), divisor0: Deref({renderCell d}), \
      divisor1: Deref({renderCell e}), quotient0: {renderCell (tmp 0)}, \
      quotient1: {renderCell (tmp 1)}, remainder0: {renderCell (tmp 2)}, \
      remainder1: {renderCell (tmp 3)} }))"),
     (16, renderWideMul ((tmp 0).shift 7) (d.shift 7) (tmp 1) (tmp 0)),
     (23, renderOrder ((tmp 0).shift 12) (e.shift 12) (tmp 2)),
     (35, renderOrder ((tmp 1).shift 13) (d.shift 13) (tmp 1))]
  | .qmUnpack, [_, [.deref x]] =>
    [(0, renderDivMod x (2 ^ 36) (tmp 1) (tmp 0)),
     (0, renderDivMod (tmp 1) (2 ^ 36) (tmp 3) (tmp 2)),
     (0, renderDivMod (tmp 3) (2 ^ 36) (tmp 5) (tmp 4))]
  | .wordWitness, [[.deref a]] =>
    [(0, renderDivMod a (2 ^ 32) (tmp 3) (tmp 5)),
     (0, renderDivMod (tmp 3) (2 ^ 32) (tmp 4) (tmp 6)),
     (0, renderDivMod (tmp 4) (2 ^ 32) (tmp 8) (tmp 7))]
  | .uintSqrt, [_, ra] =>
    match ra.asDeref with
    | some a => [(0, s!"Core(Core(SquareRoot \{ value: Deref({renderCell a}), \
        dst: {renderCell ⟨.ap, 5⟩} }))")]
    | none => []
  | .arrayGet n, [_, _, ri] =>
    match ri.asDeref with
    | some i =>
      let d := if n = 1 then 1 else 2
      let off := scaled n i (tmp 1)
      [(if n = 1 then 1 else 3, renderCellTest "TestLessThan" (off.shift d) ((tmp 0).shift d))]
    | none => []
  | .arraySlice n, [_, _, _, len] =>
    let d := if n = 1 then 2 else 3
    let pc := match len.asDerefOrImm with
      | some (.imm _) => 3
      | _ => 2
    let stop := scaled n (tmp 1) (tmp 2)
    [(pc + (if n = 1 then 0 else 2),
      renderCellTest "TestLessThanOrEqual" (stop.shift d) ((tmp 0).shift d))]
  | .intDiff L, _ => [(1, apLessThan L)]
  | .gasReserveCreate, _ => [(1, apLessThan (2 ^ 128))]
  | .intRangeTryNew, _ =>
    [(1, renderTestLessThan s!"Deref({renderCell ⟨.ap, -1⟩})" (2 ^ 128) ⟨.ap, 0⟩)]
  | .u128Add, _ => [(1, apLessThan (2 ^ 128))]
  | .sub L, _ => [(1, apLessThan L)]
  | .smallAdd L, [_, ra, rb] =>
    match ra.asDeref, rb.asDeref with
    | some a, some b =>
      let lhs := s!"BinOp(BinOpOperand \{ op: Add, a: {renderCell a}, b: Deref({renderCell b}) })"
      [(0, renderTestLessThan lhs L ⟨.ap, 0⟩)]
    | _, _ => []
  | .withdrawGasAll k counts, [_, rg, rt] =>
    match rg.asDeref, rt.asDeref with
    | some gas, some table => [priceTest k counts table gas]
    | _, _ => []
  | .pricedWithdrawal _ k counts, [_, rg] =>
    match rg.asDeref with
    | some gas => [priceTest k counts (tmp 1) gas true]
    | none => []
  | .withdrawGas k, [_, rg] =>
    match rg.asDeref with
    | some g => [(0, renderWithdrawGas k g)]
    | none => []
  | .intoBox 0, _ => []
  | .intoBox n, _ => renderAllocation n
  | .blake _, _ => renderAllocation 8
  | .arrayNew, _ => [(0, s!"Core(Core(AllocSegment \{ dst: {renderCell ⟨.ap, 0⟩} }))")]
  | .positiveCast _ _ Tb, [_, rv]
  | .downcast _ Tb, [_, rv] =>
    match rv.asDeref with
    | some v =>
      [(0, s!"Core(Core(TestLessThanOrEqual \{ lhs: Immediate(BigIntAsHex \{ value: {2 ^ 128} }), \
        rhs: BinOp(BinOpOperand \{ op: Add, a: {renderCell v}, b: Immediate(BigIntAsHex \{ value: \
        {-(Tb : Int)} }) }), dst: {renderCell ⟨.ap, 0⟩} }))")]
    | none => []
  | .uint128Divmod, [_, ra, rb] => divmodHints 5 (some (2 ^ 64)) ra rb
  | .wideDiv _ _ true limit, [_, ra, rb] => divmodHints 5 (some limit) ra rb
  | .wideDiv _ _ false _, [_, ra, rb] => divmodHints 4 none ra rb
  | .constantDiv _ _, [_, ra, rb] => divmodHints 2 none ra rb
  | .divmod _, [_, ra, rb] | .boundedDiv _ _, [_, ra, rb] => divmodHints 3 none ra rb
  | _, _ => []

end HairyCairoChecker
