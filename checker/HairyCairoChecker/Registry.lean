import HairyCairoSpec.Refine.Libfuncs.Felt252
import HairyCairoSpec.Refine.Libfuncs.Mem
import HairyCairoSpec.Refine.Libfuncs.Control
import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Libfuncs.Enum

/-! # Registry of certified libfunc implementations

Every implementation the `sierra-casm` checker can certify, with the Lean definition that builds
its code and output references and the Sierra relation it implements. `Impl.build_sound` is the
whole contract: whatever `build` returns implements `sem` for every memory, so whatever values
the hints inside the code write, the outputs are determined (`HairyCairoSpec.Refine.hintsConstrained`).
The checker runs `build` and compares the result with the program byte for byte; it never trusts
code it did not build.

That theorem treats a hint as writing arbitrary memory and nothing else. Which hints the code
carries is a separate, executable fact: `Impl.hints` is upstream's hint list for the instance, and
the checker requires the program's hints inside a certified statement to be exactly these
(OBL-GLUE-HINT). A hint with effects beyond memory (a syscall, the dict manager, the segment
arena) is outside the memory model, so it can never appear inside a certified statement.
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
  deriving Repr, DecidableEq

/-- The Sierra relation an implementation refines. -/
def Impl.sem : Impl → LibfuncSem
  | .feltBinOp op => felt252BinOp op.fn
  | .const c => felt252Const c
  | .rename => identity
  | .dup => duplicate
  | .drop => dropValue
  | .storeTemp => identity
  | .jump => nothing
  | .branchAlign _ => nothing
  | .feltIsZero => felt252IsZero
  | .u128Add => uintOverflowingAdd (2 ^ 128)
  | .smallAdd L => uintOverflowingAdd L
  | .sub L => uintOverflowingSub L
  | .eq => uintEq
  | .enumInit sel pad => Sierra.enumInit sel pad
  | .enumMatch n s₀ s₁ => enumMatch2 n s₀ s₁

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

/-- The registry's contract: everything `build` returns implements `sem`. -/
theorem Impl.build_sound {i : Impl} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : i.build T ins = some c) : c.Implements i.sem ins := by
  cases i with
  | feltBinOp op => exact felt252BinOpImpl_sound h
  | const v => exact felt252ConstImpl_sound h
  | rename => exact renameImpl_sound h
  | dup => exact dupImpl_sound h
  | drop => exact dropImpl_sound h
  | storeTemp => exact storeTempImpl_sound h
  | jump => exact jumpImpl_sound h
  | branchAlign k => exact branchAlignImpl_sound h
  | feltIsZero => exact felt252IsZeroImpl_sound h
  | u128Add => exact u128OverflowingAddImpl_sound h
  | smallAdd L =>
    simp only [Impl.build] at h
    split at h
    · exact smallOverflowingAddImpl_sound (by simp_all [limitOk]) h
    · cases h
  | sub L =>
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      simp only [limitOk, Bool.and_eq_true, decide_eq_true_eq] at hL
      exact uintOverflowingSubImpl_sound hL.1 hL.2 h
    · cases h
  | eq => exact uintEqImpl_sound h
  | enumInit sel pad => exact enumInitImpl_sound h
  | enumMatch n s₀ s₁ => exact enumMatch2Impl_sound h

/-- Hints inside built code are constrained whenever the relation is deterministic. -/
theorem Impl.build_hintsConstrained {i : Impl} {T : Int} {ins : List RefExpr} {c : Compiled}
    (hdet : i.sem.Deterministic) (h : i.build T ins = some c) : c.HintsConstrained i.sem ins :=
  hintsConstrained hdet (Impl.build_sound h)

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

/-- `memory[ap - 1] = memory[ap + 0] < limit` (u128 add, and every unsigned sub). -/
def apLessThan (limit : Nat) : String :=
  renderTestLessThan s!"Deref({renderCell ⟨.ap, 0⟩})" limit ⟨.ap, -1⟩

/-- The hints upstream places in an instance: word offset from the statement start, and text.
Only the three range-checked additions and subtractions carry hints; each is the `TestLessThan`
that guesses the overflow flag, which the code then pins down (`Impl.build_hintsConstrained`). -/
def Impl.hints (i : Impl) (ins : List RefExpr) : List (Nat × String) :=
  match i, ins with
  | .u128Add, _ => [(1, apLessThan (2 ^ 128))]
  | .sub L, _ => [(1, apLessThan L)]
  | .smallAdd L, [_, ra, rb] =>
    match ra.asDeref, rb.asDeref with
    | some a, some b =>
      let lhs := s!"BinOp(BinOpOperand \{ op: Add, a: {renderCell a}, b: Deref({renderCell b}) })"
      [(0, renderTestLessThan lhs L ⟨.ap, 0⟩)]
    | _, _ => []
  | _, _ => []

end HairyCairoChecker
