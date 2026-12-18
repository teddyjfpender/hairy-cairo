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
import HairyCairoSpec.Refine.Libfuncs.Bounded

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
  /-- `bounded_int_trim_min` / `bounded_int_trim_max` with trimmed value `t`. -/
  | trim (t : Int)
  /-- `enum_match` for an enum with more than two variants (`build_enum_match_long`); `tbl` is
  the jump table's offsets as the code holds them (checked against the code and the targets). -/
  | enumMatchN (innerLen : Nat) (sizes : List Nat) (tbl : List Int)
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
  | .passthrough => Sierra.passthrough
  | .revokeAp => Sierra.passthrough
  | .structConstruct => Sierra.structConstruct
  | .structDeconstruct sizes => Sierra.structDeconstruct sizes
  | .allocLocal _ n => Sierra.allocLocal n
  | .storeLocal => Sierra.storeLocal
  | .finalizeLocals _ => nothing
  | .redepositGas k => Sierra.redepositGas k
  | .withdrawGas k => Sierra.withdrawGas k
  | .arrayNew => Sierra.arrayNew
  | .divmod L => uintSafeDivmod L
  | .arrayAppend => Sierra.arrayAppend
  | .feltDiv => felt252Div
  | .wideMul L => uintWideMul L
  | .downcast F T => Sierra.downcast F T
  | .trim t => boundedTrim t
  | .enumMatchN n sizes _ => Sierra.enumMatchN n sizes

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
  | .trim t => trimImpl t T ins
  | .enumMatchN n sizes tbl => enumMatchNImpl n sizes tbl ins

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
  | passthrough => exact passthroughImpl_sound h
  | revokeAp =>
    simp only [Impl.build] at h
    split at h
    · exact passthroughImpl_sound h
    · cases h
  | structConstruct => exact structConstructImpl_sound h
  | structDeconstruct sizes => exact structDeconstructImpl_sound h
  | allocLocal slot n => exact allocLocalImpl_sound h
  | storeLocal => exact storeLocalImpl_sound h
  | finalizeLocals k => exact finalizeLocalsImpl_sound h
  | redepositGas k => exact redepositGasImpl_sound h
  | withdrawGas k => exact withdrawGasImpl_sound h
  | arrayNew => exact arrayNewImpl_sound h
  | divmod L =>
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      exact uintSafeDivmodImpl_sound hL h
    · cases h
  | arrayAppend => exact arrayAppendImpl_sound h
  | feltDiv => exact felt252DivImpl_sound h
  | wideMul L =>
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      exact uintWideMulImpl_sound hL h
    · cases h
  | downcast F Tb =>
    simp only [Impl.build] at h
    split at h
    · rename_i hL
      exact downcastImpl_sound hL.1 hL.2 h
    · cases h
  | trim t => exact trimImpl_sound h
  | enumMatchN n sizes tbl => exact enumMatchNImpl_sound h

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
  | .trim _ => ``HairyCairoSpec.Refine.trimImpl_sound
  | .enumMatchN _ _ _ => ``HairyCairoSpec.Refine.enumMatchNImpl_sound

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

/-- The hints upstream places in an instance: word offset from the statement start, and text.
The range-checked additions and subtractions carry the `TestLessThan` that guesses the overflow
flag, `withdraw_gas` the `TestLessThanOrEqual` that guesses whether the gas suffices; the code
pins each down (`Impl.build_hintsConstrained`). -/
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
  | .withdrawGas k, [_, rg] =>
    match rg.asDeref with
    | some g => [(0, renderWithdrawGas k g)]
    | none => []
  | .arrayNew, _ => [(0, s!"Core(Core(AllocSegment \{ dst: {renderCell ⟨.ap, 0⟩} }))")]
  | .downcast _ Tb, [_, rv] =>
    match rv.asDeref with
    | some v =>
      [(0, s!"Core(Core(TestLessThanOrEqual \{ lhs: Immediate(BigIntAsHex \{ value: {2 ^ 128} }), \
        rhs: BinOp(BinOpOperand \{ op: Add, a: {renderCell v}, b: Immediate(BigIntAsHex \{ value: \
        {-(Tb : Int)} }) }), dst: {renderCell ⟨.ap, 0⟩} }))")]
    | none => []
  | .divmod _, [_, ra, rb] =>
    match ra.asDeref, rb.asDeref with
    | some a, some b =>
      [(0, s!"Core(Core(DivMod \{ lhs: Deref({renderCell a}), rhs: Deref({renderCell b}), \
        quotient: {renderCell ⟨.ap, 3⟩}, remainder: {renderCell ⟨.ap, 4⟩} }))")]
    | _, _ => []
  | _, _ => []

end HairyCairoChecker
