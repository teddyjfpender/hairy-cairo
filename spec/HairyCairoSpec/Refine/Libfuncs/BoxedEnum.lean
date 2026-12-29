import HairyCairoSpec.Sierra.Libfuncs.BoxedEnum
import HairyCairoSpec.Refine.Libfuncs.Enum
import HairyCairoSpec.Refine.Equations

/-! # Boxed enum dispatch

The short form reads the selector and then uses jnz. Longer forms
jump to one of the entries in a reversed table. Each path returns
the original pointer plus the selector width and the variant padding.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace BoxDispatch

/-- Load the selector into a temporary. -/
def fetch (ptr : CellRef) : Instr :=
  ⟨.assertEq (tmp 0) (.doubleDeref ptr 0), true⟩

/-- The loaded selector at the beginning of the branch instruction. -/
def tag : CellRef := ⟨.ap, -1⟩

theorem fetch_tag {mem : Memory} {s : Registers} {ptr : CellRef} {p sel : Felt}
    (load : Check.Holds mem s ⟨(tmp 0).back 0, (ResOperand.doubleDeref ptr 0).back 0, true⟩)
    (read : ptr.read mem s = some p) (which : mem p.val = some sel) :
    (tag.back 1).read mem s = some sel := by
  simp only [ResOperand.back, CellRef.back_zero] at load
  obtain ⟨x, hx, hd⟩ := load
  have value := read_atPtr (k := 0) (inc := true) (p := ptr) (x := tmp 0) ⟨x, hx, hd⟩ read hx
  cases which.symm.trans value
  exact hx

theorem fetch_sem {mem : Memory} {s v : Registers} {ptr : CellRef} {p sel : Felt}
    (step : (fetch ptr).Sem mem s v) (read : ptr.read mem s = some p)
    (which : mem p.val = some sel) :
    tag.read mem v = some sel ∧ v.pc = s.pc + 1 ∧ v.ap = s.ap + 1 ∧ v.fp = s.fp := by
  obtain ⟨load, pc, ap, fp⟩ := step
  refine ⟨(CellRef.read_back ap fp tag).symm.trans (fetch_tag ?_ read which), pc, ap, fp⟩
  simp only [ResOperand.back, CellRef.back_zero]
  exact load

/-- Advance a dereferenced base by a fixed number of cells. -/
def payload (ptr : CellRef) (k : Nat) : List RefExpr :=
  [[.binOp .add (ptr.shift 1) (.imm k)]]

theorem payload_result {mem : Memory} {s : Registers} {ptr : CellRef} {p : Felt} {sizes : List Nat}
    {k : Nat} (read : ptr.read mem s = some p) (hk : k < sizes.length)
    (value : mem p.val = some (variantTag sizes.length k)) :
    Result mem s (boxedEnum sizes mem) k [[p]] [[.binOp .add ptr (.imm (variantOffset sizes k))]] :=
  ⟨[[p + Felt.ofNat' (variantOffset sizes k)]], by simp [evalRefs, RefExpr.eval, CellExpr.eval,
    DerefOrImm.eval, read, Felt.ofInt_natCast], p, rfl, hk, value, rfl⟩

/-- The address of a long table entry is one word later due to fetch. -/
def branch (ptr : CellRef) (sizes : List Nat) (tbl : List Int) (k : Nat) : BranchImpl :=
  let outs := payload ptr (variantOffset sizes k)
  if k = 0 then ⟨.fallthrough, 1, 2, outs⟩
  else ⟨.jump (2 * (sizes.length - k)) (tbl.getD (sizes.length - 1 - k) 0), 1, 3, outs⟩

/-- Dynamic dispatch after the selector load. -/
def dispatch : Instr := ⟨.jump (.deref tag) true, false⟩

/-- Long jump table in reverse order, variant zero at the end. -/
def long (ptr : CellRef) (sizes : List Nat) (tbl : List Int) : Option Compiled :=
  if (fetch ptr).valid ∧ tbl.length + 1 = sizes.length ∧ 2 < sizes.length ∧ sizes.length < 2 ^ 30 then
    some ⟨fetch ptr :: dispatch :: tbl.map tableJump,
      (List.range sizes.length).map (branch ptr sizes tbl), 0, none⟩
  else none

theorem long_sound {ptr : CellRef} {sizes : List Nat} {tbl : List Int} {c : Compiled}
    (h : long ptr sizes tbl = some c) : c.ImplementsH (boxedEnum sizes) [[.deref ptr]] := by
  unfold long at h
  split at h
  case isFalse => cases h
  rename_i good
  obtain ⟨valid, len, many, bound⟩ := good
  cases h
  refine Follow.implements ?_ fun mem s vs e => .assert fun load => ?_
  · simp only [List.all_cons, valid, Bool.true_and, List.all_map]
    exact List.all_eq_true.mpr fun T _ => tableJump_valid T
  obtain ⟨p, read, rfl⟩ := evalRefs_single_deref.mp e.inputs
  obtain ⟨q, eq, k, hk, sel⟩ := e.typed
  cases eq
  have row : ((List.range sizes.length).map (branch ptr sizes tbl))[k]? =
      some (branch ptr sizes tbl k) := by simp [hk]
  have done := payload_result read hk sel
  have value := fetch_tag load read sel
  rw [variantTag, ite_eq_right (show ¬sizes.length ≤ 2 by omega)] at value
  refine Follow.table len hk (by change 0 + 1 + _ < _; omega) value (fun z => ?_) (fun z => ?_)
  · subst z
    refine Compiled.leaves (steps := 2) 0 ?_ rfl done
    exact row
  · refine Compiled.leaves (steps := 3) k ?_ rfl done
    have place : 0 + 1 + 2 * (sizes.length - k) - 1 = 2 * (sizes.length - k) := by omega
    change _ = some (BranchImpl.mk (.jump (0 + 1 + 2 * (sizes.length - k) - 1) _) 1 3 (payload ptr _))
    rw [place]
    simpa only [branch, z, ↓reduceIte] using row

/-- The selector load occupies one word before the conditional jump. -/
def choose (T : Int) : Instr := ⟨.jnz (.imm (T - 1)) tag, false⟩

/-- Short dispatch with one conditional jump. -/
def short (ptr : CellRef) (a b : Nat) (T : Int) : Option Compiled :=
  if (fetch ptr).valid then
    some ⟨[fetch ptr, choose T],
      [⟨.fallthrough, 1, 2, payload ptr (variantOffset [a,b] 0)⟩,
       ⟨.jump 1 (T - 1), 1, 2, payload ptr (variantOffset [a,b] 1)⟩], 0, none⟩
  else none

theorem short_sound {ptr : CellRef} {a b : Nat} {T : Int} {c : Compiled}
    (h : short ptr a b T = some c) : c.ImplementsH (boxedEnum [a,b]) [[.deref ptr]] := by
  unfold short at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  refine Follow.implements (by simp only [List.all_cons, valid]; rfl) fun mem s vs e => .assert fun load => ?_
  obtain ⟨p, read, rfl⟩ := evalRefs_single_deref.mp e.inputs
  obtain ⟨q, eq, k, hk, sel⟩ := e.typed
  cases eq
  have value := fetch_tag load read sel
  have done := payload_result read hk sel
  refine .testLeave (fun z => .fall ?_) fun x hx nz => ?_
  all_goals match k, hk with
    | 0, _ => ?_
    | 1, _ => ?_
  · exact Compiled.leaves 0 rfl rfl done
  · exact absurd (Option.some.inj (value.symm.trans z)) (by change variantTag 2 1 ≠ 0; decide)
  · exact absurd (Option.some.inj (hx.symm.trans value)) nz
  · exact Compiled.leaves 1 rfl rfl done

end BoxDispatch

open BoxDispatch

/-- Cover direct box pointers for every nonempty upstream dispatch size. -/
def boxedEnumImpl (sizes : List Nat) (tbl : List Int) (T : Int) (ins : List RefExpr) :
    Option Compiled :=
  match ins, sizes with
  | [[.deref ptr]], [_] => linear [] [[.binOp .add ptr (.imm 1)]]
  | [[.deref ptr]], [a,b] => short ptr a b T
  | [[.deref ptr]], _ => long ptr sizes tbl
  | _, _ => none

theorem boxedEnumImpl_sound {sizes : List Nat} {tbl : List Int} {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : boxedEnumImpl sizes tbl T ins = some c) :
    c.ImplementsH (boxedEnum sizes) ins := by
  unfold boxedEnumImpl at h
  split at h
  · rename_i cell a
    apply linear_sound h
    intro mem s vs e _
    obtain ⟨p, read, rfl⟩ := evalRefs_single_deref.mp e.inputs
    obtain ⟨q, eq, k, hk, sel⟩ := e.typed
    simp only [List.cons.injEq, and_true] at eq
    subst q
    change k < 1 at hk
    have isZero : k = 0 := by omega
    subst k
    refine ⟨[[p + Felt.ofInt 1]], ?_, p, rfl, hk, sel, ?_⟩
    · simp [evalRefs, evalRefs_buffer read]
    · simp [variantOffset, List.getD, show Felt.ofInt 1 = Felt.ofNat' 1 by decide]
  · exact short_sound h
  · exact long_sound h
  · cases h

end HairyCairoSpec.Refine
