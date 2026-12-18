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

theorem fetch_sem {mem : Memory} {s v : Registers} {ptr : CellRef} {p sel : Felt}
    (step : (fetch ptr).Sem mem s v) (read : ptr.read mem s = some p)
    (which : mem p.val = some sel) :
    tag.read mem v = some sel ∧ v.pc = s.pc + 1 ∧ v.ap = s.ap + 1 ∧ v.fp = s.fp := by
  obtain ⟨⟨x, hx, hd⟩, pc, ap, fp⟩ := step
  change v.ap = s.ap + 1 at ap
  have value := read_atPtr (k := 0) (inc := true) (p := ptr) (x := tmp 0) ⟨x, hx, hd⟩ read hx
  rw [Nat.add_zero, which] at value
  cases value
  refine ⟨?_, pc, ap, fp⟩
  rw [tag, read_ap _ _ _ (by omega), show ((v.ap : Int) + -1).toNat = s.ap by omega]
  rw [← CellRef.read_ap0 mem s]
  exact hx

/-- Advance a dereferenced base by a fixed number of cells. -/
def payload (ptr : CellRef) (k : Nat) : List RefExpr :=
  [[.binOp .add (ptr.shift 1) (.imm k)]]

theorem payload_eval {mem : Memory} {s t : Registers} {ptr : CellRef} {p : Felt} (k : Nat)
    (read : ptr.read mem s = some p) (ap : t.ap = s.ap + 1) (fp : t.fp = s.fp) :
    evalRefs mem t (payload ptr k) = some [[p + Felt.ofNat' k]] := by
  simp [payload, evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval,
    CellRef.read_shift ap fp, read, Felt.ofInt_natCast]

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
  intro mem s u n vs hs run exit
  have size : Compiled.size ⟨fetch ptr :: dispatch :: tbl.map tableJump,
      (List.range sizes.length).map (branch ptr sizes tbl), 0, none⟩ = 2 * sizes.length := by
    rw [Compiled.size, codeSize_cons, codeSize_cons, codeSize_table]
    change 1 + (1 + 2 * tbl.length) = _
    omega
  simp only [size] at run exit ⊢
  obtain ⟨p, read, rfl⟩ := evalRefs_single_deref.mp hs.inputs
  obtain ⟨q, eq, k, hk, sel⟩ := hs.typed
  simp only [List.cons.injEq, and_true] at eq
  subst q
  obtain ⟨load, next⟩ := loaded_cons.mp hs.loaded
  obtain ⟨v, _, rfl, fetchStep, rest⟩ := run.stepAt (by simp only [InRange]; omega) exit valid load
  obtain ⟨tagValue, pc, ap, fp⟩ := fetch_sem fetchStep read sel
  change Loaded mem (s.pc + 1) _ at next
  rw [← pc] at next
  obtain ⟨loadJump, table⟩ := loaded_cons.mp next
  obtain ⟨t, _, rfl, jump, remaining⟩ :=
    rest.stepAt (by simp only [InRange]; omega) exit (show dispatch.valid = true by decide) loadJump
  obtain ⟨x, val, tpc, tap, tfp⟩ := jump
  change tag.read mem v = some x at val
  rw [tagValue] at val
  cases val
  have ap' : t.ap = s.ap + 1 := by simpa [dispatch, incApBy, ap] using tap
  have fp' := tfp.trans fp
  have pos : t.pc = s.pc + 2 * (sizes.length - k) := by
    rw [tpc]
    simp only [jumpTarget, ite_true, variantTag, ite_eq_right (show ¬sizes.length ≤ 2 by omega)]
    have b : v.pc < 2 ^ 65 := by have := hs.pcBound; omega
    rw [relJump_small b (by unfold longSelector; omega) (by unfold longSelector; omega)]
    unfold longSelector
    omega
  have choice : ((List.range sizes.length).map (branch ptr sizes tbl))[k]? =
      some (branch ptr sizes tbl k) := by simp [hk]
  by_cases zero : k = 0
  · subst k
    have outside : ¬ InRange s.pc (2 * sizes.length) t.pc := by simp only [InRange]; omega
    obtain ⟨rfl, rfl⟩ := remaining.stop outside
    exact ⟨0, _, _, choice, by simp [branch, Exit.pc, size, pos], ap', fp', rfl,
      payload_eval _ read ap' fp', p, rfl, hk, sel, rfl⟩
  · have j : sizes.length - 1 - k < tbl.length := by omega
    have inside : InRange s.pc (2 * sizes.length) t.pc := by simp only [InRange]; omega
    have loadTable := loaded_table j table
    change Loaded mem (v.pc + 1 + 2 * (sizes.length - 1 - k)) _ at loadTable
    rw [show v.pc + 1 + 2 * (sizes.length - 1 - k) = t.pc by omega] at loadTable
    obtain ⟨w, _, rfl, step, suffixRun⟩ := remaining.stepAt inside exit (tableJump_valid _) loadTable
    obtain ⟨off, hv, wpc, wap, wfp⟩ := step
    simp only [DerefOrImm.eval, Option.some.injEq] at hv
    subst hv
    have ap'' : w.ap = s.ap + 1 := by simpa [tableJump, incApBy, ap'] using wap
    have fp'' := wfp.trans fp'
    have goal : w.pc = (branch ptr sizes tbl k).exit.pc s.pc (2 * sizes.length) := by
      simp [wpc, jumpTarget, branch, zero, Exit.pc, pos, List.getD, j]
    have outside := hs.exitsOutside (branch ptr sizes tbl k)
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    simp only [size] at outside
    obtain ⟨rfl, rfl⟩ := suffixRun.stop (goal ▸ outside)
    refine ⟨k, _, _, choice, by rw [size]; exact goal, ?_, fp'', ?_, ?_, p, rfl, hk, sel, rfl⟩
    · simp [branch, zero, ap'']
    · simp [branch, zero]; rfl
    · simp only [branch, zero, ↓reduceIte]
      exact payload_eval _ read ap'' fp''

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
  intro mem s u n vs hs run exit
  have size : ∀ brs, Compiled.size ⟨[fetch ptr, choose T], brs, 0, none⟩ = 3 := by
    intro _
    rfl
  simp only [size] at run exit
  obtain ⟨p, read, rfl⟩ := evalRefs_single_deref.mp hs.inputs
  obtain ⟨q, eq, k, hk, sel⟩ := hs.typed
  simp only [List.cons.injEq, and_true] at eq
  subst q
  obtain ⟨load, next⟩ := loaded_cons.mp hs.loaded
  obtain ⟨v, _, rfl, fetchStep, rest⟩ := run.stepAt (by simp [InRange]) exit valid load
  obtain ⟨tagValue, pc, ap, fp⟩ := fetch_sem fetchStep read sel
  change Loaded mem (s.pc + 1) _ at next
  rw [← pc] at next
  obtain ⟨t, _, rfl, jump, remaining⟩ :=
    rest.stepAt (by simp only [InRange]; omega) exit
      (show (choose T).valid = true by rfl) (loaded_cons.mp next).1
  obtain ⟨x, val, zero, nonzero, tap, tfp⟩ := jump
  change tag.read mem v = some x at val
  rw [tagValue] at val
  cases val
  have ap' : t.ap = s.ap + 1 := by simpa [choose, incApBy, ap] using tap
  have fp' := tfp.trans fp
  change k < 2 at hk
  by_cases isZero : k = 0
  · subst k
    have pos := zero (by change variantTag 2 0 = 0; decide)
    change t.pc = v.pc + 2 at pos
    have outside : ¬ InRange s.pc 3 t.pc := by simp only [InRange]; omega
    obtain ⟨rfl, rfl⟩ := remaining.stop outside
    exact ⟨0, _, _, rfl, by simp only [size, Exit.pc]; omega, ap', fp', rfl,
      payload_eval _ read ap' fp', p, rfl, hk, sel, rfl⟩
  · have isOne : k = 1 := by omega
    subst k
    obtain ⟨_, hv, pos⟩ := nonzero (by change variantTag 2 1 ≠ 0; decide)
    simp only [DerefOrImm.eval, Option.some.injEq] at hv
    subst hv
    rw [pc] at pos
    have outside := hs.exitsOutside ⟨.jump 1 (T-1), 1, 2, payload ptr (variantOffset [a,b] 1)⟩
      (by simp)
    simp only [size, Exit.pc, ← pos] at outside
    obtain ⟨rfl, rfl⟩ := remaining.stop outside
    exact ⟨1, _, _, rfl, pos, ap', fp', rfl, payload_eval _ read ap' fp', p, rfl, hk, sel, rfl⟩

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
