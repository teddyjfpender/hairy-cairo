import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.Dictionary

/-! # Checking the three-cell dictionary and segment-arena records

All record fields refer to the memory of the actual execution. In
particular the negative offsets of the previous arena and entry cells
must be valid addresses. The separate history and allocation theorems
state the external conditions for abstract dictionary semantics.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem dict_address (p : Felt) {k : Nat} (bound : k < 2 ^ 15) :
    Dictionary.Address (p + Felt.ofInt k) (p.val + k) := by
  refine ⟨?_, by have := p.isLt; omega⟩
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)]
  simp

/-- Read a cell preceding a buffer pointer, retaining any static offset. -/
def lookBehind (dst ptr : CellRef) (k n : Nat) (inc : Bool) : Check :=
  ⟨dst, .doubleDeref ptr ((k : Int) - n), inc⟩

theorem read_behind {mem : Memory} {s : Registers} {x cell : CellRef} {p : Felt}
    {k n : Nat} {inc : Bool} (hp : cell.read mem s = some p)
    (check : (lookBehind x cell k n inc).Holds mem s) :
    n ≤ p.val + k ∧ ∃ v, x.read mem s = some v ∧ mem (p.val + k - n) = some v := by
  obtain ⟨v, hx, hv⟩ := check
  simp only [lookBehind, ResOperand.eval, hp, Option.bind_some, Casm.addr] at hv
  split at hv
  · cases hv
  · refine ⟨by omega, v, hx, ?_⟩
    rw [show p.val + k - n = ((p.val : Int) + (k - (n : Int))).toNat by omega]
    exact hv

/-- Allocate one segment and update its three arena fields. -/
def dictNewImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let (p, k) ← r.asBuffer
    if k + 2 < 2 ^ 15 then
      linear [
        lookBehind (tmp 0) p k 3 true,
        lookBehind (tmp 1) p k 2 true,
        lookBehind (tmp 2) p k 1 true,
        atPtr (tmp 0) p k,
        plus (tmp 3) (tmp 1) (.imm 1),
        atPtr (tmp 3) p (k+1),
        atPtr (tmp 2) p (k+2),
        times (tmp 4) (tmp 1) (.imm 3),
        plus (tmp 5) (tmp 0) (.deref (tmp 4))]
        [advance p k 3, [.doubleDeref (tmp 5) 0]]
    else none
  | _ => none

theorem dictNewImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : dictNewImpl ins = some c) : c.ImplementsH dictNew ins := by
  unfold dictNewImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨cell, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i bound
  apply linear_sound h
  intro mem s vs entry checks
  obtain ⟨p, _, hp, done, rfl⟩ := inputBuffer hr entry.inputs
  cases done
  obtain ⟨ri, rn, rf, wi, add, wn, wf, scale, start, -⟩ := checks
  obtain ⟨le, info, hi, hi'⟩ := read_behind hp ri
  obtain ⟨_, count, hn, hn'⟩ := read_behind hp rn
  obtain ⟨_, finalized, hf, hf'⟩ := read_behind hp rf
  have hs := read_plus start hi (read_times scale hn rfl)
  obtain ⟨ptr, found⟩ := Option.isSome_iff_exists.mp
    (entry.total (info + count * Felt.ofInt 3).val)
  have allocation : Dictionary.Allocation mem (p.val+k) info count finalized ptr := by
    refine ⟨le, hi', hn', hf', read_atPtr wi hp hi, ?_, ?_, found⟩
    · rw [Nat.add_assoc]
      exact read_atPtr wn hp (read_plus add hn rfl)
    · rw [Nat.add_assoc]
      exact read_atPtr wf hp hf
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3], [ptr]], ?_, rfl, p + Felt.ofInt k, p.val+k,
    info, count, finalized, ptr, rfl, dict_address p (by omega), allocation, rfl⟩
  have read := cell_at_offset (k := 0) hs found
  change CellExpr.eval mem s (.doubleDeref (tmp 5) 0) = some ptr at read
  simp only [evalRefs, List.mapM_cons, eval_advance _ _ hp]
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil]
  rw [read]
  rfl

/-- A dictionary access checks the actual key cell, reads the adjacent
previous value, and advances past the pending new value. -/
def dictGetImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref key]] => do
    let (p, k) ← r.asBuffer
    if k + 2 < 2 ^ 15 then
      linear [atPtr key p k] [advance p k 3, [.doubleDeref p (k+1 : Nat)]]
    else none
  | _ => none

theorem dictGetImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : dictGetImpl ins = some c) : c.ImplementsH dictGet ins := by
  unfold dictGetImpl at h
  split at h
  case h_2 => cases h
  rename_i r key
  obtain ⟨⟨cell, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i bound
  apply linear_sound h
  intro mem s vs entry checks
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hr entry.inputs
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell (c := key) rfl tail
  cases done
  obtain ⟨prev, found⟩ := Option.isSome_iff_exists.mp (entry.total (p.val+(k+1)))
  have opened : Dictionary.Open mem (p.val+k) x prev :=
    ⟨read_atPtr checks.1 hp hx, by rw [Nat.add_assoc]; exact found⟩
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3], [prev]], ?_, rfl, p + Felt.ofInt k, x, p.val+k,
    prev, rfl, dict_address p (by omega), opened, rfl⟩
  simp only [evalRefs, List.mapM_cons, eval_advance _ _ hp]
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil]
  rw [cell_at_offset hp found]
  rfl

/-- Finalization constrains the cell directly before the entry pointer. -/
def dictFinalizeImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref value]] => do
    let (p, k) ← r.asBuffer
    if k < 2 ^ 15 then linear [lookBehind value p k 1 false] [r] else none
  | _ => none

theorem dictFinalizeImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : dictFinalizeImpl ins = some c) : c.ImplementsH dictFinalize ins := by
  unfold dictFinalizeImpl at h
  split at h
  case h_2 => cases h
  rename_i r val
  obtain ⟨⟨cell, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i bound
  apply linear_sound h
  intro mem s vs entry checks
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hr entry.inputs
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell (c := val) rfl tail
  cases done
  obtain ⟨pos, _, value, found⟩ := read_behind hp checks.1
  cases hx.symm.trans value
  obtain ⟨v, _, first, _, eq⟩ := evalRefs_cons.mp entry.inputs
  cases eq
  exact ⟨[[p + Felt.ofInt k]], evalRefs_cons.mpr ⟨_, [], first, rfl, rfl⟩,
    rfl, p + Felt.ofInt k, x, p.val+k, rfl, dict_address p bound, ⟨pos, found⟩, rfl⟩

end HairyCairoSpec.Refine
