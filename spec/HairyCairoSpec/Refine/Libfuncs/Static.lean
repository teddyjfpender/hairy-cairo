import HairyCairoSpec.Refine.Libfuncs.Runner
import HairyCairoSpec.Sierra.Libfuncs.Static

/-! # CALLs that recover a local or a constant pointer

See cairo-lang-sierra-to-casm 2.19.6, invocations/boxing.rs and
invocations/const_type.rs. The local pointer uses the saved fp and a
signed offset. The constant pointer uses the saved pc and points into
the loaded bytecode. No allocator or segment freshness is assumed.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra ReturnCall

/-- Consecutive frame-relative cells, including negative offsets. -/
def fpCells (start : Int) : Nat → RefExpr
  | 0 => []
  | n + 1 => .deref ⟨.fp, start⟩ :: fpCells (start + 1) n

theorem fpCells_shift (k : Int) (n : Nat) :
    RefExpr.shift 2 (fpCells k n) = fpCells k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change _ :: RefExpr.shift 2 (fpCells (k+1) n) = _ :: fpCells (k+1) n
    rw [ih]
    rfl

theorem fpCells_read {mem : Memory} {s : Registers} {start : Int} {n : Nat} {xs : Value}
    (h : (fpCells start n).eval mem s = some xs) :
    (0 < n → 0 ≤ (s.fp : Int) + start) ∧
      Heap.Cells mem ((s.fp : Int) + start).toNat xs := by
  induction n generalizing start xs with
  | zero =>
    change some [] = some xs at h
    cases h
    exact ⟨by omega, trivial⟩
  | succ n ih =>
    simp only [fpCells, RefExpr.eval, List.mapM_cons, CellExpr.eval, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, ht, rfl⟩ := h
    change (addr s.fp start).bind mem = some v at hv
    have ok : 0 ≤ (s.fp : Int) + start := by
      by_cases bad : 0 ≤ (s.fp : Int) + start
      · exact bad
      simp [addr, show (s.fp : Int) + start < 0 by omega] at hv
    rw [addr_eq ok, Option.bind_some] at hv
    have tail := (ih ht).2
    rw [show ((s.fp : Int) + (start + 1)).toNat = ((s.fp : Int) + start).toNat + 1 by omega] at tail
    exact ⟨fun _ => ok, hv, tail⟩

/-- The pointer relative to the saved frame. -/
def framePointer (start : Int) : CellExpr :=
  if start = 0 then .deref savedFp else .binOp .add savedFp (.imm start)

theorem framePointer_eval {mem : Memory} {s v : Registers} {start : Int}
    (read : savedFp.read mem v = some (Felt.ofNat' s.fp))
    (frame : s.fp < 2 ^ 64) (_bounded : start < 2 ^ 15) (ok : 0 ≤ (s.fp : Int) + start) :
    (framePointer start).eval mem v =
      some (Felt.ofNat' ((s.fp : Int) + start).toNat) := by
  by_cases hs : start = 0
  · simp [framePointer, hs, CellExpr.eval, read]
  simp only [framePointer, ite_eq_right hs, CellExpr.eval, read, DerefOrImm.eval, Option.bind_some]
  apply congrArg some
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofNat', Felt.val_ofInt, PRIME_eq]
  omega

/-- Obtain the address of a nonempty tuple of local cells. -/
def localBoxImpl (delta n : Nat) (ins : List RefExpr) : Option Compiled := do
  let [(.deref c) :: _] := ins | none
  guard (0 < n && c.offset < 2 ^ 15 && ins == [fpCells c.offset n])
  let tail ← linear [] [[framePointer c.offset]]
  ReturnCall.build delta none tail

theorem localBoxImpl_sound {delta n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : localBoxImpl delta n ins = some c) :
    c.WithRet delta (intoBox n).atRun ins := by
  unfold localBoxImpl at h
  split at h
  case h_2 => cases h
  rename_i cell more
  simp only [guard, Option.bind_eq_bind] at h
  split at h
  case isFalse => cases h
  rename_i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨positive, bounded⟩, shape⟩ := ok
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, tail, wrap⟩ := Option.bind_eq_some_iff.mp rest
  apply ReturnCall.contextual wrap
  intro s _ frame mem v t m vs fp _ hs run exit
  apply linear_at tail hs run exit
  intro e _
  obtain ⟨_, rfl, xs, rfl, len⟩ := e.typed
  obtain ⟨read, _, args⟩ := saved_inputs e.inputs
  rw [shape, List.map_cons, List.map_nil, fpCells_shift] at args
  obtain ⟨ys, _, vals, empty, eq⟩ := evalRefs_cons.mp args
  cases empty
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl, _⟩ := eq
  obtain ⟨nonneg, cells⟩ := fpCells_read vals
  rw [fp] at nonneg cells
  let addr := ((s.fp : Int) + cell.offset).toNat
  have ptr := framePointer_eval read frame bounded (nonneg positive)
  refine ⟨[[Felt.ofNat' addr]], ?_, rfl, xs, _, rfl, rfl, ?_, by omega⟩
  · simp [evalRefs, RefExpr.eval, ptr, addr]
  · unfold Heap.read
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (show addr < PRIME by unfold addr; rw [PRIME_eq]; omega),
      ← len]
    exact cells.readFrom

/-- Constant segments are part of the loaded bytecode. -/
theorem loaded_cells {mem : Memory} {base : Nat} {words : List Int}
    (h : Loaded mem base words) : Heap.Cells mem base (words.map Felt.ofInt) := by
  induction words generalizing base with
  | nil => exact trivial
  | cons w ws ih =>
    obtain ⟨head, tail⟩ := (Loaded.append (ws := [w]) (vs := ws)).mp h
    exact ⟨head 0 (by simp), ih tail⟩

/-- The static segment begins with a RET. The saved pc is two words
after the call. The addition therefore uses delta + skip - 1. -/
def staticBoxImpl (delta skip : Nat) (ins : List RefExpr) : Option Compiled := do
  guard ins.isEmpty
  let tail ← linear [pricePointer (delta + skip)] [[.deref (tmp 0)]]
  ReturnCall.build delta none tail

theorem staticBoxImpl_sound {delta skip : Nat} {ins : List RefExpr} {c : Compiled}
    (h : staticBoxImpl delta skip ins = some c) (words : List Int) :
    c.WithRet delta (constBox words).atRun ins (.constant skip words) := by
  unfold staticBoxImpl at h
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, tail, wrap⟩ := Option.bind_eq_some_iff.mp rest
  apply ReturnCall.contextual wrap
  intro s _ _ mem v t m vs _ data hs run exit
  apply linear_at tail hs run exit
  intro e checks
  obtain ⟨_, rfl, typed⟩ := e.typed
  subst typed
  have ptr := read_pricePointer (saved_inputs e.inputs).2.1 checks.1
  rw [show s.pc + (delta + skip) + 1 = s.pc + delta + 1 + skip by omega] at ptr
  obtain ⟨bounded, payload⟩ := data
  let addr := s.pc + delta + 1 + skip
  refine ⟨[[Felt.ofNat' addr]], ?_, rfl, rfl, _, rfl, ?_⟩
  · simp [evalRefs, RefExpr.eval, CellExpr.eval, ptr, addr]
  · have cells := (loaded_cells payload).readFrom
    rw [List.length_map] at cells
    unfold Heap.read
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (show addr < PRIME by unfold addr; rw [PRIME_eq]; omega)]
    exact cells

end HairyCairoSpec.Refine
