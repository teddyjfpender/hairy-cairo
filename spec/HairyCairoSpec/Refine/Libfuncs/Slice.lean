import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.Libfuncs.ArrayRead
import HairyCairoSpec.Sierra.Libfuncs.Slice

/-! # Bounds-checked array access and slices

Upstream array.rs, cairo-lang-sierra-to-casm 2.19.6. Each success and
failure path range-checks one difference. They use opposite subtractions,
with one side shifted by one so no array can satisfy both arms. The branch
test is arbitrary. Array elements can occupy any positive number of cells.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Two dereferenced cells in one argument. -/
theorem inputPair {mem : Memory} {s : Registers} {r : RefExpr} {a b : CellRef}
    {rs : List RefExpr} {vs : List Value} (hr : r.asArray = some (a, b))
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ x y xs, a.read mem s = some x ∧ b.read mem s = some y ∧
      evalRefs mem s rs = some xs ∧ vs = [x, y] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  obtain ⟨x, y, hx, hy, rfl⟩ := RefExpr.eval_asArray hr hv
  exact ⟨x, y, xs, hx, hy, hxs, rfl⟩

/-- Skip multiplication by one, just as the reference builder does. -/
def scaleBy (n : Nat) (i out : CellRef) : Checks :=
  if n = 1 then [] else [times out i (.imm n)]

/-- Cell holding the rescaled index. -/
def scaled (n : Nat) (i out : CellRef) : CellRef := if n = 1 then i else out

theorem read_scaled {n : Nat} {i out : CellRef} {mem : Memory} {s : Registers} {x : Felt}
    (hi : i.read mem s = some x) (h : (scaleBy n i out).Holds mem s) :
    (scaled n i out).read mem s = some (x * Felt.ofNat' n) := by
  unfold scaleBy at h
  unfold scaled
  split at h
  · rename_i hn
    subst hn
    simp [show Felt.ofNat' 1 = 1 by decide, hi, Fin.mul_one]
  · rename_i hn
    simp only [hn, ↓reduceIte, ← Felt.ofInt_natCast]
    exact read_times h.1 hi rfl

/-- Entry-relative CASM of array_get. -/
def getChoice (n : Nat) (rc : CellRef) (k : Nat) (a b i : CellRef) : Choice :=
  let off := scaled n i (tmp 1)
  let d := if n = 1 then 1 else 2
  { start := diff (tmp 0) b (.deref a) :: scaleBy n i (tmp 1)
    flag := tmp d
    inc := true
    ok := ⟨[plus (tmp (d+1)) off (.imm 1),
            diff (tmp (d+2)) (tmp 0) (.deref (tmp (d+1))),
            atPtr (tmp (d+2)) rc k], [rcNext rc k, [.binOp .add a (.deref off)]]⟩
    fail := ⟨[diff (tmp (d+1)) off (.deref (tmp 0)),
              atPtr (tmp (d+1)) rc k], [rcNext rc k]⟩ }

/-- Range-check one difference on either arm. -/
def arrayGetImpl (n : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, arr, idx] => do
    let (rc, k) ← r.asBuffer
    let (a, b) ← arr.asArray
    let i ← idx.asDeref
    (getChoice n rc k a b i).build T (some (rc, k)) 1
  | _ => none

theorem arrayGetImpl_sound {n : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : arrayGetImpl n T ins = some c) : c.Implements (arrayGet n) ins := by
  unfold arrayGetImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, ⟨a, b⟩, ha, i, hi, h⟩ := h
  apply Choice.sound (sem := fun _ => arrayGet n) h
  intro mem s vs e start _ _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, y, vs, hx, hy, h₂, rfl⟩ := inputPair ha h₁
  obtain ⟨z, vs, hz, hvs, rfl⟩ := inputCell hi h₂
  cases hvs
  simp only [getChoice, Checks.Holds, and_true] at start ⊢
  have len := read_diff start.1 hy hx
  have off := read_scaled hz start.2
  constructor
  · rintro - ⟨h₀, h₁, h₂⟩
    have inc := read_plus h₀ off rfl
    rw [show Felt.ofInt 1 = 1 by decide] at inc
    have left := read_diff h₁ len inc
    have bound := check_bound e hp h₂ left
    refine ⟨[[p + Felt.ofInt k + 1], [x + z * Felt.ofNat' n]], ?_,
      p + Felt.ofInt k, x, y, z, rfl, Or.inl ⟨rfl, bound, rfl⟩⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, off]
  · rintro - ⟨h₀, h₁⟩
    have right := read_diff h₀ off len
    have bound := check_bound e hp h₁ right
    exact ⟨[[p + Felt.ofInt k + 1]], by simp [evalRefs, rcNext_eval hp],
      p + Felt.ofInt k, x, y, z, rfl, Or.inr ⟨rfl, bound, rfl⟩⟩

/-- Entry-relative CASM of array_slice, including the start offset calculation
only on the successful arm. -/
def sliceChoice (n : Nat) (rc : CellRef) (k : Nat) (a b i : CellRef) (len : DerefOrImm) :
    Choice :=
  let stop := scaled n (tmp 1) (tmp 2)
  let d := if n = 1 then 2 else 3
  let start := scaled n i (tmp (d+2))
  { start := diff (tmp 0) b (.deref a) :: plus (tmp 1) i len :: scaleBy n (tmp 1) (tmp 2)
    flag := tmp d
    inc := true
    ok := ⟨diff (tmp (d+1)) (tmp 0) (.deref stop) ::
           atPtr (tmp (d+1)) rc k :: scaleBy n i (tmp (d+2)),
           [rcNext rc k, [.binOp .add a (.deref start), .binOp .add a (.deref stop)]]⟩
    fail := ⟨[plus (tmp (d+1)) (tmp 0) (.imm 1),
              diff (tmp (d+2)) stop (.deref (tmp (d+1))),
              atPtr (tmp (d+2)) rc k], [rcNext rc k]⟩ }

/-- Build the slice of n-cell elements. The count may be immediate. -/
def arraySliceImpl (n : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, arr, idx, count] => do
    let (rc, k) ← r.asBuffer
    let (a, b) ← arr.asArray
    let i ← idx.asDeref
    let l ← count.asDerefOrImm
    (sliceChoice n rc k a b i l).build T (some (rc, k)) 1
  | _ => none

theorem arraySliceImpl_sound {n : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : arraySliceImpl n T ins = some c) : c.Implements (arraySlice n) ins := by
  unfold arraySliceImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, ⟨a, b⟩, ha, i, hi, l, hl, h⟩ := h
  apply Choice.sound (sem := fun _ => arraySlice n) h
  intro mem s vs e start _ _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, y, vs, hx, hy, h₂, rfl⟩ := inputPair ha h₁
  obtain ⟨z, vs, hz, h₃, rfl⟩ := inputCell hi h₂
  obtain ⟨w, vs, hw, hvs, rfl⟩ := inputOperand hl h₃
  cases hvs
  simp only [sliceChoice, Checks.Holds, and_true] at start ⊢
  have len := read_diff start.1 hy hx
  have stop := read_scaled (read_plus start.2.1 hz hw) start.2.2
  constructor
  · rintro - ⟨hd, hrc, hs⟩
    have beginCell := read_scaled hz hs
    have bound := check_bound e hp hrc (read_diff hd len stop)
    refine ⟨[[p + Felt.ofInt k + 1], [x + z * Felt.ofNat' n, x + (z+w) * Felt.ofNat' n]], ?_,
      p + Felt.ofInt k, x, y, z, w, rfl, Or.inl ⟨rfl, bound, rfl⟩⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, beginCell, stop]
  · rintro - ⟨hinc, hd, hrc⟩
    have inc := read_plus hinc len rfl
    rw [show Felt.ofInt 1 = 1 by decide] at inc
    have bound := check_bound e hp hrc (read_diff hd stop inc)
    exact ⟨[[p + Felt.ofInt k + 1]], by simp [evalRefs, rcNext_eval hp],
      p + Felt.ofInt k, x, y, z, w, rfl, Or.inr ⟨rfl, bound, rfl⟩⟩

/-- A box of a tuple occupies precisely its width in cells. -/
def spanFromTupleImpl (n : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let a ← r.asDeref
    linear [] [[.deref a, .binOp .add a (.imm n)]]
  | _ => none

theorem spanFromTupleImpl_sound {n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : spanFromTupleImpl n ins = some c) : c.Implements (spanFromTuple n) ins := by
  unfold spanFromTupleImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  apply linear_sound (sem := fun _ => spanFromTuple n) h
  intro mem s vs e _
  obtain ⟨x, vs, hx, hvs, rfl⟩ := inputCell ha e.inputs
  cases hvs
  refine ⟨[[x, x + Felt.ofNat' n]], ?_, rfl, x, rfl, rfl⟩
  simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, Felt.ofInt_natCast]

/-- The difference of two cells is zero precisely when they agree. -/
theorem delta_zero {x y : Felt} : x - y = 0 ↔ x = y := by
  have neutral : x - y + y = x := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_sub]
    have := x.isLt
    have := y.isLt
    simp only [PRIME_eq] at *
    omega
  exact diff_zero_iff neutral

/-- Check that a pair of pointers encloses exactly n cells. -/
def tupleFromSpanImpl (n : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [arr] => do
    let (a, b) ← arr.asArray
    let test : Test := ⟨[diff (tmp 0) b (.deref a), diff (tmp 1) (tmp 0) (.imm n)],
      tmp 1, [[.deref a]], []⟩
    test.build T
  | _ => none

theorem tupleFromSpanImpl_sound {n : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : tupleFromSpanImpl n T ins = some c) : c.Implements (tupleFromSpan n) ins := by
  unfold tupleFromSpanImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨a, b⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  apply Test.sound (sem := fun _ => tupleFromSpan n) h
  intro mem s vs e holds flag hf
  obtain ⟨x, y, vs, hx, hy, hvs, rfl⟩ := inputPair ha e.inputs
  cases hvs
  have hd := read_diff holds.2.1 (read_diff holds.1 hy hx) rfl
  rw [Felt.ofInt_natCast] at hd
  cases hf.symm.trans hd
  exact ⟨fun z => ⟨[[x]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hx],
    x, y, rfl, Or.inl ⟨rfl, delta_zero.mp z, rfl⟩⟩,
    fun nz => ⟨[], rfl, x, y, rfl, Or.inr ⟨rfl, fun he => nz (delta_zero.mpr he), rfl⟩⟩⟩

/-- Like pop_front but taking the box address from the end of the interval. -/
def arrayPopBackImpl (n : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [arr] => do
    let (a, b) ← arr.asArray
    let e := CellExpr.binOp .sub b (.imm n)
    let test : Choice := ⟨[diff (tmp 0) b (.deref a)], tmp 0, false,
      ⟨[], [[.deref a, e], [e]]⟩, ⟨[], [[.deref a, .deref b]]⟩⟩
    test.build T
  | _ => none

theorem arrayPopBackImpl_sound {n : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : arrayPopBackImpl n T ins = some c) : c.Implements (arrayPopBack n) ins := by
  unfold arrayPopBackImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨a, b⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  apply Choice.sound (sem := fun _ => arrayPopBack n) h
  intro mem s vs e holds flag hf
  obtain ⟨x, y, vs, hx, hy, hvs, rfl⟩ := inputPair ha e.inputs
  cases hvs
  have hd := read_diff holds.1 hy hx
  cases hf.symm.trans hd
  constructor
  · intro nz _
    refine ⟨[[x, y - Felt.ofNat' n], [y - Felt.ofNat' n]], ?_, x, y, rfl,
      Or.inl ⟨rfl, fun he => nz (delta_zero.mpr he.symm), rfl⟩⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, hy, Felt.ofInt_natCast]
  · intro z _
    exact ⟨[[x, y]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy],
      x, y, rfl, Or.inr ⟨rfl, (delta_zero.mp z).symm, rfl⟩⟩

end HairyCairoSpec.Refine
