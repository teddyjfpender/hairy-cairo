import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.Libfuncs.Array
import HairyCairoSpec.Refine.Libfuncs.Box
import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Memory-backed records

Upstream bitwise.rs, pedersen.rs, poseidon.rs and boxing.rs
in cairo-lang-sierra-to-casm 2.19.6 use the same pattern of consecutive
assertions. Each equation pins a cell to an input value. For a builtin
the result cells follow the inputs. For a box the output is the address
at which the input cells have been established.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Consecutive writes. Only the first assertion may need to reserve a
fresh ap cell for a pointer provided by an allocation hint. -/
def writeCells (ptr : CellRef) (k : Nat) (inc : Bool) : List CellRef → Checks
  | [] => []
  | c :: cs => atPtr c ptr k inc :: writeCells ptr (k+1) false cs

theorem cells_of_writes {mem : Memory} {s : Registers} {p : CellRef} {P : Felt}
    {k : Nat} {inc : Bool} {cs : List CellRef} {xs : Value}
    (hp : p.read mem s = some P) (hc : cs.mapM (CellRef.read mem s) = some xs)
    (h : (writeCells p k inc cs).Holds mem s) : Heap.Cells mem (P.val + k) xs := by
  induction cs generalizing k inc xs with
  | nil => cases hc; exact trivial
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hc
    obtain ⟨x, hx, xs, hxs, rfl⟩ := hc
    refine ⟨read_atPtr h.1 hp hx, ?_⟩
    rw [Nat.add_assoc]
    exact ih hxs h.2

/-- The cells of a dereferenced tuple, including the source values. -/
theorem derefCells_read {mem : Memory} {s : Registers} {r : RefExpr} {xs : Value}
    {cs : List CellRef} (h : r.derefCells = some cs) (hv : r.eval mem s = some xs) :
    cs.mapM (CellRef.read mem s) = some xs := by
  induction r generalizing cs xs with
  | nil =>
    simp [RefExpr.derefCells] at h
    subst cs
    exact hv
  | cons e r ih =>
    simp only [RefExpr.derefCells, List.mapM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c, hc, cells, hcs, rfl⟩ := h
    cases e <;> cases hc
    simp only [RefExpr.eval, List.mapM_cons, CellExpr.eval, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨x, hx, vs, hvs, rfl⟩ := hv
    simp [List.mapM_cons, hx, ih hcs hvs]

/-- For the empty tuple the address is one. Otherwise the first write
reserves the address supplied by AllocConstantSize. -/
def boxChecks : List CellRef → Checks
  | [] => [⟨tmp 0, .imm 1, true⟩]
  | c :: cs => writeCells (tmp 0) 0 true (c :: cs)

/-- Box the declared number of cells. -/
def intoBoxImpl (n : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let cells ← r.derefCells
    if cells.length = n then linear (boxChecks cells) [[.deref (tmp 0)]] else none
  | _ => none

theorem intoBoxImpl_sound {n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : intoBoxImpl n ins = some c) : c.ImplementsH (intoBox n) ins := by
  unfold intoBoxImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨cells, hc, hb⟩ := Option.bind_eq_some_iff.mp h
  split at hb
  case isFalse => cases hb
  rename_i hn
  subst n
  apply linear_sound hb
  intro mem s vs e checks
  obtain ⟨xs, rest, hxs, tail, rfl⟩ := evalRefs_cons.mp e.inputs
  cases tail
  have len := derefCells_eval hc hxs
  have vals := derefCells_read hc hxs
  cases cells with
  | nil =>
    have hp := read_imm checks.1
    rw [show Felt.ofInt 1 = 1 by decide] at hp
    have empty : xs = [] := List.eq_nil_of_length_eq_zero len
    subst xs
    exact ⟨[[1]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hp],
      rfl, [], 1, rfl, rfl, rfl, fun _ => rfl⟩
  | cons c cs =>
    obtain ⟨p, hptr⟩ := Option.isSome_iff_exists.mp (e.total s.ap)
    have hp : (tmp 0).read mem s = some p := (CellRef.read_ap0 mem s).trans hptr
    have stored := cells_of_writes (k := 0) (inc := true) hp vals checks
    have read : Heap.read mem p (c :: cs).length = some xs := by
      rw [← len]
      exact stored.readFrom
    exact ⟨[[p]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hp],
      rfl, xs, p, rfl, rfl, read, by simp⟩

/-- A sequence of separate one-cell arguments. -/
theorem singleCells_read {mem : Memory} {s : Registers} {rs : List RefExpr}
    {cs : List CellRef} {vs : List Value} (h : rs.mapM RefExpr.asDeref = some cs)
    (hv : evalRefs mem s rs = some vs) :
    ∃ xs, vs = singles xs ∧ xs.length = cs.length ∧ cs.mapM (CellRef.read mem s) = some xs := by
  induction rs generalizing cs vs with
  | nil =>
    cases h
    cases hv
    exact ⟨[], rfl, rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨c, hc, cells, hcs, rfl⟩ := h
    obtain ⟨x, rest, hx, tail, rfl⟩ := inputCell hc hv
    obtain ⟨xs, rfl, len, hxs⟩ := ih hcs tail
    exact ⟨x :: xs, rfl, by simp [len], by simp [List.mapM_cons, hx, hxs]⟩

/-- One output per lane, with no copy instructions. -/
def laneRefs (p : CellRef) (k : Nat) : Nat → List RefExpr
  | 0 => []
  | n + 1 => [.doubleDeref p k] :: laneRefs p (k+1) n

theorem cell_at_offset {mem : Memory} {s : Registers} {p : CellRef} {P x : Felt} {k : Nat}
    (hp : p.read mem s = some P) (h : mem (P.val + k) = some x) :
    (CellExpr.doubleDeref p k).eval mem s = some x := by
  simp only [CellExpr.eval, hp, Option.bind_some, addr_eq (show 0 ≤ (P.val : Int) + k by omega)]
  rwa [show ((P.val : Int) + k).toNat = P.val + k by omega]

theorem laneRefs_read {mem : Memory} {s : Registers} {p : CellRef} {P : Felt} (n k : Nat)
    (hp : p.read mem s = some P) (total : ∀ a, (mem a).isSome) :
    ∃ ys, ys.length = n ∧ Heap.Cells mem (P.val + k) ys ∧
      evalRefs mem s (laneRefs p k n) = some (singles ys) := by
  induction n generalizing k with
  | zero => exact ⟨[], rfl, trivial, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (total (P.val + k))
    obtain ⟨ys, hlen, hys, he⟩ := ih (k+1)
    refine ⟨y :: ys, by simp [hlen], ⟨hy, by rw [Nat.add_assoc]; exact hys⟩, ?_⟩
    have hv : RefExpr.eval mem s [.doubleDeref p k] = some [y] := by
      simp [RefExpr.eval, cell_at_offset hp hy]
    exact evalRefs_cons.mpr ⟨_, _, hv, he, rfl⟩

/-- Assert each operand and defer the result reads from the builtin segment. -/
def builtinImpl (op : Builtin) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [] => none
  | r :: rs => do
    let (p, k) ← r.asBuffer
    let cells ← rs.mapM RefExpr.asDeref
    if cells.length = op.inputs ∧ k + op.width ≤ 2 ^ 15 then
      linear (writeCells p k false cells)
        ([.binOp .add p (.imm ((k + op.width : Nat) : Int))] :: laneRefs p (k + op.inputs) op.outputs)
    else none

theorem builtinImpl_sound {op : Builtin} {ins : List RefExpr} {c : Compiled}
    (h : builtinImpl op ins = some c) : c.ImplementsH (builtin op) ins := by
  unfold builtinImpl at h
  split at h
  case h_1 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, k⟩, hr, cells, hc, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i good
  apply linear_sound h
  intro mem s vs e checks
  obtain ⟨ptr, rest, hp, tail, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨xs, rfl, len, vals⟩ := singleCells_read hc tail
  have args := cells_of_writes hp vals checks
  obtain ⟨ys, n, stored, outputs⟩ := laneRefs_read op.outputs (k + op.inputs) hp e.total
  refine ⟨[ptr + Felt.ofInt k + Felt.ofNat' op.width] :: singles ys, ?_, rfl,
    ptr + Felt.ofInt k, xs, ys, rfl, rfl, len.trans good.1, n, ptr, k, good.2, rfl, args, ?_⟩
  · refine evalRefs_cons.mpr ⟨_, _, ?_, outputs, rfl⟩
    rw [Felt.add_assoc', ← Felt.ofInt_add_nat]
    exact evalRefs_buffer hp
  · rw [Nat.add_assoc]
    exact stored

end HairyCairoSpec.Refine
