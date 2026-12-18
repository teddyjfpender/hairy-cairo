import HairyCairoSpec.Refine.Env
import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.System

/-! # Checking the CASM side of the Starknet System interface -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem Checks.holds_append {mem : Memory} {s : Registers} {xs ys : Checks}
    (h : (xs ++ ys).Holds mem s) : xs.Holds mem s ∧ ys.Holds mem s := by
  induction xs with
  | nil => exact ⟨trivial, h⟩
  | cons x xs ih =>
    obtain ⟨hx, hy⟩ := ih h.2
    exact ⟨⟨h.1, hx⟩, hy⟩

/-- One multi-cell result referenced directly in the System record. -/
def recordTuple (p : CellRef) (k : Nat) : Nat → RefExpr
  | 0 => []
  | n + 1 => .doubleDeref p k :: recordTuple p (k+1) n

/-- Group the response according to the ABI, preserving empty results as well. -/
def recordGroups (p : CellRef) (k : Nat) : List Nat → List RefExpr
  | [] => []
  | n :: ns => recordTuple p k n :: recordGroups p (k+n) ns

variable {mem : Memory} {s : Registers} {p : CellRef} {P : Felt}

theorem recordTuple_read (k n : Nat) (hp : p.read mem s = some P) (total : ∀ a, (mem a).isSome) :
    ∃ ys, ys.length = n ∧ Heap.Cells mem (P.val + k) ys ∧
      (recordTuple p k n).eval mem s = some ys := by
  induction n generalizing k with
  | zero => exact ⟨[], rfl, trivial, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (total (P.val + k))
    obtain ⟨ys, hlen, hys, he⟩ := ih (k+1)
    refine ⟨y :: ys, by simp [hlen], ⟨hy, by rw [Nat.add_assoc]; exact hys⟩, ?_⟩
    unfold RefExpr.eval at he
    simp [recordTuple, RefExpr.eval, List.mapM_cons, cell_at_offset hp hy, he]

theorem recordGroups_read (k : Nat) (widths : List Nat) (hp : p.read mem s = some P)
    (total : ∀ a, (mem a).isSome) :
    ∃ ys, ys.map List.length = widths ∧ Heap.Groups mem (P.val + k) ys ∧
      evalRefs mem s (recordGroups p k widths) = some ys := by
  induction widths generalizing k with
  | nil => exact ⟨[], rfl, trivial, rfl⟩
  | cons n ns ih =>
    obtain ⟨y, len, cells, read⟩ := recordTuple_read k n hp total
    obtain ⟨ys, hlen, hys, he⟩ := ih (k+n)
    refine ⟨y :: ys, by simp [len, hlen], ⟨cells, ?_⟩,
      evalRefs_cons.mpr ⟨y, ys, read, he, rfl⟩⟩
    rw [len, Nat.add_assoc]
    exact hys

/-- Updated gas, advanced System pointer and grouped result cells. -/
def syscallOuts (op : SystemCall) (p : CellRef) (k b : Nat) : List RefExpr :=
  [.doubleDeref p (k + op.request : Nat)] :: advance p k (op.cells b) ::
    recordGroups p (k + op.request + 2) (op.widths b)

/-- Write selector, gas and arguments. A final conditional jump reads
the actual failure flag from the same segment. -/
def syscallTest (op : SystemCall) (p : CellRef) (k : Nat) (gas : CellRef)
    (args : List CellRef) : Test :=
  { start := ⟨tmp 0, .imm op.selector, true⟩ :: atPtr (tmp 0) p k :: atPtr gas p (k+1) ::
      (writeCells p (k+2) false args ++ [atPtr (tmp 1) p (k + op.request + 1) true])
    flag := tmp 1
    zero := syscallOuts op p k 0
    nonzero := syscallOuts op p k 1 }

/-- Check actual input widths and both possible buffer extents. -/
def syscallFrameImpl (op : SystemCall) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | g :: r :: args => do
    let gas ← g.asDeref
    let (p, k) ← r.asBuffer
    let cells ← RefExpr.derefCells args.flatten
    if args.map List.length = op.inputs ∧
        k + op.request + 2 + max op.outputs.sum 2 ≤ 2 ^ 15 then
      (syscallTest op p k gas cells).build T
    else none
  | _ => none

theorem syscallOuts_result {op : SystemCall} {k : Nat} {gas flag : Felt}
    {args : List Value} {b : Nat} (hp : p.read mem s = some P) (total : ∀ a, (mem a).isSome)
    (addr : op.Address (P + Felt.ofInt k) (P.val + k))
    (input : op.InputAt mem (P.val + k) gas args)
    (hf : mem (P.val + k + op.request + 1) = some flag)
    (hb : b = if flag = 0 then 0 else 1) :
    Result mem s (syscallFrame op mem) b ([gas] :: [P + Felt.ofInt k] :: args)
      (syscallOuts op p k b) := by
  obtain ⟨updated, hg⟩ := Option.isSome_iff_exists.mp (total (P.val + (k + op.request)))
  obtain ⟨ys, widths, cells, reads⟩ :=
    recordGroups_read (k + op.request + 2) (op.widths b) hp total
  let reply : SystemCall.Reply := ⟨updated, flag, ys⟩
  have branch : b = reply.branch := hb
  have output : op.OutputAt mem (P.val + k) reply := by
    refine ⟨?_, hf, widths.trans (congrArg _ branch), ?_⟩
    · rw [Nat.add_assoc]
      exact hg
    · rw [Nat.add_assoc P.val k, Nat.add_assoc P.val]
      exact cells
  refine ⟨op.results (P + Felt.ofInt k) reply, ?_, gas, P + Felt.ofInt k, args, P.val + k,
    reply, rfl, addr, input, output, branch, rfl⟩
  unfold SystemCall.results
  rw [← branch]
  refine evalRefs_cons.mpr ⟨_, _, ?_, evalRefs_cons.mpr
    ⟨_, _, eval_advance k (op.cells b) hp, reads, rfl⟩, rfl⟩
  simp only [RefExpr.eval, List.mapM_cons, cell_at_offset hp hg]
  rfl

theorem syscallFrameImpl_sound {op : SystemCall} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : syscallFrameImpl op T ins = some c) : c.ImplementsH (syscallFrame op) ins := by
  unfold syscallFrameImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gas, hg, ⟨p, k⟩, hp, cells, hcells, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i limits
  apply Test.sound h
  intro mem s vs e checks flag hflag
  obtain ⟨g, rest, hg, tail, rfl⟩ := inputCell hg e.inputs
  obtain ⟨P, args, hp, vals, rfl⟩ := inputBuffer hp tail
  obtain ⟨_, _, _, he, widths⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨imm, sel, cost, rest⟩ := checks
  obtain ⟨written, last⟩ := Checks.holds_append rest
  have req : op.InputAt mem (P.val + k) g args := by
    refine ⟨widths, read_atPtr sel hp (read_imm imm), ?_, ?_⟩
    · rw [Nat.add_assoc]
      exact read_atPtr cost hp hg
    · rw [Nat.add_assoc]
      exact cells_of_writes hp (derefCells_read hcells (eval_flatten vals)) written
  have addr : op.Address (P + Felt.ofInt k) (P.val + k) := ⟨P, k, rfl, rfl, limits.2⟩
  have hf : mem (P.val + k + op.request + 1) = some flag := by
    rw [Nat.add_assoc P.val k, Nat.add_assoc P.val]
    exact read_atPtr last.1 hp hflag
  constructor
  · intro hz
    exact syscallOuts_result hp e.total addr req hf (by simp [hz])
  · intro hn
    exact syscallOuts_result hp e.total addr req hf (by simp [hn])

end HairyCairoSpec.Refine
