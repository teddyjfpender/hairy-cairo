import HairyCairoChecker.Source.SplitLaw
import HairyCairoChecker.Source.RangeRun
import HairyCairoSpec.Source.GuaranteeSource

/-!
# What every run of the caller of the split has checked

`main` of `bounded_guarantees` calls the split twice. The run of the caller contains both runs of the callee, with
all their range checks, and the second call gets the pointer that the first one returned. So every returning run
has sixteen checked cells, which are contiguous if the pointer does not wrap.
-/

namespace HairyCairoChecker.Source.CallerLaw

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Source.GuaranteeSource
open HairyCairoChecker HairyCairoChecker.V1 RangeRun

/-- No early RET marker on the caller path through the two calls. -/
def ready (A : Annot) : Bool :=
  (List.range 9).all fun j => !Automatic.atReturn A (1 + (37 + j))

/-- Two eight-cell segments. The machine advances a field pointer, so no
initial pointer bound or nonwrapping assumption is implicit here. -/
def readCells (mem : Memory) (rc : Felt) : Option (List Nat) := do
  return (← SplitLaw.readCells mem rc) ++ (← SplitLaw.readCells mem (rc + 8))

variable {A : Annot} {mem : Memory} {base : Nat} {s t u : Registers}
  {live : Registers → Prop} {rc : Felt}

private structure Program (A : Annot) (mem : Memory) (base : Nat) (t : Registers) : Prop where
  loaded : Loaded mem base CompiledSplit.words
  bound : base + 63 < 2^64
  split : CompiledSplit.ready A
  caller : ready A
  last : A.RetPc base t.pc

private theorem Program.distinct {o : Nat} (p : Program A mem base t)
    (pos : s.pc = base + o) (lo : 37 ≤ o) (hi : o ≤ 45) : s ≠ t := by
  rintro rfl
  have h := List.all_eq_true.mp p.caller (o - 37) (List.mem_range.mpr (by omega))
  have ret := p.last
  rw [pos] at ret
  have endPc : A.RetPc 1 (1 + o) := by
    simpa only [Annot.RetPc, Nat.add_left_cancel_iff] using ret
  rw [Nat.add_sub_of_le lo, (Automatic.atReturn_iff _ _).mpr endPc] at h
  contradiction

-- Split exactly when the child frame is at a return. If the trace were
-- exhausted earlier, toReturn would force the same child frame at its end,
-- contradicting the strictly smaller caller frame there.
private theorem resumed {x : Felt} (p : Program A mem base t) (h : Tail A mem base live s t)
    (start : s.pc = base + 7) (params : (paramCells 2).eval mem s = some [rc, x])
    (inner : t.fp < s.fp) :
    ∃ u v, SplitLaw.Conclusion mem s u rc x ∧ Step mem u v ∧ Tail A mem base live v t := by
  obtain ⟨_, path⟩ := h.steps
  obtain ⟨_, u, _, front, rest, cut⟩ :=
    path.split (fun w => ¬ (A.RetPc base w.pc ∧ w.fp = s.fp))
  have ret : A.RetPc base u.pc := by
    rcases cut with step | ⟨rfl, -⟩
    · exact (Classical.not_not.mp step).1
    · exact p.last
  have law := SplitLaw.toReturn p.split p.loaded start params (h.ap 0 s (.done _))
    front (fun _ h => h.1) ret (fun _ _ i c run => h.rc _ _ i c (run.mono (fun _ a => a.2)))
  have tail := h.after (front.mono (fun _ a => a.2)) rest
  have ne : u ≠ t := fun eq => (Nat.ne_of_lt inner) (eq ▸ law.fp)
  obtain ⟨v, step, afterRet⟩ := tail.next ne
  exact ⟨u, v, law, step, afterRet⟩

private theorem invoke {o : Nat} {k : Int} {x : Felt}
    (p : Program A mem base t) (h : Tail A mem base live s t)
    (pos : s.pc = base + o) (lo : 37 ≤ o) (hi : o ≤ 45)
    (sl : Slice CompiledSplit.words o (callInstr k).words) (jump : (o : Int) + k = 7)
    (frame : s.fp = t.fp) (stack : s.fp ≤ s.ap)
    (params : (stackRef 2).eval mem s = some [rc, x]) :
    SplitLaw.readCells mem rc = some (SplitLaw.cells x.val) ∧
    ∃ v, Tail A mem base live v t ∧ v.pc = s.pc + 2 ∧ v.fp = t.fp ∧
      v.fp ≤ v.ap ∧ (stackRef 1).eval mem v = some [rc + 8] := by
  obtain ⟨w, call, rest⟩ := h.next (p.distinct pos lo hi)
  have load : Loaded mem s.pc (callInstr k).words := by rw [pos]; exact Loaded.slice p.loaded sl
  have valid : (callInstr k).valid := by rfl
  obtain ⟨_, _, pc, ap, fp⟩ := call_step valid load call
  have bound := p.bound
  have start : w.pc = base + 7 := by
    rw [pc, pos]
    apply exit_jump_pc (by omega) (by omega)
    omega
  have args : (paramCells 2).eval mem w = some [rc, x] := (paramCells_eval fp 2).trans params
  obtain ⟨u, v, split, ret, tail⟩ := resumed p rest start args (by omega)
  have lastPc : u.pc = base + 36 := by rw [split.pc, start]
  have last : Loaded mem u.pc retInstr.words := by
    rw [lastPc]
    exact Loaded.slice p.loaded (by unfold Slice; decide +kernel)
  have small := h.ap 0 s (.done _)
  obtain ⟨rpc, rfp, rap⟩ := call_ret valid load call (by omega) (by omega) split.fp last ret
  refine ⟨split.range, v, tail, rpc, rfp.trans frame, ?_, (stackRef_eval_ap rap 1).trans split.stack⟩
  rw [rap, split.ap, rfp]
  omega


-- Each caller site pushes one literal above the current range pointer.
private theorem nested {o : Nat} {k n : Int}
    (p : Program A mem base t) (h : Tail A mem base live s t)
    (pos : s.pc = base + o) (lo : 37 ≤ o) (hi : o ≤ 43)
    (literal : Slice CompiledSplit.words o (push (.imm n)).words)
    (call : Slice CompiledSplit.words (o+2) (callInstr k).words)
    (jump : ((o + 2 : Nat) : Int) + k = 7)
    (frame : s.fp = t.fp) (stack : s.fp ≤ s.ap)
    (ptr : CellRef.read mem s ⟨.ap,-1⟩ = some rc) :
    SplitLaw.readCells mem rc = some (SplitLaw.cells (Felt.ofInt n).val) ∧
    ∃ v, Tail A mem base live v t ∧ v.pc = base + (o+4) ∧ v.fp = t.fp ∧
      v.fp ≤ v.ap ∧ CellRef.read mem v ⟨.ap,-1⟩ = some (rc + 8) := by
  obtain ⟨w, z, afterPush, pc, ap, fp, value, same⟩ :=
    h.pushed (p.distinct pos lo (by omega)) (by rw [pos]; exact Loaded.slice p.loaded literal) (by rfl)
  obtain rfl : Felt.ofInt n = z := Option.some.inj same
  have here : w.pc = base + (o+2) := by
    change w.pc = s.pc + 2 at pc
    omega
  have params : (stackRef 2).eval mem w = some [rc, Felt.ofInt n] := by
    have pointer : CellRef.read mem w ⟨.ap,-2⟩ = some rc :=
      (read_moved ap fp (by decide)).trans ptr
    change RefExpr.eval mem w [.deref ⟨.ap,-2⟩, .deref ⟨.ap,-1⟩] = _
    simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, pointer, value]
  obtain ⟨cells, v, tail, next, back, height, out⟩ := invoke p afterPush here
    (by omega) (by omega) call jump (fp.trans frame) (by omega) params
  change RefExpr.eval mem v [.deref ⟨.ap,-1⟩] = some [rc + 8] at out
  simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, Option.bind_eq_some_iff] at out
  exact ⟨cells, v, tail, by omega, back, height, out⟩

/-- Every returning caller run reads all sixteen physical cells, in the
order specified by the source. No choice of hint witnesses is assumed. -/
theorem runs {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report} {f : SFunc}
    (code : c.bytecode.toList = CompiledSplit.words)
    (layout : CompiledSplit.ready (annotOf p c cert md r.envs))
    (caller : ready (annotOf p c cert md r.envs))
    (run : Automatic.Run p c cert md r f [[rc]] mem base s t)
    (start : s.pc = base + 37) : readCells mem rc = some Call.caller.rangeCells := by
  let A := annotOf p c cert md r.envs
  have size := run.bound
  rw [← Array.length_toList, code] at size
  have program : Program A mem base t := ⟨code ▸ run.loaded, size, layout, caller, run.ret⟩
  obtain ⟨enabled, _, trace, ap, builtin⟩ := run.trace
  have path : Tail A mem base (A.Live mem enabled base s.fp) s t :=
    ⟨⟨_, trace⟩, ap, builtin⟩
  have input := run.params
  change RefExpr.eval mem s [.deref ⟨.fp,-3⟩] = some [rc] at input
  simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, Option.bind_eq_some_iff] at input
  obtain ⟨w, z, rest, pc, ap, fp, pointer, same⟩ :=
    path.pushed (v := .deref ⟨.fp,-3⟩) (program.distinct start (by decide) (by decide))
      (by rw [start]; exact Loaded.slice program.loaded (by unfold Slice; decide +kernel)) (by decide)
  obtain rfl : z = rc := Option.some.inj (same.symm.trans input)
  have here : w.pc = base + 38 := by rw [pc, start]; rfl
  have firstFrame := run.frame
  obtain ⟨left, v, last, atSecond, vf, va, next⟩ :=
    nested (n := sample.val) (k := -33) program rest here (by decide) (by decide)
      (by unfold Slice; decide +kernel) (by unfold Slice; decide +kernel) (by decide)
      (fp.trans run.fp.symm) (by omega) pointer
  have right := (nested (n := 0) (k := -37) program last atSecond (by decide) (by decide)
    (by unfold Slice; decide +kernel) (by unfold Slice; decide +kernel) (by decide)
    vf va next).1
  unfold readCells
  rw [left, right]
  rfl

/-- When advancing the pointer by eight does not wrap, the two observed
blocks are exactly the ordinary contiguous interval of sixteen cells. -/
theorem contiguous (mem : Memory) (rc : Felt) (small : rc.val + 8 < PRIME) :
    readCells mem rc = (List.range 16).mapM fun j => (mem (rc.val + j)).map Fin.val := by
  have next : (rc + 8).val = rc.val + 8 := Felt.val_add_of_lt small
  simp only [readCells, SplitLaw.readCells, next, show 16 = 8 + 8 by decide, List.range_add,
    List.mapM_append, List.mapM_map, Function.comp_def, Nat.add_assoc]

/-- An arbitrary field pointer still gives two disjoint physical blocks,
including when the address in the second call wrapped in the field. -/
theorem disjoint (rc : Felt) (i j : Fin 8) :
    rc.val + i.val ≠ (rc + 8).val + j.val := by
  rw [Felt.val_add]
  change rc.val + i.val ≠ (rc.val + 8) % PRIME + j.val
  have hp : 16 < PRIME := by decide
  by_cases h : rc.val + 8 < PRIME
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
    omega

end HairyCairoChecker.Source.CallerLaw
