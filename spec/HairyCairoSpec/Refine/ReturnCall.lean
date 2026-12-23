import HairyCairoSpec.Refine.Runner
import HairyCairoSpec.Refine.Paths

/-! # Returning from the helper

The leading CALL saves fp and the next pc on the stack. The helper
executes exactly one RET, resuming at that saved pc. The tail of the
libfunc therefore starts with two additional inputs, in a frame whose
allocation pointer is two cells above the original one.
-/

namespace HairyCairoSpec.Refine.ReturnCall

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The first saved cell, relative to the tail's initial ap. -/
def savedFp : CellRef := ⟨.ap, -2⟩

/-- The return address, relative to the tail's initial ap. -/
def savedPc : CellRef := ⟨.ap, -1⟩

/-- The two saved cells and the adjusted invocation references. -/
def refs (ins : List RefExpr) : List RefExpr :=
  [.deref savedFp] :: [.deref savedPc] :: ins.map (RefExpr.shift 2)

/-- The exact two cells written by CALL. -/
def values (s : Registers) (vs : List Value) : List Value :=
  [Felt.ofNat' s.fp] :: [Felt.ofNat' (s.pc + 2)] :: vs

/-- The tail receives the saved registers, checked by the preamble, then
the original arguments. Its result must be the result of the whole libfunc. -/
def resume (sem : ExecSem) (s : Registers) (delta : Nat) : HeapSem := fun mem =>
  let source := sem ⟨mem, s.pc + delta⟩
  { branches := source.branches
    pre := fun xs => ∃ vs, xs = values s vs ∧ source.pre vs
    rel := fun b xs ys => source.rel b (xs.drop 2) ys }

/-- The range-check input moves by two ap increments. -/
def shiftRc (rc : Option (CellRef × Nat)) :=
  rc.map (fun (cell, k) => (cell.shift 2, k))

/-- Account for the two VM instructions and two extra words. -/
def branch (b : BranchImpl) : BranchImpl :=
  let exit := match b.exit with
    | .fallthrough => Exit.fallthrough
    | .jump pc off => .jump (2 + pc) off
  ⟨exit, 2 + b.apChange, .fixed (b.steps.upper + 2), b.outs⟩

/-- Only fixed lengths on each exit are admitted here. A branch may
never return to the helper, even through a relative displacement. -/
def safe (delta : Nat) (b : BranchImpl) : Bool :=
  (match b.steps with
   | .fixed _ => true
   | _ => false) &&
  match b.exit with
  | .fallthrough => true
  | .jump j off => -(2 ^ 64) ≤ 2 + (j : Int) + off && 2 + (j : Int) + off < delta

/-- The whole libfunc, indexed by the displacement to the helper. -/
def prepend (delta : Nat) (rc : Option (CellRef × Nat)) (tail : Compiled) : Compiled :=
  ⟨callInstr delta :: tail.code, tail.branches.map branch, tail.rcUses.upper, rc⟩

/-- Check code size, reference shift and jumps before wrapping a tail. -/
def build (delta : Nat) (rc : Option (CellRef × Nat)) (tail : Compiled) : Option Compiled :=
  if (callInstr delta).valid && tail.rcBase == shiftRc rc && 2 + tail.size < delta &&
    tail.branches.all (safe delta) then some (prepend delta rc tail) else none

theorem size (delta : Nat) (rc : Option (CellRef × Nat)) (tail : Compiled) :
    (prepend delta rc tail).size = 2 + tail.size := by
  simp only [prepend, Compiled.size, codeSize_cons, callInstr_size]

theorem target (b : BranchImpl) (start n : Nat) :
    (branch b).exit.pc start (2 + n) = b.exit.pc (start + 2) n := by
  simp only [branch]
  cases b.exit <;> simp [Exit.pc, Nat.add_assoc]

theorem exit_ne {delta : Nat} {b : BranchImpl} {pc n : Nat}
    (bounds : pc + delta < 2 ^ 64) (fits : 2 + n < delta) (h : safe delta b = true) :
    (branch b).exit.pc pc (2 + n) ≠ pc + delta := by
  rw [target]
  simp only [safe, Bool.and_eq_true] at h
  cases e : b.exit with
  | fallthrough => simp only [Exit.pc]; omega
  | jump j off =>
    have hb := h.2
    simp only [e, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Exit.pc, Felt.val_ofInt, PRIME_eq]
    omega

theorem count {delta : Nat} {b : BranchImpl} (h : safe delta b = true)
    (mem : Memory) (s v : Registers) :
    (branch b).steps.eval mem s = b.steps.eval mem v + 2 := by
  simp only [safe, Bool.and_eq_true] at h
  cases e : b.steps with
  | fixed n => simp [branch, e, StepCount.upper]
  | test _ _ _ | thenDo _ _ | fork _ _ _ => simp [e] at h

theorem refs_eval {mem : Memory} {s v : Registers} {ins : List RefExpr} {vs : List Value}
    (ap : v.ap = s.ap + 2) (fp : v.fp = s.fp) (hs : evalRefs mem s ins = some vs)
    (saveF : mem s.ap = some (Felt.ofNat' s.fp))
    (saveP : mem (s.ap + 1) = some (Felt.ofNat' (s.pc + 2))) :
    evalRefs mem v (refs ins) = some (values s vs) := by
  have hfp : savedFp.read mem v = some (Felt.ofNat' s.fp) := by
    rw [savedFp, read_ap _ _ _ (by omega), show ((v.ap : Int) + -2).toNat = s.ap by omega]
    exact saveF
  have hpc : savedPc.read mem v = some (Felt.ofNat' (s.pc + 2)) := by
    rw [savedPc, read_ap _ _ _ (by omega), show ((v.ap : Int) + -1).toNat = s.ap + 1 by omega]
    exact saveP
  have others := (evalRefs_shift ap fp ins (mem := mem)).trans hs
  refine evalRefs_cons.mpr ⟨_, _, ?_, evalRefs_cons.mpr ⟨_, _, ?_, others, rfl⟩, rfl⟩
  · simp [RefExpr.eval, CellExpr.eval, hfp]
  · simp [RefExpr.eval, CellExpr.eval, hpc]

set_option maxHeartbeats 600000 in
theorem contextual {kind : RetTarget} {delta : Nat} {rc : Option (CellRef × Nat)} {tail c : Compiled}
    {sem : ExecSem} {ins : List RefExpr} (h : build delta rc tail = some c)
    (proof : ∀ s : Registers, s.pc + delta < 2 ^ 64 → s.fp < 2 ^ 64 →
      ∀ mem (v t : Registers) n vs, v.fp = s.fp → kind.cells mem (s.pc + delta) →
      tail.Setting (resume sem s delta mem) (refs ins) mem v vs →
      RunIn mem (InRange v.pc tail.size) n v t → ¬ InRange v.pc tail.size t.pc →
      ∃ i outs, tail.Outcome (resume sem s delta mem) mem v t n vs i outs) :
    c.WithRet delta sem ins kind := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨valid, rcBase⟩, fits⟩, safeAll⟩ := ok
  cases h
  intro mem s t n vals hs cells bounded frame after run exit
  rw [size] at run exit
  obtain ⟨load, tailLoad⟩ := loaded_cons.mp hs.loaded
  rw [callInstr_size] at tailLoad
  have leave : t.pc ≠ s.pc := by
    intro eq
    exact exit (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨u, m, rfl, _, call, rest⟩ := run.first leave
  obtain ⟨saveF, saveP, pc, ap, _⟩ := call_step valid load call
  have uPc : u.pc = s.pc + delta := by
    rw [pc, Felt.ofInt_natCast, Felt.val_ofNat']
    simp only [PRIME_eq]; omega
  have resumePc : t.pc ≠ u.pc := fun e => exit (Or.inr ⟨⟨delta, kind⟩, rfl, e.trans uPc⟩)
  obtain ⟨v, len, rfl, retLoc, ret, remaining⟩ := rest.first resumePc
  have loaded : Loaded mem u.pc retInstr.words := by
    rcases retLoc with inside | ⟨_, hl⟩
    · unfold InRange at inside; omega
    · exact hl
  obtain ⟨vPc, vFp, vAp⟩ := call_ret valid load call hs.pcBound frame rfl loaded ret
  have shifted := vAp.trans ap
  have setting : tail.Setting (resume sem s delta mem) (refs ins) mem v (values s vals) := {
    loaded := by rw [vPc]; exact tailLoad
    pcBound := by omega
    apBound := by rw [vAp]; exact after (by rw [size]; omega) u call
    exitsOutside := by
      intro br member inside
      have out := hs.exitsOutside (branch br) (List.mem_map.mpr ⟨br, member, rfl⟩)
      rw [size, target] at out
      rw [vPc] at inside
      exact out ⟨by exact Nat.le_trans (by omega) inside.1, by simpa [Nat.add_assoc] using inside.2⟩
    inputs := refs_eval shifted vFp hs.inputs saveF saveP
    typed := ⟨vals, rfl, hs.typed⟩
    rc := by
      intro cell k eq p hp
      rw [rcBase] at eq
      obtain ⟨⟨cell₀, off⟩, input, eq⟩ := Option.map_eq_some_iff.mp eq
      cases eq
      rw [CellRef.read_shift shifted vFp] at hp
      have full := hs.rc cell₀ k input p hp
      have fits := tail.rcUses.eval_le_upper mem v
      exact fun j hj => full j (Nat.lt_of_lt_of_le hj (Nat.add_le_add_left fits k))
    total := hs.total }
  obtain ⟨m, w, hm, prefixRun, suffix, stopped⟩ := remaining.split (InRange v.pc tail.size)
  have outside : ¬ InRange v.pc tail.size w.pc := by
    rcases stopped with h | ⟨rfl, rfl⟩
    · exact h
    · intro inside
      unfold InRange at inside
      exact exit (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨i, outs, b, lookup, wpc, wap, wfp, steps, out, rel⟩ :=
    proof s bounded frame mem v w m (values s vals) vFp cells setting
      (prefixRun.mono fun _ hh => hh.1) outside
  have member := List.mem_of_getElem? lookup
  have allowed := safeAll b member
  have wPc : w.pc = (branch b).exit.pc s.pc (2 + tail.size) := by
    rw [target, ← vPc, wpc]
  have stop : ¬ helperPc mem s.pc (2 + tail.size) delta w.pc := by
    rcases hs.exitsOutside (branch b) (List.mem_map.mpr ⟨b, member, rfl⟩) with ex
    rw [size, ← wPc] at ex
    rintro (here | ⟨atHelper, _⟩)
    · exact ex here
    · exact exit_ne bounded fits allowed (wPc.symm.trans atHelper)
  obtain ⟨hn, rfl⟩ := suffix.stop stop
  refine ⟨i, outs, branch b, ?_, ?_, ?_, wfp.trans vFp, ?_, out, rel⟩
  · simp only [prepend, List.getElem?_map, lookup, Option.map_some]
  · rw [size]; exact wPc
  · simp [branch, wap, shifted, Nat.add_assoc]
  · rw [count allowed mem s v]; omega

/-- Most invocations do not use the recovered frame or static data. -/
theorem sound {delta : Nat} {rc : Option (CellRef × Nat)} {tail c : Compiled}
    {sem : ExecSem} {ins : List RefExpr} (h : build delta rc tail = some c)
    (proof : ∀ s : Registers, s.pc + delta < 2 ^ 64 → s.fp < 2 ^ 64 →
      tail.ImplementsH (resume sem s delta) (refs ins)) :
    c.WithRet delta sem ins := by
  apply contextual h
  intro s bounded frame mem v t n vs _ _
  exact proof s bounded frame mem v t n vs

end HairyCairoSpec.Refine.ReturnCall
