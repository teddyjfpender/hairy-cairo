import HairyCairoSpec.Refine.Libfuncs.BoxedEnum

/-! # Binary dispatch for Sierra 1.10

A hint chooses the direction at each fork. Every successful path ends
with an assertion on the *original selector*, rebased over all temporary
cells. The proof uses neither the value of the hint nor its threshold.
The control-flow argument applies to arbitrary finite trees.
-/

namespace HairyCairoSpec.Refine.EnumTree

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A dispatch tree, with the physically earlier (higher-index) child first. -/
inductive Tree where
  /-- The selector assertion for a specific variant. -/
  | leaf (k : Nat)
  /-- A hint compares the selector with the selector of the last lower variant. -/
  | fork (lastLower : Nat) (upper lower : Tree)

/-- Balanced tree over a range of variants. Generation is outside the trust base.
The checker validates the leaf addresses and branch order before exposing a result. -/
def generate (lo count : Nat) : Tree :=
  if count < 2 then .leaf lo
  else
    let half := count / 2
    .fork (lo + half - 1) (generate (lo + half) (count - half)) (generate lo half)
termination_by count

/-- A leaf's variant index, relative instruction address and consumed AP cells. -/
structure Row where
  /-- Variant index. -/
  k : Nat
  /-- Word offset of the selector assertion. -/
  pc : Nat
  /-- Number of temporaries, including a possible boxed selector. -/
  depth : Nat
  deriving DecidableEq

/-- The size of a subtree in words. A nonzero variant ends in a separate jump. -/
def Tree.size : Tree → Nat
  | .leaf k => if k = 0 then 2 else 4
  | .fork _ up low => 2 + up.size + low.size

/-- Branch rows are in Sierra order, independently of their physical order. -/
def Tree.rows (pc d : Nat) : Tree → List Row
  | .leaf k => [⟨k, pc, d⟩]
  | .fork _ up low => low.rows (pc + 2 + up.size) (d + 1) ++ up.rows (pc + 2) (d + 1)

/-- The single instruction at a fork. It consumes one temporary. -/
def test (dist : Nat) : Instr := ⟨.jnz (.imm dist) (tmp 0), true⟩

/-- Read the selector at the current AP displacement. -/
def confirm (tag : CellRef) (n k : Nat) : Instr :=
  ⟨.assertEq tag (.imm (longSelector n k)), false⟩

/-- Rebuild the actual instructions, obtaining only *outgoing* relocation words
from the artifact. The checker separately binds them to the Sierra successors. -/
def Tree.code (n : Nat) (words : Array Int) (pc : Nat) (tag : CellRef) : Tree → List Instr
  | .leaf k => confirm tag n k :: (if k = 0 then [] else [tableJump (words[pc + 3]?.getD 0)])
  | .fork _ up low => test (2 + up.size) ::
      (up.code n words (pc + 2) (tag.shift 1) ++
       low.code n words (pc + 2 + up.size) (tag.shift 1))

/-- The actual exit of a leaf. -/
def Row.target (words : Array Int) (r : Row) : Exit :=
  if r.k = 0 then .fallthrough else .jump (r.pc + 2) (words[r.pc + 3]?.getD 0)

/-- Leaves assert the selector and, except for variant zero, execute one jump. -/
def Row.steps (r : Row) : Nat := r.depth + if r.k = 0 then 1 else 2

theorem Tree.code_size (t : Tree) (n : Nat) (words : Array Int) (pc : Nat) (tag : CellRef) :
    codeSize (t.code n words pc tag) = t.size := by
  induction t generalizing pc tag with
  | leaf k =>
    simp only [Tree.code, Tree.size]
    split <;> rfl
  | fork j up low hu hl =>
    have app (a b : List Instr) : codeSize (a ++ b) = codeSize a + codeSize b := by
      simp [codeSize]
    rw [Tree.code, codeSize_cons, app, hu, hl, Tree.size]
    change 2 + _ = _
    omega

/-- Every successful run, including with arbitrary results at every hint, takes
a listed branch, validates the tag, and uses its exact AP and step counts. -/
theorem Tree.run (t : Tree) {count : Nat} {words : Array Int} {mem : Memory}
    {s u v : Registers} {total pc d steps : Nat} {tag : CellRef} {sel : Felt}
    (small : s.pc < 2 ^ 64) (size : total < 2 ^ 32)
    (fits : pc + t.size ≤ total)
    (here : v.pc = s.pc + pc) (ap : v.ap = s.ap + d) (fp : v.fp = s.fp)
    (read : tag.read mem v = some sel)
    (valid : (t.code count words pc tag).all Instr.valid = true)
    (loaded : Loaded mem v.pc (wordsOf (t.code count words pc tag)))
    (outside : ∀ r ∈ t.rows pc d, (r.k = 0 → r.pc + 2 = total) ∧
      ¬ InRange s.pc total ((r.target words).pc s.pc total))
    (run : RunIn mem (InRange s.pc total) steps v u) (exit : ¬ InRange s.pc total u.pc) :
    ∃ r ∈ t.rows pc d, sel = Felt.ofInt (longSelector count r.k) ∧
      u.pc = (r.target words).pc s.pc total ∧
      u.ap = s.ap + r.depth ∧ u.fp = s.fp ∧ steps + d = r.steps := by
  induction t generalizing v pc d steps tag with
  | leaf k =>
    simp only [Tree.code, List.all_cons, Bool.and_eq_true] at valid loaded
    simp only [Tree.size] at fits
    obtain ⟨load, tail⟩ := loaded_cons.mp loaded
    obtain ⟨w, _, rfl, ⟨⟨x, hx, eq⟩, wpc, wap, wfp⟩, rest⟩ :=
      run.stepAt (by simp only [InRange]; split at fits <;> omega) exit valid.1 load
    rw [read] at hx
    cases hx
    have checked : sel = Felt.ofInt (longSelector count k) := (Option.some.inj eq).symm
    change w.pc = v.pc + 2 at wpc
    change w.ap = v.ap at wap
    let r : Row := ⟨k, pc, d⟩
    obtain ⟨zero, out⟩ := outside r (by simp [Tree.rows, r])
    refine ⟨r, by simp [Tree.rows, r], checked, ?_⟩
    by_cases z : k = 0
    · have pos : w.pc = (r.target words).pc s.pc total := by
        have finish := zero z
        simp [r] at finish
        simp [Row.target, r, z, Exit.pc]
        omega
      obtain ⟨rfl, rfl⟩ := rest.stop (pos ▸ out)
      exact ⟨pos, wap.trans ap, wfp.trans fp, by simp [r, Row.steps, z, Nat.add_comm]⟩
    · simp only [z, ↓reduceIte] at fits tail
      change Loaded mem (v.pc + 2) _ at tail
      rw [← wpc] at tail
      obtain ⟨q, _, rfl, jump, remain⟩ :=
        rest.stepAt (by simp only [InRange]; omega) exit (tableJump_valid _)
          (loaded_cons.mp tail).1
      obtain ⟨off, value, qpc, qap, qfp⟩ := jump
      simp only [DerefOrImm.eval, Option.some.injEq] at value
      subst off
      change q.ap = w.ap at qap
      have pos : q.pc = (r.target words).pc s.pc total := by
        simp [qpc, jumpTarget, wpc, here, Row.target, r, z, Exit.pc, Nat.add_assoc]
      obtain ⟨rfl, rfl⟩ := remain.stop (pos ▸ out)
      exact ⟨pos, qap.trans (wap.trans ap), qfp.trans (wfp.trans fp),
        by simp [r, Row.steps, z]; omega⟩
  | fork j up low upper lower =>
    simp only [Tree.code, List.all_cons, List.all_append, Bool.and_eq_true] at valid loaded
    simp only [Tree.size] at fits
    obtain ⟨load, tail⟩ := loaded_cons.mp loaded
    obtain ⟨w, _, rfl, step, rest⟩ :=
      run.stepAt (by simp only [InRange]; omega) exit valid.1 load
    obtain ⟨flag, _, zero, nz, wap, wfp⟩ := step
    change w.ap = v.ap + 1 at wap
    have moved : w.ap = s.ap + (d + 1) := by omega
    have tag' : (tag.shift 1).read mem w = some sel := by rw [CellRef.read_shift wap wfp, read]
    obtain ⟨lup, llow⟩ := loaded_appendCode.mp tail
    rw [Tree.code_size] at llow
    change Loaded mem (v.pc + 2) _ at lup
    change Loaded mem (v.pc + 2 + up.size) _ at llow
    simp only [Tree.rows, List.mem_append] at outside ⊢
    by_cases z : flag = 0
    · have pos : w.pc = v.pc + 2 := zero z
      rw [← pos] at lup
      obtain ⟨r, memUp, check, pc', ap', fp', len⟩ := upper (by omega) (by omega)
        moved (wfp.trans fp) tag' valid.2.1 lup (fun r h => outside r (.inr h)) rest
      exact ⟨r, .inr memUp, check, pc', ap', fp', by omega⟩
    · obtain ⟨off, value, wpc⟩ := nz z
      simp only [DerefOrImm.eval, Option.some.injEq] at value
      subst off
      rw [relJump_small (by omega) (by omega) (by omega)] at wpc
      have pos : w.pc = v.pc + 2 + up.size := by omega
      rw [← pos] at llow
      obtain ⟨r, memLow, check, pc', ap', fp', len⟩ := lower (by omega) (by omega)
        moved (wfp.trans fp) tag' valid.2.2 llow (fun r h => outside r (.inl h)) rest
      exact ⟨r, .inl memLow, check, pc', ap', fp', by omega⟩


/-- An implementation prefix and the data needed to build a dispatch tree.
The initial instructions, if any, must be proved by the caller. -/
structure Layout where
  /-- Number of Sierra variants. -/
  count : Nat
  /-- Relocation source, indexed relative to the start of the match. -/
  words : Array Int
  /-- The selector reference at the start of dispatch. -/
  tag : CellRef
  /-- References to each payload before any AP rebasing. -/
  payload : Nat → List RefExpr
  /-- A possible selector load before the first test. -/
  initial : List Instr := []

/-- The prefix uses one AP cell and step per word. -/
def Layout.start (l : Layout) : Nat := codeSize l.initial

/-- The generated binary tree. -/
def Layout.tree (l : Layout) : Tree := generate 0 l.count

/-- The body after any selector load. -/
def Layout.body (l : Layout) : List Instr := l.tree.code l.count l.words l.start l.tag

/-- Branch layout in index order. -/
def Layout.rows (l : Layout) : List Row := l.tree.rows l.start l.start

/-- A branch carries its own path-dependent AP rebasing. -/
def Layout.branch (l : Layout) (r : Row) : BranchImpl :=
  ⟨r.target l.words, r.depth, .fixed r.steps, (l.payload r.k).map (RefExpr.shift r.depth)⟩

/-- The candidate containing exactly these CASM instructions and branches. -/
def Layout.compile (l : Layout) : Compiled :=
  ⟨l.initial ++ l.body, l.rows.map l.branch, 0, none⟩

theorem Layout.compile_size (l : Layout) : l.compile.size = l.start + l.tree.size := by
  have app (a b : List Instr) : codeSize (a ++ b) = codeSize a + codeSize b := by
    simp [codeSize]
  simp only [Compiled.size, compile, body, app, Tree.code_size, start]

/-- Confirm that every reachable leaf binds the variant of that index, and that
only the very last assertion falls through. Validate offsets after rebasing. -/
def Layout.valid (l : Layout) : Bool :=
  let rows := l.rows.toArray
  decide (l.compile.size < 2 ^ 32) && l.compile.code.all Instr.valid &&
    decide (rows.size = l.count) &&
    l.rows.all (fun r => decide (r.k < l.count ∧ rows[r.k]? = some r ∧
      (r.k = 0 → r.pc + 2 = l.compile.size)))

/-- A successful dispatch realizes the exact branch and return references.
The caller supplies the selector load and the interpretation of a payload. -/
theorem Layout.run {l : Layout} {sem : LibfuncSem} {ins : List RefExpr}
    {mem : Memory} {s u v : Registers} {vs : List Value} {steps : Nat} {sel : Felt}
    (valid : l.valid = true) (hs : l.compile.Setting sem ins mem s vs)
    (here : v.pc = s.pc + l.start) (ap : v.ap = s.ap + l.start) (fp : v.fp = s.fp)
    (read : l.tag.read mem v = some sel)
    (run : RunIn mem (InRange s.pc l.compile.size) steps v u)
    (exit : ¬ InRange s.pc l.compile.size u.pc) :
    ∃ k, k < l.count ∧ sel = Felt.ofInt (longSelector l.count k) ∧
      ∀ ws, evalRefs mem s (l.payload k) = some ws → sem.rel k vs ws →
        l.compile.Outcome sem mem s u (steps + l.start) vs k ws := by
  simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
  obtain ⟨⟨⟨small, code⟩, -⟩, rows⟩ := valid
  have ok : l.body.all Instr.valid = true :=
    List.all_eq_true.mpr (fun i h => code i (List.mem_append.mpr (.inr h)))
  have loaded := (loaded_appendCode.mp hs.loaded).2
  change Loaded mem (s.pc + l.start) (wordsOf l.body) at loaded
  rw [← here] at loaded
  have outside : ∀ r ∈ l.rows, (r.k = 0 → r.pc + 2 = l.compile.size) ∧
      ¬ InRange s.pc l.compile.size ((r.target l.words).pc s.pc l.compile.size) := by
    intro r h
    exact ⟨(rows r h).2.2, hs.exitsOutside (l.branch r) (List.mem_map.mpr ⟨r, h, rfl⟩)⟩
  obtain ⟨r, hr, eq, pc, ap', fp', len⟩ := l.tree.run hs.pcBound small
    (by rw [l.compile_size]; omega) here ap fp read ok loaded outside run exit
  obtain ⟨hk, index, -⟩ := rows r hr
  refine ⟨r.k, hk, eq, ?_⟩
  intro ws eval rel
  refine ⟨l.branch r, ?_, pc, ap', fp', len, ?_, rel⟩
  · simpa [compile] using congrArg (Option.map l.branch) index
  · exact (evalRefs_shift ap' fp' _).trans eval

end HairyCairoSpec.Refine.EnumTree
