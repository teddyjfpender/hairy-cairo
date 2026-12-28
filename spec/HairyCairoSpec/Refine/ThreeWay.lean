import HairyCairoSpec.Refine.Choice

/-! # Three-way tests

Two nested conditional jumps, each with a fresh arbitrary witness, choose
between a fallthrough and two externally targeted branches. The signed
arithmetic and narrowing cast proofs use the equations on the chosen arm
to rule out either wrong choice. No hypothesis on the flags is required.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A block followed by tests of two cells and three assertion sequences. -/
structure ThreeWay where
  /-- Initial assertions. -/
  start : Checks
  /-- A nonzero first witness jumps to the fallthrough arm. -/
  first : CellRef
  /-- A nonzero second witness jumps to the second external arm. -/
  second : CellRef
  /-- Fallthrough. -/
  ok : Arm
  /-- Both witnesses zero. -/
  low : Arm
  /-- First witness zero and second nonzero. -/
  high : Arm

namespace ThreeWay

/-- Initial instructions. -/
def pre (a : ThreeWay) := a.start.emit 0

/-- Allocation offset at the fallthrough arm. -/
def d (a : ThreeWay) := apIncs a.pre + 1

/-- Fallthrough instructions. -/
def good (a : ThreeWay) := a.ok.checks.emit a.d

/-- Instructions before the first external jump. -/
def left (a : ThreeWay) := a.low.checks.emit (a.d + 1)

/-- Instructions before the second external jump. -/
def right (a : ThreeWay) := a.high.checks.emit (a.d + 1)

/-- First external jump location. -/
def j (a : ThreeWay) := codeSize a.pre + 4 + codeSize a.left

/-- Second external jump location. -/
def k (a : ThreeWay) := a.j + 2 + codeSize a.right

/-- Skip both external arms when nonzero. -/
def test (a : ThreeWay) : Instr :=
  ⟨.jnz (.imm (8 + codeSize a.left + codeSize a.right : Int))
    (a.first.shift (apIncs a.pre)), true⟩

/-- Skip the first external arm when nonzero. -/
def test₂ (a : ThreeWay) : Instr :=
  ⟨.jnz (.imm (4 + codeSize a.left : Int)) (a.second.shift a.d), true⟩

/-- External relative jump. -/
def go (j : Nat) (T : Int) : Instr := ⟨.jump (.imm (T - j)) true, false⟩

/-- Both destinations are offsets relative to the beginning of the statement. -/
def code (a : ThreeWay) (T U : Int) :=
  a.pre ++ a.test :: a.test₂ :: (a.left ++ go a.j T :: (a.right ++ go a.k U :: a.good))

/-- Fallthrough branch. -/
def success (a : ThreeWay) : BranchImpl :=
  let ap := a.d + apIncs a.good
  ⟨.fallthrough, ap, .fixed (a.pre.length + 1 + a.good.length), a.ok.outs.map (RefExpr.shift ap)⟩

/-- First external branch. -/
def below (a : ThreeWay) (T : Int) : BranchImpl :=
  let ap := a.d + 1 + apIncs a.left
  ⟨.jump a.j (T - a.j), ap, .fixed (a.pre.length + 2 + a.left.length + 1),
    a.low.outs.map (RefExpr.shift ap)⟩

/-- Second external branch. -/
def above (a : ThreeWay) (U : Int) : BranchImpl :=
  let ap := a.d + 1 + apIncs a.right
  ⟨.jump a.k (U - a.k), ap, .fixed (a.pre.length + 2 + a.right.length + 1),
    a.high.outs.map (RefExpr.shift ap)⟩

/-- Require valid encodings and short internal jumps. -/
def build (a : ThreeWay) (T U : Int) (rc : Option (CellRef × Nat)) (uses : RcUses) :
    Option Compiled :=
  if (a.code T U).all Instr.valid && codeSize (a.code T U) < 2 ^ 32 then
    some ⟨a.code T U, [a.success, a.below T, a.above U], uses, rc⟩
  else none

theorem size (a : ThreeWay) (T U : Int) :
    codeSize (a.code T U) = codeSize a.pre +
      (2 + (2 + (codeSize a.left + (2 + (codeSize a.right + (2 + codeSize a.good)))))) := by
  simp only [code, size_append, codeSize_cons]
  rfl

/-- Each arm must justify its branch and outputs from its own equations, and from the range checks
its own path relies on. -/
def Sound (a : ThreeWay) (sem : LibfuncSem) (ins : List RefExpr)
    (rc : Option (CellRef × Nat)) (uses : RcUses) : Prop :=
  ∀ mem s vs, Entry mem s sem ins vs rc (uses.eval mem s) → a.start.Holds mem s →
    (a.first.read mem s ≠ some 0 → a.ok.checks.Holds mem s → Result mem s sem 0 vs a.ok.outs) ∧
    (a.first.read mem s = some 0 → a.low.checks.Holds mem s → Result mem s sem 1 vs a.low.outs) ∧
    (a.first.read mem s = some 0 → a.high.checks.Holds mem s → Result mem s sem 2 vs a.high.outs)

theorem sound {a : ThreeWay} {T U : Int} {sem : LibfuncSem} {ins : List RefExpr} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : RcUses} (h : a.build T U rc uses = some c)
    (proof : a.Sound sem ins rc uses) : c.Implements sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i ready
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, size, pre] at ready
  obtain ⟨valid, small⟩ := ready
  have low : codeSize (a.left ++ [go a.j T]) = codeSize a.left + 2 := size_append _ _
  have both : codeSize (a.test₂ :: (a.left ++ go a.j T :: (a.right ++ [go a.k U]))) =
      6 + codeSize a.left + codeSize a.right := by
    rw [codeSize_cons, size_append, codeSize_cons, size_append]
    change 2 + (_ + (2 + (_ + 2))) = _
    omega
  refine Follow.implements (sem := fun _ => sem) valid fun mem s vs e => .start a.start fun start => ?_
  obtain ⟨ok, below, above⟩ := proof mem s vs e start
  refine .fork (a.test₂ :: (a.left ++ go a.j T :: (a.right ++ [go a.k U]))) (dest := a.good)
    (by simp) (by omega) (by omega) (fun z => ?_) (fun x hx nz => ?_)
  · refine .fork (a.left ++ [go a.j T]) (dest := a.right ++ go a.k U :: a.good)
      (by simp) (by omega) (by omega) (fun _ => ?_) (fun _ _ _ => ?_)
    · exact .block a.low.checks fun held => .leave (Compiled.leaves 1 rfl rfl (below z held))
    · refine .block a.high.checks fun held => .leave ?_
      rw [low]
      exact Compiled.leaves 2 rfl rfl (above z held)
  · exact .last a.ok.checks fun held => Compiled.leaves 0 rfl rfl
      (ok (by rw [hx]; exact fun h => nz (Option.some.inj h)) held)

/-- Distinguish two reasons for taking the same Sierra failure exit. -/
def distinguish (sem : LibfuncSem) : LibfuncSem where
  branches := 3
  pre := sem.pre
  rel i := sem.rel (if i = 2 then 1 else i)

/-- Retain only one copy of the failure exit if all observables agree. -/
def merge (c : Compiled) : Option Compiled :=
  match c.branches with
  | [a, ⟨.jump p u, d, s, xs⟩, ⟨.jump q v, e, t, ys⟩] =>
    if (p : Int) + u = (q : Int) + v ∧ d = e ∧ s = t ∧ xs = ys then
      some { c with branches := [a, ⟨.jump p u, d, s, xs⟩] }
    else none
  | _ => none

theorem target {p q : Nat} {u v : Int} (h : (p : Int) + u = (q : Int) + v)
    (base size : Nat) : (Exit.jump p u).pc base size = (Exit.jump q v).pc base size := by
  simp only [Exit.pc, Felt.val_ofInt, PRIME_eq]
  omega

theorem merge_sound {sem : LibfuncSem} {ins : List RefExpr} {c c' : Compiled}
    (h : merge c = some c') (proof : c.Implements (distinguish sem) ins) :
    c'.Implements sem ins := by
  rcases c with ⟨code, bs, n, rc⟩
  unfold merge at h
  simp only at h
  split at h
  case h_2 => cases h
  rename_i a p u d steps xs q v e t ys
  split at h
  case isFalse => cases h
  rename_i same
  obtain ⟨jump, rfl, rfl, rfl⟩ := same
  cases h
  intro mem s t n vs hs run exit
  have out : ∀ br ∈ [a, BranchImpl.mk (.jump p u) d steps xs, .mk (.jump q v) d steps xs],
      ¬ InRange s.pc (codeSize code) (br.exit.pc s.pc (codeSize code)) := by
    intro br hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hs.exitsOutside _ (by simp)
    · exact hs.exitsOutside _ (by simp)
    · rw [show (BranchImpl.mk (.jump q v) d steps xs).exit = .jump q v from rfl,
        ← target jump]
      exact hs.exitsOutside (BranchImpl.mk (.jump p u) d steps xs) (by simp)
  obtain ⟨i, ws, br, lookup, pc, ap, fp, count, result, rel⟩ :=
    proof mem s t n vs ⟨hs.loaded, hs.pcBound, hs.apBound, out, hs.inputs, hs.typed,
      hs.rc, hs.total⟩ run exit
  match i with
  | 0 =>
    cases lookup
    exact ⟨0, ws, _, rfl, pc, ap, fp, count, result, rel⟩
  | 1 =>
    cases lookup
    exact ⟨1, ws, _, rfl, pc, ap, fp, count, result, rel⟩
  | 2 =>
    cases lookup
    exact ⟨1, ws, _, rfl, pc.trans (target jump s.pc (codeSize code)).symm,
      ap, fp, count, result, rel⟩
  | _ + 3 => cases lookup

end ThreeWay

end HairyCairoSpec.Refine
