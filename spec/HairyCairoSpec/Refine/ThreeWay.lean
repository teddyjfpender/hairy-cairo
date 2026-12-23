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

set_option maxHeartbeats 600000 in
theorem sound {a : ThreeWay} {T U : Int} {sem : LibfuncSem} {ins : List RefExpr} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : RcUses} (h : a.build T U rc uses = some c)
    (proof : a.Sound sem ins rc uses) : c.Implements sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  intro mem s t n vs hs run exit
  have bound := hs.pcBound
  have load := hs.loaded
  simp only [Compiled.size, size, InRange] at run exit
  simp only [Bool.and_eq_true, decide_eq_true_eq, size] at valid
  obtain ⟨valid, small⟩ := valid
  simp only [code, List.all_append, List.all_cons, Bool.and_eq_true] at valid
  obtain ⟨vp, vt, vt₂, vl, vj, vr, vk, vg⟩ := valid
  simp only [code, loaded_appendCode, loaded_cons] at load
  obtain ⟨lp, lt, lt₂, ll, lj, lr, lk, lg⟩ := load
  have st : a.test.size = 2 := rfl
  have st₂ : a.test₂.size = 2 := rfl
  have sj : (go a.j T).size = 2 := rfl
  have sk : (go a.k U).size = 2 := rfl
  rw [st] at lt₂ ll lj lr lk lg
  rw [st₂] at ll lj lr lk lg
  rw [sj] at lr lk lg
  rw [sk] at lg
  obtain ⟨hpre, n₁, rfl, rest₁⟩ := RunIn.asserts (code := a.pre) (a.start.isAssert 0) vp lp
    (fun _ _ => ⟨by omega, by omega⟩) run exit
  obtain ⟨ok, low, high⟩ := proof mem s vs hs.entry (Checks.of_run (qs := a.start) rfl rfl hpre)
  have pc₁ := s.afterAsserts_pc a.pre
  obtain ⟨u, m, rfl, ⟨x, hx, hz, hn, ha, hf⟩, rest⟩ := rest₁.stepAt (ins := a.test)
    ⟨by omega, by omega⟩ exit vt (by rw [pc₁]; exact lt)
  rw [CellRef.read_shift (s.afterAsserts_ap a.pre) (s.afterAsserts_fp a.pre)] at hx
  have ap : u.ap = s.ap + a.d := by
    rw [ha, Registers.afterAsserts_ap, Nat.add_assoc]
    rfl
  have fp : u.fp = s.fp := hf.trans (s.afterAsserts_fp a.pre)
  by_cases z : x = 0
  case neg =>
    obtain ⟨off, ho, pc⟩ := hn z
    cases ho
    rw [relJump_small (by omega) (by omega) (by omega), pc₁] at pc
    have pc' : u.pc = s.pc + codeSize a.pre + 2 + 2 + codeSize a.left + 2 +
        codeSize a.right + 2 := by omega
    rw [← pc'] at lg
    obtain ⟨hg, n₂, rfl, rest₂⟩ := RunIn.asserts (code := a.good) (a.ok.checks.isAssert a.d) vg lg
      (fun _ _ => ⟨by omega, by omega⟩) rest exit
    obtain ⟨ws, hws, rel⟩ := ok (fun e => z (Option.some.inj (hx.symm.trans e)))
      (Checks.of_run ap fp hg)
    have pc₂ := u.afterAsserts_pc a.good
    obtain ⟨rfl, he⟩ := rest₂.stop (by unfold InRange; omega)
    subst t
    have hap : (u.afterAsserts a.good).ap = s.ap + (a.d + apIncs a.good) := by
      rw [Registers.afterAsserts_ap, ap, Nat.add_assoc]
    have hfp := (u.afterAsserts_fp a.good).trans fp
    refine ⟨0, ws, _, rfl, ?_, hap, hfp, ?_, ?_, rel⟩
    · simp only [success, Exit.pc, Compiled.size, size]; omega
    · simp only [success, StepCount.eval_fixed]; omega
    · exact (evalRefs_shift hap hfp a.ok.outs).trans hws
  have pc := hz z
  rw [pc₁, st] at pc
  obtain ⟨v, m₂, rfl, ⟨y, _, hz₂, hn₂, ha₂, hf₂⟩, rest₂⟩ := rest.stepAt (ins := a.test₂)
    ⟨by omega, by omega⟩ exit vt₂ (by rw [pc]; exact lt₂)
  have ap₂ : v.ap = s.ap + (a.d + 1) := by rw [ha₂, ap, Nat.add_assoc]; rfl
  have fp₂ : v.fp = s.fp := hf₂.trans fp
  by_cases z₂ : y = 0
  · have pv := hz₂ z₂
    rw [pc, st₂] at pv
    rw [← pv] at ll lj
    obtain ⟨hh, n₃, rfl, rest₃⟩ := RunIn.asserts (code := a.left)
      (a.low.checks.isAssert (a.d + 1)) vl ll
      (fun _ _ => ⟨by omega, by omega⟩) rest₂ exit
    obtain ⟨ws, hws, rel⟩ := low (hx.trans (congrArg some z)) (Checks.of_run ap₂ fp₂ hh)
    have pc₃ := v.afterAsserts_pc a.left
    obtain ⟨w, m₃, rfl, ⟨off, ho, hw, hA, hF⟩, rest₄⟩ := rest₃.stepAt (ins := go a.j T)
      ⟨by omega, by omega⟩ exit vj (by rw [pc₃]; exact lj)
    cases ho
    have hw' : w.pc = Exit.pc s.pc (codeSize (a.code T U)) (a.below T).exit := by
      rw [hw, pc₃, pv]
      simp only [below, Exit.pc, jumpTarget, j, ite_true, Nat.add_assoc]
      congr 2 <;> omega
    have outside := hs.exitsOutside (a.below T) (by simp)
    change ¬ InRange s.pc (codeSize (a.code T U))
      (Exit.pc s.pc (codeSize (a.code T U)) (a.below T).exit) at outside
    rw [← hw', size] at outside
    obtain ⟨rfl, rfl⟩ := rest₄.stop outside
    have hap : t.ap = s.ap + (a.d + 1 + apIncs a.left) := by
      rw [hA, show incApBy (go a.j T).incAp = 0 from rfl, Nat.add_zero,
        Registers.afterAsserts_ap, ap₂, Nat.add_assoc]
    have hfp : t.fp = s.fp := hF.trans ((v.afterAsserts_fp a.left).trans fp₂)
    refine ⟨1, ws, _, rfl, hw', hap, hfp, ?_, ?_, rel⟩
    · simp only [below, StepCount.eval_fixed]; omega
    · exact (evalRefs_shift hap hfp a.low.outs).trans hws
  · obtain ⟨off, ho, eq⟩ := hn₂ z₂
    cases ho
    rw [relJump_small (by omega) (by omega) (by omega), pc] at eq
    have pv : v.pc = s.pc + codeSize a.pre + 2 + 2 + codeSize a.left + 2 := by omega
    rw [← pv] at lr lk
    obtain ⟨hh, n₃, rfl, rest₃⟩ := RunIn.asserts (code := a.right)
      (a.high.checks.isAssert (a.d + 1)) vr lr
      (fun _ _ => ⟨by omega, by omega⟩) rest₂ exit
    obtain ⟨ws, hws, rel⟩ := high (hx.trans (congrArg some z)) (Checks.of_run ap₂ fp₂ hh)
    have pc₃ := v.afterAsserts_pc a.right
    obtain ⟨w, m₃, rfl, ⟨off, ho, hw, hA, hF⟩, rest₄⟩ := rest₃.stepAt (ins := go a.k U)
      ⟨by omega, by omega⟩ exit vk (by rw [pc₃]; exact lk)
    cases ho
    have hw' : w.pc = Exit.pc s.pc (codeSize (a.code T U)) (a.above U).exit := by
      rw [hw, pc₃, pv]
      simp only [above, Exit.pc, jumpTarget, k, j, ite_true, Nat.add_assoc]
      congr 2 <;> omega
    have outside := hs.exitsOutside (a.above U) (by simp)
    change ¬ InRange s.pc (codeSize (a.code T U))
      (Exit.pc s.pc (codeSize (a.code T U)) (a.above U).exit) at outside
    rw [← hw', size] at outside
    obtain ⟨rfl, rfl⟩ := rest₄.stop outside
    have hap : t.ap = s.ap + (a.d + 1 + apIncs a.right) := by
      rw [hA, show incApBy (go a.k U).incAp = 0 from rfl, Nat.add_zero,
        Registers.afterAsserts_ap, ap₂, Nat.add_assoc]
    have hfp : t.fp = s.fp := hF.trans ((v.afterAsserts_fp a.right).trans fp₂)
    refine ⟨2, ws, _, rfl, hw', hap, hfp, ?_, ?_, rel⟩
    · simp only [above, StepCount.eval_fixed]; omega
    · exact (evalRefs_shift hap hfp a.high.outs).trans hws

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
